module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram685_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_13_gram686_run0 : Option (Grid 11) := box17503_13_gram686_run0Rows.map Grid.ofRows
private theorem box17503_13_gram686_run0_eq : (box17503_13_gram685_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285)) = box17503_13_gram686_run0 := by decide +kernel

private theorem box17503_13_gram686_run : box17503_13_gram685_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285) = box17503_13_gram686_run0 :=
  box17503_13_gram686_run0_eq

private def box17503_13_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram686_run0 0 0 1 8 (55969914769670) false).map Grid.toRows)
private def box17503_13_gram686_left : Option (Grid 11) := box17503_13_gram686_leftRows.map Grid.ofRows
private theorem box17503_13_gram686_left_eq : splitChild? row17503Orientation.signs box17503_13_gram686_run0 0 0 1 8 (55969914769670) false = box17503_13_gram686_left := by decide +kernel

private def box17503_13_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram686_run0 0 0 1 8 (55969914769670) true).map Grid.toRows)
private def box17503_13_gram686_right : Option (Grid 11) := box17503_13_gram686_rightRows.map Grid.ofRows
private theorem box17503_13_gram686_right_eq : splitChild? row17503Orientation.signs box17503_13_gram686_run0 0 0 1 8 (55969914769670) true = box17503_13_gram686_right := by decide +kernel

private def box17503_13_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram686_left.bind (run row17503Orientation.signs 3 0x618387312180))).map Grid.toRows)
private def box17503_13_gram687_run0 : Option (Grid 11) := box17503_13_gram687_run0Rows.map Grid.ofRows
private theorem box17503_13_gram687_run0_eq : (box17503_13_gram686_left.bind (run row17503Orientation.signs 3 0x618387312180)) = box17503_13_gram687_run0 := by decide +kernel

private theorem box17503_13_gram687_run : box17503_13_gram686_left.bind (run row17503Orientation.signs 3 0x618387312180) = box17503_13_gram687_run0 :=
  box17503_13_gram687_run0_eq

private def box17503_13_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram687_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram687_left : Option (Grid 11) := box17503_13_gram687_leftRows.map Grid.ofRows
private theorem box17503_13_gram687_left_eq : splitChild? row17503Orientation.signs box17503_13_gram687_run0 0 0 1 10 (125969007956762) false = box17503_13_gram687_left := by decide +kernel

private def box17503_13_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram687_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram687_right : Option (Grid 11) := box17503_13_gram687_rightRows.map Grid.ofRows
private theorem box17503_13_gram687_right_eq : splitChild? row17503Orientation.signs box17503_13_gram687_run0 0 0 1 10 (125969007956762) true = box17503_13_gram687_right := by decide +kernel

private def box17503_13_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram687_left.bind (run row17503Orientation.signs 8 0x4081a04184a04081a04184a0408184a04081a04184a0408184a0a041408184a0a041408184a1))).map Grid.toRows)
private def box17503_13_gram688_run0 : Option (Grid 11) := box17503_13_gram688_run0Rows.map Grid.ofRows
private theorem box17503_13_gram688_run0_eq : (box17503_13_gram687_left.bind (run row17503Orientation.signs 8 0x4081a04184a04081a04184a0408184a04081a04184a0408184a0a041408184a0a041408184a1)) = box17503_13_gram688_run0 := by decide +kernel

private def box17503_13_gram688_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram688_run0.bind (run row17503Orientation.signs 8 0x4081a04184a04081a04184a0408184a04081a04184a0))).map Grid.toRows)
private def box17503_13_gram688_run8 : Option (Grid 11) := box17503_13_gram688_run8Rows.map Grid.ofRows
private theorem box17503_13_gram688_run8_eq : (box17503_13_gram688_run0.bind (run row17503Orientation.signs 8 0x4081a04184a04081a04184a0408184a04081a04184a0)) = box17503_13_gram688_run8 := by decide +kernel

private def box17503_13_gram688_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram688_run8.bind (run row17503Orientation.signs 3 0x4081a04184a0))).map Grid.toRows)
private def box17503_13_gram688_run16 : Option (Grid 11) := box17503_13_gram688_run16Rows.map Grid.ofRows
private theorem box17503_13_gram688_run16_eq : (box17503_13_gram688_run8.bind (run row17503Orientation.signs 3 0x4081a04184a0)) = box17503_13_gram688_run16 := by decide +kernel

private theorem box17503_13_gram688_run : box17503_13_gram687_left.bind (run row17503Orientation.signs 19 0x4081a04184a04081a04184a0408184a04081a04184a0408184a0a041408184a0a041408184a1) = box17503_13_gram688_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4081a04184a04081a04184a0408184a04081a04184a0408184a0a041408184a0a041408184a1 box17503_13_gram688_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4081a04184a04081a04184a0408184a04081a04184a0 box17503_13_gram688_run8_eq (box17503_13_gram688_run16_eq))

private def box17503_13_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram688_run16 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram688_left : Option (Grid 11) := box17503_13_gram688_leftRows.map Grid.ofRows
private theorem box17503_13_gram688_left_eq : splitChild? row17503Orientation.signs box17503_13_gram688_run16 0 0 8 10 (-175480232555113) false = box17503_13_gram688_left := by decide +kernel

private def box17503_13_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram688_run16 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram688_right : Option (Grid 11) := box17503_13_gram688_rightRows.map Grid.ofRows
private theorem box17503_13_gram688_right_eq : splitChild? row17503Orientation.signs box17503_13_gram688_run16 0 0 8 10 (-175480232555113) true = box17503_13_gram688_right := by decide +kernel

private def box17503_13_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram688_left.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5a285a081a04182544281408184a04210))).map Grid.toRows)
private def box17503_13_gram689_run0 : Option (Grid 11) := box17503_13_gram689_run0Rows.map Grid.ofRows
private theorem box17503_13_gram689_run0_eq : (box17503_13_gram688_left.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5a285a081a04182544281408184a04210)) = box17503_13_gram689_run0 := by decide +kernel

private def box17503_13_gram689_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram689_run0.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5))).map Grid.toRows)
private def box17503_13_gram689_run8 : Option (Grid 11) := box17503_13_gram689_run8Rows.map Grid.ofRows
private theorem box17503_13_gram689_run8_eq : (box17503_13_gram689_run0.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5)) = box17503_13_gram689_run8 := by decide +kernel

private def box17503_13_gram689_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram689_run8.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084))).map Grid.toRows)
private def box17503_13_gram689_run16 : Option (Grid 11) := box17503_13_gram689_run16Rows.map Grid.ofRows
private theorem box17503_13_gram689_run16_eq : (box17503_13_gram689_run8.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084)) = box17503_13_gram689_run16 := by decide +kernel

private def box17503_13_gram689_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram689_run16.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980))).map Grid.toRows)
private def box17503_13_gram689_run24 : Option (Grid 11) := box17503_13_gram689_run24Rows.map Grid.ofRows
private theorem box17503_13_gram689_run24_eq : (box17503_13_gram689_run16.bind (run row17503Orientation.signs 8 0x8642867142808240614084206420429682a5a28592a46194918482a1a980)) = box17503_13_gram689_run24 := by decide +kernel

private def box17503_13_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram689_run24.bind (run row17503Orientation.signs 7 0x8642867142808240614084206420))).map Grid.toRows)
private def box17503_13_gram689_run32 : Option (Grid 11) := box17503_13_gram689_run32Rows.map Grid.ofRows
private theorem box17503_13_gram689_run32_eq : (box17503_13_gram689_run24.bind (run row17503Orientation.signs 7 0x8642867142808240614084206420)) = box17503_13_gram689_run32 := by decide +kernel

private theorem box17503_13_gram689_run : box17503_13_gram688_left.bind (run row17503Orientation.signs 39 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5a285a081a04182544281408184a04210) = box17503_13_gram689_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5a285a081a04182544281408184a04210 box17503_13_gram689_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5 box17503_13_gram689_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084 box17503_13_gram689_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x8642867142808240614084206420429682a5a28592a46194918482a1a980 box17503_13_gram689_run24_eq (box17503_13_gram689_run32_eq))))

def box17503_13_gram689 : Tree 11 := .close 39 0x8642867142808240614084206420429682a5a28592a46194918482a1a980428021808240642082a5a28590846084825440818671904184a042a0428082a5a285a081a04182544281408184a04210
private theorem box17503_13_gram689_checked : box17503_13_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram688_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram689_run (by decide +kernel)

private def box17503_13_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram688_right.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671904184a082404210408184a042a0a081))).map Grid.toRows)
private def box17503_13_gram690_run0 : Option (Grid 11) := box17503_13_gram690_run0Rows.map Grid.ofRows
private theorem box17503_13_gram690_run0_eq : (box17503_13_gram688_right.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671904184a082404210408184a042a0a081)) = box17503_13_gram690_run0 := by decide +kernel

private def box17503_13_gram690_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram690_run0.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671))).map Grid.toRows)
private def box17503_13_gram690_run8 : Option (Grid 11) := box17503_13_gram690_run8Rows.map Grid.ofRows
private theorem box17503_13_gram690_run8_eq : (box17503_13_gram690_run0.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671)) = box17503_13_gram690_run8 := by decide +kernel

private def box17503_13_gram690_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram690_run8.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a8))).map Grid.toRows)
private def box17503_13_gram690_run16 : Option (Grid 11) := box17503_13_gram690_run16Rows.map Grid.ofRows
private theorem box17503_13_gram690_run16_eq : (box17503_13_gram690_run8.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a8)) = box17503_13_gram690_run16 := by decide +kernel

private def box17503_13_gram690_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram690_run16.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a285619464829182))).map Grid.toRows)
private def box17503_13_gram690_run24 : Option (Grid 11) := box17503_13_gram690_run24Rows.map Grid.ofRows
private theorem box17503_13_gram690_run24_eq : (box17503_13_gram690_run16.bind (run row17503Orientation.signs 8 0x84628671428082408420429682a5a285619464829182)) = box17503_13_gram690_run24 := by decide +kernel

private def box17503_13_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram690_run24.bind (run row17503Orientation.signs 3 0x846286714280))).map Grid.toRows)
private def box17503_13_gram690_run32 : Option (Grid 11) := box17503_13_gram690_run32Rows.map Grid.ofRows
private theorem box17503_13_gram690_run32_eq : (box17503_13_gram690_run24.bind (run row17503Orientation.signs 3 0x846286714280)) = box17503_13_gram690_run32 := by decide +kernel

private theorem box17503_13_gram690_run : box17503_13_gram688_right.bind (run row17503Orientation.signs 35 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671904184a082404210408184a042a0a081) = box17503_13_gram690_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671904184a082404210408184a042a0a081 box17503_13_gram690_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671 box17503_13_gram690_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a8 box17503_13_gram690_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x84628671428082408420429682a5a285619464829182 box17503_13_gram690_run24_eq (box17503_13_gram690_run32_eq))))

def box17503_13_gram690 : Tree 11 := .close 35 0x84628671428082408420429682a5a28561946482918292a182a0a980428021806420612021a882a5a2859084608482a1428140818671904184a082404210408184a042a0a081
private theorem box17503_13_gram690_checked : box17503_13_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram688_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram690_run (by decide +kernel)

def box17503_13_gram688 : Tree 11 := .split 19 0x4081a04184a04081a04184a0408184a04081a04184a0408184a0a041408184a0a041408184a1 8 10 (-175480232555113) box17503_13_gram689 box17503_13_gram690
private theorem box17503_13_gram688_checked : box17503_13_gram688.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram687_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram688_run box17503_13_gram688_left_eq box17503_13_gram688_right_eq box17503_13_gram689_checked box17503_13_gram690_checked

private def box17503_13_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram687_right.bind (run row17503Orientation.signs 5 0xa0414310408191a484a1))).map Grid.toRows)
private def box17503_13_gram691_run0 : Option (Grid 11) := box17503_13_gram691_run0Rows.map Grid.ofRows
private theorem box17503_13_gram691_run0_eq : (box17503_13_gram687_right.bind (run row17503Orientation.signs 5 0xa0414310408191a484a1)) = box17503_13_gram691_run0 := by decide +kernel

private theorem box17503_13_gram691_run : box17503_13_gram687_right.bind (run row17503Orientation.signs 5 0xa0414310408191a484a1) = box17503_13_gram691_run0 :=
  box17503_13_gram691_run0_eq

private def box17503_13_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram691_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram691_left : Option (Grid 11) := box17503_13_gram691_leftRows.map Grid.ofRows
private theorem box17503_13_gram691_left_eq : splitChild? row17503Orientation.signs box17503_13_gram691_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram691_left := by decide +kernel

private def box17503_13_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram691_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram691_right : Option (Grid 11) := box17503_13_gram691_rightRows.map Grid.ofRows
private theorem box17503_13_gram691_right_eq : splitChild? row17503Orientation.signs box17503_13_gram691_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram691_right := by decide +kernel

private def box17503_13_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram691_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a980428042814081a041904184a04210a084408184a0))).map Grid.toRows)
private def box17503_13_gram692_run0 : Option (Grid 11) := box17503_13_gram692_run0Rows.map Grid.ofRows
private theorem box17503_13_gram692_run0_eq : (box17503_13_gram691_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a980428042814081a041904184a04210a084408184a0)) = box17503_13_gram692_run0 := by decide +kernel

private def box17503_13_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram692_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a98042804281))).map Grid.toRows)
private def box17503_13_gram692_run8 : Option (Grid 11) := box17503_13_gram692_run8Rows.map Grid.ofRows
private theorem box17503_13_gram692_run8_eq : (box17503_13_gram692_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a98042804281)) = box17503_13_gram692_run8 := by decide +kernel

private def box17503_13_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram692_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5))).map Grid.toRows)
private def box17503_13_gram692_run16 : Option (Grid 11) := box17503_13_gram692_run16Rows.map Grid.ofRows
private theorem box17503_13_gram692_run16_eq : (box17503_13_gram692_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5)) = box17503_13_gram692_run16 := by decide +kernel

private def box17503_13_gram692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram692_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184))).map Grid.toRows)
private def box17503_13_gram692_run24 : Option (Grid 11) := box17503_13_gram692_run24Rows.map Grid.ofRows
private theorem box17503_13_gram692_run24_eq : (box17503_13_gram692_run16.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182406420429682a5a28592a461949184)) = box17503_13_gram692_run24 := by decide +kernel

private def box17503_13_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram692_run24.bind (run row17503Orientation.signs 6 0x8420429682a5a28564828671))).map Grid.toRows)
private def box17503_13_gram692_run32 : Option (Grid 11) := box17503_13_gram692_run32Rows.map Grid.ofRows
private theorem box17503_13_gram692_run32_eq : (box17503_13_gram692_run24.bind (run row17503Orientation.signs 6 0x8420429682a5a28564828671)) = box17503_13_gram692_run32 := by decide +kernel

private theorem box17503_13_gram692_run : box17503_13_gram691_left.bind (run row17503Orientation.signs 38 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a980428042814081a041904184a04210a084408184a0) = box17503_13_gram692_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a980428042814081a041904184a04210a084408184a0 box17503_13_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a98042804281 box17503_13_gram692_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5 box17503_13_gram692_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8420429682a5a2856482867182406420429682a5a28592a461949184 box17503_13_gram692_run24_eq (box17503_13_gram692_run32_eq))))

def box17503_13_gram692 : Tree 11 := .close 38 0x8420429682a5a2856482867182406420429682a5a28592a461949184608482544081867184a0428064a982a5a28582544081a04184a0a980428042814081a041904184a04210a084408184a0
private theorem box17503_13_gram692_checked : box17503_13_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram691_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram692_run (by decide +kernel)

private def box17503_13_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram691_right.bind (run row17503Orientation.signs 1 0x6120))).map Grid.toRows)
private def box17503_13_gram693_run0 : Option (Grid 11) := box17503_13_gram693_run0Rows.map Grid.ofRows
private theorem box17503_13_gram693_run0_eq : (box17503_13_gram691_right.bind (run row17503Orientation.signs 1 0x6120)) = box17503_13_gram693_run0 := by decide +kernel

private theorem box17503_13_gram693_run : box17503_13_gram691_right.bind (run row17503Orientation.signs 1 0x6120) = box17503_13_gram693_run0 :=
  box17503_13_gram693_run0_eq

private def box17503_13_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram693_run0 0 0 1 8 (31925593088901) false).map Grid.toRows)
private def box17503_13_gram693_left : Option (Grid 11) := box17503_13_gram693_leftRows.map Grid.ofRows
private theorem box17503_13_gram693_left_eq : splitChild? row17503Orientation.signs box17503_13_gram693_run0 0 0 1 8 (31925593088901) false = box17503_13_gram693_left := by decide +kernel

private def box17503_13_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram693_run0 0 0 1 8 (31925593088901) true).map Grid.toRows)
private def box17503_13_gram693_right : Option (Grid 11) := box17503_13_gram693_rightRows.map Grid.ofRows
private theorem box17503_13_gram693_right_eq : splitChild? row17503Orientation.signs box17503_13_gram693_run0 0 0 1 8 (31925593088901) true = box17503_13_gram693_right := by decide +kernel

private def box17503_13_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram693_left.bind (run row17503Orientation.signs 8 0xa8408420429682a5a285825464814281a081408186719271a04184316180218043104210608461839781728140818671804187318431))).map Grid.toRows)
private def box17503_13_gram694_run0 : Option (Grid 11) := box17503_13_gram694_run0Rows.map Grid.ofRows
private theorem box17503_13_gram694_run0_eq : (box17503_13_gram693_left.bind (run row17503Orientation.signs 8 0xa8408420429682a5a285825464814281a081408186719271a04184316180218043104210608461839781728140818671804187318431)) = box17503_13_gram694_run0 := by decide +kernel

private def box17503_13_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram694_run0.bind (run row17503Orientation.signs 8 0xa8408420429682a5a285825464814281a081408186719271a041843161802180431042106084))).map Grid.toRows)
private def box17503_13_gram694_run8 : Option (Grid 11) := box17503_13_gram694_run8Rows.map Grid.ofRows
private theorem box17503_13_gram694_run8_eq : (box17503_13_gram694_run0.bind (run row17503Orientation.signs 8 0xa8408420429682a5a285825464814281a081408186719271a041843161802180431042106084)) = box17503_13_gram694_run8 := by decide +kernel

private def box17503_13_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram694_run8.bind (run row17503Orientation.signs 8 0xa8408420429682a5a285825464814281a08140818671))).map Grid.toRows)
private def box17503_13_gram694_run16 : Option (Grid 11) := box17503_13_gram694_run16Rows.map Grid.ofRows
private theorem box17503_13_gram694_run16_eq : (box17503_13_gram694_run8.bind (run row17503Orientation.signs 8 0xa8408420429682a5a285825464814281a08140818671)) = box17503_13_gram694_run16 := by decide +kernel

private def box17503_13_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram694_run16.bind (run row17503Orientation.signs 3 0xa84084204296))).map Grid.toRows)
private def box17503_13_gram694_run24 : Option (Grid 11) := box17503_13_gram694_run24Rows.map Grid.ofRows
private theorem box17503_13_gram694_run24_eq : (box17503_13_gram694_run16.bind (run row17503Orientation.signs 3 0xa84084204296)) = box17503_13_gram694_run24 := by decide +kernel

private theorem box17503_13_gram694_run : box17503_13_gram693_left.bind (run row17503Orientation.signs 27 0xa8408420429682a5a285825464814281a081408186719271a04184316180218043104210608461839781728140818671804187318431) = box17503_13_gram694_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa8408420429682a5a285825464814281a081408186719271a04184316180218043104210608461839781728140818671804187318431 box17503_13_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa8408420429682a5a285825464814281a081408186719271a041843161802180431042106084 box17503_13_gram694_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa8408420429682a5a285825464814281a08140818671 box17503_13_gram694_run16_eq (box17503_13_gram694_run24_eq)))

def box17503_13_gram694 : Tree 11 := .close 27 0xa8408420429682a5a285825464814281a081408186719271a04184316180218043104210608461839781728140818671804187318431
private theorem box17503_13_gram694_checked : box17503_13_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram693_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram694_run (by decide +kernel)

private def box17503_13_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram693_right.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a28582544281a081a0412180421040818031))).map Grid.toRows)
private def box17503_13_gram695_run0 : Option (Grid 11) := box17503_13_gram695_run0Rows.map Grid.ofRows
private theorem box17503_13_gram695_run0_eq : (box17503_13_gram693_right.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a28582544281a081a0412180421040818031)) = box17503_13_gram695_run0 := by decide +kernel

private def box17503_13_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram695_run0.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a285))).map Grid.toRows)
private def box17503_13_gram695_run8 : Option (Grid 11) := box17503_13_gram695_run8Rows.map Grid.ofRows
private theorem box17503_13_gram695_run8_eq : (box17503_13_gram695_run0.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a285)) = box17503_13_gram695_run8 := by decide +kernel

private def box17503_13_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram695_run8.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a042806420612082a5a285608492a182a1a28140818671))).map Grid.toRows)
private def box17503_13_gram695_run16 : Option (Grid 11) := box17503_13_gram695_run16Rows.map Grid.ofRows
private theorem box17503_13_gram695_run16_eq : (box17503_13_gram695_run8.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a042806420612082a5a285608492a182a1a28140818671)) = box17503_13_gram695_run16 := by decide +kernel

private def box17503_13_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram695_run16.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a0428064206120))).map Grid.toRows)
private def box17503_13_gram695_run24 : Option (Grid 11) := box17503_13_gram695_run24Rows.map Grid.ofRows
private theorem box17503_13_gram695_run24_eq : (box17503_13_gram695_run16.bind (run row17503Orientation.signs 8 0x42966482867184a082a042a0428064206120)) = box17503_13_gram695_run24 := by decide +kernel

private def box17503_13_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram695_run24.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_13_gram695_run32 : Option (Grid 11) := box17503_13_gram695_run32Rows.map Grid.ofRows
private theorem box17503_13_gram695_run32_eq : (box17503_13_gram695_run24.bind (run row17503Orientation.signs 1 0x4296)) = box17503_13_gram695_run32 := by decide +kernel

private theorem box17503_13_gram695_run : box17503_13_gram693_right.bind (run row17503Orientation.signs 33 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a28582544281a081a0412180421040818031) = box17503_13_gram695_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a28582544281a081a0412180421040818031 box17503_13_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a285 box17503_13_gram695_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x42966482867184a082a042a042806420612082a5a285608492a182a1a28140818671 box17503_13_gram695_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x42966482867184a082a042a0428064206120 box17503_13_gram695_run24_eq (box17503_13_gram695_run32_eq))))

def box17503_13_gram695 : Tree 11 := .close 33 0x42966482867184a082a042a042806420612082a5a285608492a182a1a2814081867184a082a042a0a9804280218082a5a28582544281a081a0412180421040818031
private theorem box17503_13_gram695_checked : box17503_13_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram693_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram695_run (by decide +kernel)

def box17503_13_gram693 : Tree 11 := .split 1 0x6120 1 8 (31925593088901) box17503_13_gram694 box17503_13_gram695
private theorem box17503_13_gram693_checked : box17503_13_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram693_run box17503_13_gram693_left_eq box17503_13_gram693_right_eq box17503_13_gram694_checked box17503_13_gram695_checked

def box17503_13_gram691 : Tree 11 := .split 5 0xa0414310408191a484a1 8 10 (-175480232555113) box17503_13_gram692 box17503_13_gram693
private theorem box17503_13_gram691_checked : box17503_13_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram687_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram691_run box17503_13_gram691_left_eq box17503_13_gram691_right_eq box17503_13_gram692_checked box17503_13_gram693_checked

def box17503_13_gram687 : Tree 11 := .split 3 0x618387312180 1 10 (125969007956762) box17503_13_gram688 box17503_13_gram691
private theorem box17503_13_gram687_checked : box17503_13_gram687.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram686_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram687_run box17503_13_gram687_left_eq box17503_13_gram687_right_eq box17503_13_gram688_checked box17503_13_gram691_checked

private def box17503_13_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram686_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram696_run0 : Option (Grid 11) := box17503_13_gram696_run0Rows.map Grid.ofRows
private theorem box17503_13_gram696_run0_eq : (box17503_13_gram686_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram696_run0 := by decide +kernel

private theorem box17503_13_gram696_run : box17503_13_gram686_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram696_run0 :=
  box17503_13_gram696_run0_eq

private def box17503_13_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram696_run0 0 0 1 10 (125969007956762) false).map Grid.toRows)
private def box17503_13_gram696_left : Option (Grid 11) := box17503_13_gram696_leftRows.map Grid.ofRows
private theorem box17503_13_gram696_left_eq : splitChild? row17503Orientation.signs box17503_13_gram696_run0 0 0 1 10 (125969007956762) false = box17503_13_gram696_left := by decide +kernel

private def box17503_13_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram696_run0 0 0 1 10 (125969007956762) true).map Grid.toRows)
private def box17503_13_gram696_right : Option (Grid 11) := box17503_13_gram696_rightRows.map Grid.ofRows
private theorem box17503_13_gram696_right_eq : splitChild? row17503Orientation.signs box17503_13_gram696_run0 0 0 1 10 (125969007956762) true = box17503_13_gram696_right := by decide +kernel

private def box17503_13_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram696_left.bind (run row17503Orientation.signs 7 0xa0419041408184a0a041408184a1))).map Grid.toRows)
private def box17503_13_gram697_run0 : Option (Grid 11) := box17503_13_gram697_run0Rows.map Grid.ofRows
private theorem box17503_13_gram697_run0_eq : (box17503_13_gram696_left.bind (run row17503Orientation.signs 7 0xa0419041408184a0a041408184a1)) = box17503_13_gram697_run0 := by decide +kernel

private theorem box17503_13_gram697_run : box17503_13_gram696_left.bind (run row17503Orientation.signs 7 0xa0419041408184a0a041408184a1) = box17503_13_gram697_run0 :=
  box17503_13_gram697_run0_eq

private def box17503_13_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram697_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram697_left : Option (Grid 11) := box17503_13_gram697_leftRows.map Grid.ofRows
private theorem box17503_13_gram697_left_eq : splitChild? row17503Orientation.signs box17503_13_gram697_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram697_left := by decide +kernel

private def box17503_13_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram697_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram697_right : Option (Grid 11) := box17503_13_gram697_rightRows.map Grid.ofRows
private theorem box17503_13_gram697_right_eq : splitChild? row17503Orientation.signs box17503_13_gram697_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram697_right := by decide +kernel

private def box17503_13_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram697_left.bind (run row17503Orientation.signs 2 0x91a884a0))).map Grid.toRows)
private def box17503_13_gram698_run0 : Option (Grid 11) := box17503_13_gram698_run0Rows.map Grid.ofRows
private theorem box17503_13_gram698_run0_eq : (box17503_13_gram697_left.bind (run row17503Orientation.signs 2 0x91a884a0)) = box17503_13_gram698_run0 := by decide +kernel

private theorem box17503_13_gram698_run : box17503_13_gram697_left.bind (run row17503Orientation.signs 2 0x91a884a0) = box17503_13_gram698_run0 :=
  box17503_13_gram698_run0_eq

private def box17503_13_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram698_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram698_left : Option (Grid 11) := box17503_13_gram698_leftRows.map Grid.ofRows
private theorem box17503_13_gram698_left_eq : splitChild? row17503Orientation.signs box17503_13_gram698_run0 0 0 1 8 (80014236450439) false = box17503_13_gram698_left := by decide +kernel

private def box17503_13_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram698_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram698_right : Option (Grid 11) := box17503_13_gram698_rightRows.map Grid.ofRows
private theorem box17503_13_gram698_right_eq : splitChild? row17503Orientation.signs box17503_13_gram698_run0 0 0 1 8 (80014236450439) true = box17503_13_gram698_right := by decide +kernel

private def box17503_13_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram698_left.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a041904184a042804210a0814081873180312180))).map Grid.toRows)
private def box17503_13_gram699_run0 : Option (Grid 11) := box17503_13_gram699_run0Rows.map Grid.ofRows
private theorem box17503_13_gram699_run0_eq : (box17503_13_gram698_left.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a041904184a042804210a0814081873180312180)) = box17503_13_gram699_run0 := by decide +kernel

private def box17503_13_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram699_run0.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a0419041))).map Grid.toRows)
private def box17503_13_gram699_run8 : Option (Grid 11) := box17503_13_gram699_run8Rows.map Grid.ofRows
private theorem box17503_13_gram699_run8_eq : (box17503_13_gram699_run0.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a0419041)) = box17503_13_gram699_run8 := by decide +kernel

private def box17503_13_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram699_run8.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5))).map Grid.toRows)
private def box17503_13_gram699_run16 : Option (Grid 11) := box17503_13_gram699_run16Rows.map Grid.ofRows
private theorem box17503_13_gram699_run16_eq : (box17503_13_gram699_run8.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5)) = box17503_13_gram699_run16 := by decide +kernel

private def box17503_13_gram699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram699_run16.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5))).map Grid.toRows)
private def box17503_13_gram699_run24 : Option (Grid 11) := box17503_13_gram699_run24Rows.map Grid.ofRows
private theorem box17503_13_gram699_run24_eq : (box17503_13_gram699_run16.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5)) = box17503_13_gram699_run24 := by decide +kernel

private def box17503_13_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram699_run24.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194))).map Grid.toRows)
private def box17503_13_gram699_run32 : Option (Grid 11) := box17503_13_gram699_run32Rows.map Grid.ofRows
private theorem box17503_13_gram699_run32_eq : (box17503_13_gram699_run24.bind (run row17503Orientation.signs 8 0x864286718721428021808240842061207296427682a5a28592a46194)) = box17503_13_gram699_run32 := by decide +kernel

private def box17503_13_gram699_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram699_run32.bind (run row17503Orientation.signs 6 0x864286718721428021808240))).map Grid.toRows)
private def box17503_13_gram699_run40 : Option (Grid 11) := box17503_13_gram699_run40Rows.map Grid.ofRows
private theorem box17503_13_gram699_run40_eq : (box17503_13_gram699_run32.bind (run row17503Orientation.signs 6 0x864286718721428021808240)) = box17503_13_gram699_run40 := by decide +kernel

private theorem box17503_13_gram699_run : box17503_13_gram698_left.bind (run row17503Orientation.signs 46 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a041904184a042804210a0814081873180312180) = box17503_13_gram699_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a041904184a042804210a0814081873180312180 box17503_13_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a0419041 box17503_13_gram699_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5 box17503_13_gram699_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5 box17503_13_gram699_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x864286718721428021808240842061207296427682a5a28592a46194 box17503_13_gram699_run32_eq (box17503_13_gram699_run40_eq)))))

def box17503_13_gram699 : Tree 11 := .close 46 0x864286718721428021808240842061207296427682a5a28592a4619491a2728182a04280218064a9729682a5a28592a4978184a082a0a980428082a5a2859084825474a174819081a041904184a042804210a0814081873180312180
private theorem box17503_13_gram699_checked : box17503_13_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram698_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram699_run (by decide +kernel)

private def box17503_13_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram698_right.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031))).map Grid.toRows)
private def box17503_13_gram700_run0 : Option (Grid 11) := box17503_13_gram700_run0Rows.map Grid.ofRows
private theorem box17503_13_gram700_run0_eq : (box17503_13_gram698_right.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031)) = box17503_13_gram700_run0 := by decide +kernel

private def box17503_13_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram700_run0.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081))).map Grid.toRows)
private def box17503_13_gram700_run8 : Option (Grid 11) := box17503_13_gram700_run8Rows.map Grid.ofRows
private theorem box17503_13_gram700_run8_eq : (box17503_13_gram700_run0.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081)) = box17503_13_gram700_run8 := by decide +kernel

private def box17503_13_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram700_run8.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a9))).map Grid.toRows)
private def box17503_13_gram700_run16 : Option (Grid 11) := box17503_13_gram700_run16Rows.map Grid.ofRows
private theorem box17503_13_gram700_run16_eq : (box17503_13_gram700_run8.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a9)) = box17503_13_gram700_run16 := by decide +kernel

private def box17503_13_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram700_run16.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a184214280))).map Grid.toRows)
private def box17503_13_gram700_run24 : Option (Grid 11) := box17503_13_gram700_run24Rows.map Grid.ofRows
private theorem box17503_13_gram700_run24_eq : (box17503_13_gram700_run16.bind (run row17503Orientation.signs 8 0x428682a5a2858692648292a184214280)) = box17503_13_gram700_run24 := by decide +kernel

private theorem box17503_13_gram700_run : box17503_13_gram698_right.bind (run row17503Orientation.signs 32 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031) = box17503_13_gram700_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031 box17503_13_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081 box17503_13_gram700_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a9 box17503_13_gram700_run16_eq (box17503_13_gram700_run24_eq)))

def box17503_13_gram700 : Tree 11 := .close 32 0x428682a5a2858692648292a18421428021808240429682a5a2858254428064a982a5a28592a48254a980428042819081a04184a042a0218091a8a08140818031
private theorem box17503_13_gram700_checked : box17503_13_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram698_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram700_run (by decide +kernel)

def box17503_13_gram698 : Tree 11 := .split 2 0x91a884a0 1 8 (80014236450439) box17503_13_gram699 box17503_13_gram700
private theorem box17503_13_gram698_checked : box17503_13_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram697_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram698_run box17503_13_gram698_left_eq box17503_13_gram698_right_eq box17503_13_gram699_checked box17503_13_gram700_checked

private theorem box17503_13_gram701_run : box17503_13_gram697_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram697_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram697_right

private def box17503_13_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram697_right 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram701_left : Option (Grid 11) := box17503_13_gram701_leftRows.map Grid.ofRows
private theorem box17503_13_gram701_left_eq : splitChild? row17503Orientation.signs box17503_13_gram697_right 0 0 1 8 (80014236450439) false = box17503_13_gram701_left := by decide +kernel

private def box17503_13_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram697_right 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram701_right : Option (Grid 11) := box17503_13_gram701_rightRows.map Grid.ofRows
private theorem box17503_13_gram701_right_eq : splitChild? row17503Orientation.signs box17503_13_gram697_right 0 0 1 8 (80014236450439) true = box17503_13_gram701_right := by decide +kernel

private def box17503_13_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram701_left.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a042802180421050a8a081408180312180))).map Grid.toRows)
private def box17503_13_gram702_run0 : Option (Grid 11) := box17503_13_gram702_run0Rows.map Grid.ofRows
private theorem box17503_13_gram702_run0_eq : (box17503_13_gram701_left.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a042802180421050a8a081408180312180)) = box17503_13_gram702_run0 := by decide +kernel

private def box17503_13_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram702_run0.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a0))).map Grid.toRows)
private def box17503_13_gram702_run8 : Option (Grid 11) := box17503_13_gram702_run8Rows.map Grid.ofRows
private theorem box17503_13_gram702_run8_eq : (box17503_13_gram702_run0.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a0)) = box17503_13_gram702_run8 := by decide +kernel

private def box17503_13_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram702_run8.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1))).map Grid.toRows)
private def box17503_13_gram702_run16 : Option (Grid 11) := box17503_13_gram702_run16Rows.map Grid.ofRows
private theorem box17503_13_gram702_run16_eq : (box17503_13_gram702_run8.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1)) = box17503_13_gram702_run16 := by decide +kernel

private def box17503_13_gram702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram702_run16.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a0825082))).map Grid.toRows)
private def box17503_13_gram702_run24 : Option (Grid 11) := box17503_13_gram702_run24Rows.map Grid.ofRows
private theorem box17503_13_gram702_run24_eq : (box17503_13_gram702_run16.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a0825082)) = box17503_13_gram702_run24 := by decide +kernel

private def box17503_13_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram702_run24.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a0))).map Grid.toRows)
private def box17503_13_gram702_run32 : Option (Grid 11) := box17503_13_gram702_run32Rows.map Grid.ofRows
private theorem box17503_13_gram702_run32_eq : (box17503_13_gram702_run24.bind (run row17503Orientation.signs 8 0x8064804386926482608260524381408184a092a0)) = box17503_13_gram702_run32 := by decide +kernel

private def box17503_13_gram702_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram702_run32.bind (run row17503Orientation.signs 2 0x80648043))).map Grid.toRows)
private def box17503_13_gram702_run40 : Option (Grid 11) := box17503_13_gram702_run40Rows.map Grid.ofRows
private theorem box17503_13_gram702_run40_eq : (box17503_13_gram702_run32.bind (run row17503Orientation.signs 2 0x80648043)) = box17503_13_gram702_run40 := by decide +kernel

private theorem box17503_13_gram702_run : box17503_13_gram701_left.bind (run row17503Orientation.signs 42 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a042802180421050a8a081408180312180) = box17503_13_gram702_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a042802180421050a8a081408180312180 box17503_13_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a0 box17503_13_gram702_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1 box17503_13_gram702_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a0825082 box17503_13_gram702_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8064804386926482608260524381408184a092a0 box17503_13_gram702_run32_eq (box17503_13_gram702_run40_eq)))))

def box17503_13_gram702 : Tree 11 := .close 42 0x8064804386926482608260524381408184a092a08490648082a5a28590a28692a082508292a1908182a0218082a5a28591a282a1a281a98082a5a28590848254904184a042802180421050a8a081408180312180
private theorem box17503_13_gram702_checked : box17503_13_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram701_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram702_run (by decide +kernel)

private def box17503_13_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram701_right.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254a9804280421084a02180a08140818031))).map Grid.toRows)
private def box17503_13_gram703_run0 : Option (Grid 11) := box17503_13_gram703_run0Rows.map Grid.ofRows
private theorem box17503_13_gram703_run0_eq : (box17503_13_gram701_right.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254a9804280421084a02180a08140818031)) = box17503_13_gram703_run0 := by decide +kernel

private def box17503_13_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram703_run0.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254))).map Grid.toRows)
private def box17503_13_gram703_run8 : Option (Grid 11) := box17503_13_gram703_run8Rows.map Grid.ofRows
private theorem box17503_13_gram703_run8_eq : (box17503_13_gram703_run0.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254)) = box17503_13_gram703_run8 := by decide +kernel

private def box17503_13_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram703_run8.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a4))).map Grid.toRows)
private def box17503_13_gram703_run16 : Option (Grid 11) := box17503_13_gram703_run16Rows.map Grid.ofRows
private theorem box17503_13_gram703_run16_eq : (box17503_13_gram703_run8.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a4)) = box17503_13_gram703_run16 := by decide +kernel

private def box17503_13_gram703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram703_run16.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a082))).map Grid.toRows)
private def box17503_13_gram703_run24 : Option (Grid 11) := box17503_13_gram703_run24Rows.map Grid.ofRows
private theorem box17503_13_gram703_run24_eq : (box17503_13_gram703_run16.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a082)) = box17503_13_gram703_run24 := by decide +kernel

private def box17503_13_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram703_run24.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081))).map Grid.toRows)
private def box17503_13_gram703_run32 : Option (Grid 11) := box17503_13_gram703_run32Rows.map Grid.ofRows
private theorem box17503_13_gram703_run32_eq : (box17503_13_gram703_run24.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081)) = box17503_13_gram703_run32 := by decide +kernel

private def box17503_13_gram703_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram703_run32.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a17481))).map Grid.toRows)
private def box17503_13_gram703_run40 : Option (Grid 11) := box17503_13_gram703_run40Rows.map Grid.ofRows
private theorem box17503_13_gram703_run40_eq : (box17503_13_gram703_run32.bind (run row17503Orientation.signs 8 0xa852a27172612180824061204276619474a172a17481)) = box17503_13_gram703_run40 := by decide +kernel

private def box17503_13_gram703_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram703_run40.bind (run row17503Orientation.signs 3 0xa852a2717261))).map Grid.toRows)
private def box17503_13_gram703_run48 : Option (Grid 11) := box17503_13_gram703_run48Rows.map Grid.ofRows
private theorem box17503_13_gram703_run48_eq : (box17503_13_gram703_run40.bind (run row17503Orientation.signs 3 0xa852a2717261)) = box17503_13_gram703_run48 := by decide +kernel

private theorem box17503_13_gram703_run : box17503_13_gram701_right.bind (run row17503Orientation.signs 51 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254a9804280421084a02180a08140818031) = box17503_13_gram703_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254a9804280421084a02180a08140818031 box17503_13_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254 box17503_13_gram703_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a4 box17503_13_gram703_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a082 box17503_13_gram703_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081 box17503_13_gram703_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27172612180824061204276619474a172a17481 box17503_13_gram703_run40_eq (box17503_13_gram703_run48_eq))))))

def box17503_13_gram703 : Tree 11 := .close 51 0xa852a27172612180824061204276619474a172a174818490648091a290a28692605292a19081a980218050a8729682a5a28591a2a08292a1908184a082a0218082a5a28590a491a2a08282a0a28582a082a5a2858254a9804280421084a02180a08140818031
private theorem box17503_13_gram703_checked : box17503_13_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram701_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram703_run (by decide +kernel)

def box17503_13_gram701 : Tree 11 := .split 0 0x0 1 8 (80014236450439) box17503_13_gram702 box17503_13_gram703
private theorem box17503_13_gram701_checked : box17503_13_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram697_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram701_run box17503_13_gram701_left_eq box17503_13_gram701_right_eq box17503_13_gram702_checked box17503_13_gram703_checked

def box17503_13_gram697 : Tree 11 := .split 7 0xa0419041408184a0a041408184a1 8 10 (-175480232555113) box17503_13_gram698 box17503_13_gram701
private theorem box17503_13_gram697_checked : box17503_13_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram696_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram697_run box17503_13_gram697_left_eq box17503_13_gram697_right_eq box17503_13_gram698_checked box17503_13_gram701_checked

private def box17503_13_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram696_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1))).map Grid.toRows)
private def box17503_13_gram704_run0 : Option (Grid 11) := box17503_13_gram704_run0Rows.map Grid.ofRows
private theorem box17503_13_gram704_run0_eq : (box17503_13_gram696_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1)) = box17503_13_gram704_run0 := by decide +kernel

private theorem box17503_13_gram704_run : box17503_13_gram696_right.bind (run row17503Orientation.signs 5 0xa0419041408191a484a1) = box17503_13_gram704_run0 :=
  box17503_13_gram704_run0_eq

private def box17503_13_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram704_run0 0 0 8 10 (-175480232555113) false).map Grid.toRows)
private def box17503_13_gram704_left : Option (Grid 11) := box17503_13_gram704_leftRows.map Grid.ofRows
private theorem box17503_13_gram704_left_eq : splitChild? row17503Orientation.signs box17503_13_gram704_run0 0 0 8 10 (-175480232555113) false = box17503_13_gram704_left := by decide +kernel

private def box17503_13_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram704_run0 0 0 8 10 (-175480232555113) true).map Grid.toRows)
private def box17503_13_gram704_right : Option (Grid 11) := box17503_13_gram704_rightRows.map Grid.ofRows
private theorem box17503_13_gram704_right_eq : splitChild? row17503Orientation.signs box17503_13_gram704_run0 0 0 8 10 (-175480232555113) true = box17503_13_gram704_right := by decide +kernel

private def box17503_13_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram704_left.bind (run row17503Orientation.signs 7 0x619484a964a9a980908191a887a1))).map Grid.toRows)
private def box17503_13_gram705_run0 : Option (Grid 11) := box17503_13_gram705_run0Rows.map Grid.ofRows
private theorem box17503_13_gram705_run0_eq : (box17503_13_gram704_left.bind (run row17503Orientation.signs 7 0x619484a964a9a980908191a887a1)) = box17503_13_gram705_run0 := by decide +kernel

private theorem box17503_13_gram705_run : box17503_13_gram704_left.bind (run row17503Orientation.signs 7 0x619484a964a9a980908191a887a1) = box17503_13_gram705_run0 :=
  box17503_13_gram705_run0_eq

private def box17503_13_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram705_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram705_left : Option (Grid 11) := box17503_13_gram705_leftRows.map Grid.ofRows
private theorem box17503_13_gram705_left_eq : splitChild? row17503Orientation.signs box17503_13_gram705_run0 0 0 1 8 (80014236450439) false = box17503_13_gram705_left := by decide +kernel

private def box17503_13_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram705_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram705_right : Option (Grid 11) := box17503_13_gram705_rightRows.map Grid.ofRows
private theorem box17503_13_gram705_right_eq : splitChild? row17503Orientation.signs box17503_13_gram705_run0 0 0 1 8 (80014236450439) true = box17503_13_gram705_right := by decide +kernel

private def box17503_13_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram705_left.bind (run row17503Orientation.signs 8 0x42966482428082404210429692a14081867180312180))).map Grid.toRows)
private def box17503_13_gram706_run0 : Option (Grid 11) := box17503_13_gram706_run0Rows.map Grid.ofRows
private theorem box17503_13_gram706_run0_eq : (box17503_13_gram705_left.bind (run row17503Orientation.signs 8 0x42966482428082404210429692a14081867180312180)) = box17503_13_gram706_run0 := by decide +kernel

private def box17503_13_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram706_run0.bind (run row17503Orientation.signs 3 0x429664824280))).map Grid.toRows)
private def box17503_13_gram706_run8 : Option (Grid 11) := box17503_13_gram706_run8Rows.map Grid.ofRows
private theorem box17503_13_gram706_run8_eq : (box17503_13_gram706_run0.bind (run row17503Orientation.signs 3 0x429664824280)) = box17503_13_gram706_run8 := by decide +kernel

private theorem box17503_13_gram706_run : box17503_13_gram705_left.bind (run row17503Orientation.signs 11 0x42966482428082404210429692a14081867180312180) = box17503_13_gram706_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x42966482428082404210429692a14081867180312180 box17503_13_gram706_run0_eq (box17503_13_gram706_run8_eq)

def box17503_13_gram706 : Tree 11 := .close 11 0x42966482428082404210429692a14081867180312180
private theorem box17503_13_gram706_checked : box17503_13_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram705_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram706_run (by decide +kernel)

private def box17503_13_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram705_right.bind (run row17503Orientation.signs 8 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a890a8a098718387a1a081908140818031))).map Grid.toRows)
private def box17503_13_gram707_run0 : Option (Grid 11) := box17503_13_gram707_run0Rows.map Grid.ofRows
private theorem box17503_13_gram707_run0_eq : (box17503_13_gram705_right.bind (run row17503Orientation.signs 8 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a890a8a098718387a1a081908140818031)) = box17503_13_gram707_run0 := by decide +kernel

private def box17503_13_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram707_run0.bind (run row17503Orientation.signs 8 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a8))).map Grid.toRows)
private def box17503_13_gram707_run8 : Option (Grid 11) := box17503_13_gram707_run8Rows.map Grid.ofRows
private theorem box17503_13_gram707_run8_eq : (box17503_13_gram707_run0.bind (run row17503Orientation.signs 8 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a8)) = box17503_13_gram707_run8 := by decide +kernel

private def box17503_13_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram707_run8.bind (run row17503Orientation.signs 8 0x42966482928186718271726142802180824061a9429682a5))).map Grid.toRows)
private def box17503_13_gram707_run16 : Option (Grid 11) := box17503_13_gram707_run16Rows.map Grid.ofRows
private theorem box17503_13_gram707_run16_eq : (box17503_13_gram707_run8.bind (run row17503Orientation.signs 8 0x42966482928186718271726142802180824061a9429682a5)) = box17503_13_gram707_run16 := by decide +kernel

private def box17503_13_gram707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram707_run16.bind (run row17503Orientation.signs 4 0x4296648292818671))).map Grid.toRows)
private def box17503_13_gram707_run24 : Option (Grid 11) := box17503_13_gram707_run24Rows.map Grid.ofRows
private theorem box17503_13_gram707_run24_eq : (box17503_13_gram707_run16.bind (run row17503Orientation.signs 4 0x4296648292818671)) = box17503_13_gram707_run24 := by decide +kernel

private theorem box17503_13_gram707_run : box17503_13_gram705_right.bind (run row17503Orientation.signs 28 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a890a8a098718387a1a081908140818031) = box17503_13_gram707_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a890a8a098718387a1a081908140818031 box17503_13_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a8 box17503_13_gram707_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x42966482928186718271726142802180824061a9429682a5 box17503_13_gram707_run16_eq (box17503_13_gram707_run24_eq)))

def box17503_13_gram707 : Tree 11 := .close 28 0x42966482928186718271726142802180824061a9429682a5a285619484a092a042a08490a98091a890a8a098718387a1a081908140818031
private theorem box17503_13_gram707_checked : box17503_13_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram705_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram707_run (by decide +kernel)

def box17503_13_gram705 : Tree 11 := .split 7 0x619484a964a9a980908191a887a1 1 8 (80014236450439) box17503_13_gram706 box17503_13_gram707
private theorem box17503_13_gram705_checked : box17503_13_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram704_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram705_run box17503_13_gram705_left_eq box17503_13_gram705_right_eq box17503_13_gram706_checked box17503_13_gram707_checked

private def box17503_13_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram704_right.bind (run row17503Orientation.signs 2 0x91a882a5))).map Grid.toRows)
private def box17503_13_gram708_run0 : Option (Grid 11) := box17503_13_gram708_run0Rows.map Grid.ofRows
private theorem box17503_13_gram708_run0_eq : (box17503_13_gram704_right.bind (run row17503Orientation.signs 2 0x91a882a5)) = box17503_13_gram708_run0 := by decide +kernel

private theorem box17503_13_gram708_run : box17503_13_gram704_right.bind (run row17503Orientation.signs 2 0x91a882a5) = box17503_13_gram708_run0 :=
  box17503_13_gram708_run0_eq

private def box17503_13_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram708_run0 0 0 1 8 (80014236450439) false).map Grid.toRows)
private def box17503_13_gram708_left : Option (Grid 11) := box17503_13_gram708_leftRows.map Grid.ofRows
private theorem box17503_13_gram708_left_eq : splitChild? row17503Orientation.signs box17503_13_gram708_run0 0 0 1 8 (80014236450439) false = box17503_13_gram708_left := by decide +kernel

private def box17503_13_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram708_run0 0 0 1 8 (80014236450439) true).map Grid.toRows)
private def box17503_13_gram708_right : Option (Grid 11) := box17503_13_gram708_rightRows.map Grid.ofRows
private theorem box17503_13_gram708_right_eq : splitChild? row17503Orientation.signs box17503_13_gram708_run0 0 0 1 8 (80014236450439) true = box17503_13_gram708_right := by decide +kernel

private def box17503_13_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram708_left.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081a0414280421084a19081408180312180))).map Grid.toRows)
private def box17503_13_gram709_run0 : Option (Grid 11) := box17503_13_gram709_run0Rows.map Grid.ofRows
private theorem box17503_13_gram709_run0_eq : (box17503_13_gram708_left.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081a0414280421084a19081408180312180)) = box17503_13_gram709_run0 := by decide +kernel

private def box17503_13_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram709_run0.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081))).map Grid.toRows)
private def box17503_13_gram709_run8 : Option (Grid 11) := box17503_13_gram709_run8Rows.map Grid.ofRows
private theorem box17503_13_gram709_run8_eq : (box17503_13_gram709_run0.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081)) = box17503_13_gram709_run8 := by decide +kernel

private def box17503_13_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram709_run8.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5))).map Grid.toRows)
private def box17503_13_gram709_run16 : Option (Grid 11) := box17503_13_gram709_run16Rows.map Grid.ofRows
private theorem box17503_13_gram709_run16_eq : (box17503_13_gram709_run8.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5)) = box17503_13_gram709_run16 := by decide +kernel

private def box17503_13_gram709_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram709_run16.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a9802180))).map Grid.toRows)
private def box17503_13_gram709_run24 : Option (Grid 11) := box17503_13_gram709_run24Rows.map Grid.ofRows
private theorem box17503_13_gram709_run24_eq : (box17503_13_gram709_run16.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a9802180)) = box17503_13_gram709_run24 := by decide +kernel

private def box17503_13_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram709_run24.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a2))).map Grid.toRows)
private def box17503_13_gram709_run32 : Option (Grid 11) := box17503_13_gram709_run32Rows.map Grid.ofRows
private theorem box17503_13_gram709_run32_eq : (box17503_13_gram709_run24.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a2)) = box17503_13_gram709_run32 := by decide +kernel

private def box17503_13_gram709_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram709_run32.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285))).map Grid.toRows)
private def box17503_13_gram709_run40 : Option (Grid 11) := box17503_13_gram709_run40Rows.map Grid.ofRows
private theorem box17503_13_gram709_run40_eq : (box17503_13_gram709_run32.bind (run row17503Orientation.signs 8 0x8642862142802180824064a961a9429682a5a285)) = box17503_13_gram709_run40 := by decide +kernel

private def box17503_13_gram709_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram709_run40.bind (run row17503Orientation.signs 2 0x86428621))).map Grid.toRows)
private def box17503_13_gram709_run48 : Option (Grid 11) := box17503_13_gram709_run48Rows.map Grid.ofRows
private theorem box17503_13_gram709_run48_eq : (box17503_13_gram709_run40.bind (run row17503Orientation.signs 2 0x86428621)) = box17503_13_gram709_run48 := by decide +kernel

private theorem box17503_13_gram709_run : box17503_13_gram708_left.bind (run row17503Orientation.signs 50 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081a0414280421084a19081408180312180) = box17503_13_gram709_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081a0414280421084a19081408180312180 box17503_13_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081 box17503_13_gram709_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5 box17503_13_gram709_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a9802180 box17503_13_gram709_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a2 box17503_13_gram709_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x8642862142802180824064a961a9429682a5a285 box17503_13_gram709_run40_eq (box17503_13_gram709_run48_eq))))))

def box17503_13_gram709 : Tree 11 := .close 50 0x8642862142802180824064a961a9429682a5a285619491a2a692849064802180a94090a28692a082605292a1908182a0a980218050a882a5a28591a2a08282a0a98082a5a285408184a082a0a2858254a0814081a0414280421084a19081408180312180
private theorem box17503_13_gram709_checked : box17503_13_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram709_run (by decide +kernel)

private def box17503_13_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram708_right.bind (run row17503Orientation.signs 8 0x53a84296a38592a1a321218064a953a882a5a28582548490a98042804210321093819081a321218091a884a1a08140818031))).map Grid.toRows)
private def box17503_13_gram710_run0 : Option (Grid 11) := box17503_13_gram710_run0Rows.map Grid.ofRows
private theorem box17503_13_gram710_run0_eq : (box17503_13_gram708_right.bind (run row17503Orientation.signs 8 0x53a84296a38592a1a321218064a953a882a5a28582548490a98042804210321093819081a321218091a884a1a08140818031)) = box17503_13_gram710_run0 := by decide +kernel

private def box17503_13_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram710_run0.bind (run row17503Orientation.signs 8 0x53a84296a38592a1a321218064a953a882a5a28582548490a9804280421032109381))).map Grid.toRows)
private def box17503_13_gram710_run8 : Option (Grid 11) := box17503_13_gram710_run8Rows.map Grid.ofRows
private theorem box17503_13_gram710_run8_eq : (box17503_13_gram710_run0.bind (run row17503Orientation.signs 8 0x53a84296a38592a1a321218064a953a882a5a28582548490a9804280421032109381)) = box17503_13_gram710_run8 := by decide +kernel

private def box17503_13_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram710_run8.bind (run row17503Orientation.signs 8 0x53a84296a38592a1a321218064a953a882a5))).map Grid.toRows)
private def box17503_13_gram710_run16 : Option (Grid 11) := box17503_13_gram710_run16Rows.map Grid.ofRows
private theorem box17503_13_gram710_run16_eq : (box17503_13_gram710_run8.bind (run row17503Orientation.signs 8 0x53a84296a38592a1a321218064a953a882a5)) = box17503_13_gram710_run16 := by decide +kernel

private def box17503_13_gram710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram710_run16.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_13_gram710_run24 : Option (Grid 11) := box17503_13_gram710_run24Rows.map Grid.ofRows
private theorem box17503_13_gram710_run24_eq : (box17503_13_gram710_run16.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_13_gram710_run24 := by decide +kernel

private theorem box17503_13_gram710_run : box17503_13_gram708_right.bind (run row17503Orientation.signs 25 0x53a84296a38592a1a321218064a953a882a5a28582548490a98042804210321093819081a321218091a884a1a08140818031) = box17503_13_gram710_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x53a84296a38592a1a321218064a953a882a5a28582548490a98042804210321093819081a321218091a884a1a08140818031 box17503_13_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x53a84296a38592a1a321218064a953a882a5a28582548490a9804280421032109381 box17503_13_gram710_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x53a84296a38592a1a321218064a953a882a5 box17503_13_gram710_run16_eq (box17503_13_gram710_run24_eq)))

private def box17503_13_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram710_run24 0 0 1 10 (138346814106349) false).map Grid.toRows)
private def box17503_13_gram710_left : Option (Grid 11) := box17503_13_gram710_leftRows.map Grid.ofRows
private theorem box17503_13_gram710_left_eq : splitChild? row17503Orientation.signs box17503_13_gram710_run24 0 0 1 10 (138346814106349) false = box17503_13_gram710_left := by decide +kernel

private def box17503_13_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram710_run24 0 0 1 10 (138346814106349) true).map Grid.toRows)
private def box17503_13_gram710_right : Option (Grid 11) := box17503_13_gram710_rightRows.map Grid.ofRows
private theorem box17503_13_gram710_right_eq : splitChild? row17503Orientation.signs box17503_13_gram710_run24 0 0 1 10 (138346814106349) true = box17503_13_gram710_right := by decide +kernel

private def box17503_13_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram710_left.bind (run row17503Orientation.signs 8 0xa082218082a5a2858254428084a1a041))).map Grid.toRows)
private def box17503_13_gram711_run0 : Option (Grid 11) := box17503_13_gram711_run0Rows.map Grid.ofRows
private theorem box17503_13_gram711_run0_eq : (box17503_13_gram710_left.bind (run row17503Orientation.signs 8 0xa082218082a5a2858254428084a1a041)) = box17503_13_gram711_run0 := by decide +kernel

private theorem box17503_13_gram711_run : box17503_13_gram710_left.bind (run row17503Orientation.signs 8 0xa082218082a5a2858254428084a1a041) = box17503_13_gram711_run0 :=
  box17503_13_gram711_run0_eq

private def box17503_13_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram711_run0 0 0 8 10 (-163102426405526) false).map Grid.toRows)
private def box17503_13_gram711_left : Option (Grid 11) := box17503_13_gram711_leftRows.map Grid.ofRows
private theorem box17503_13_gram711_left_eq : splitChild? row17503Orientation.signs box17503_13_gram711_run0 0 0 8 10 (-163102426405526) false = box17503_13_gram711_left := by decide +kernel

private def box17503_13_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram711_run0 0 0 8 10 (-163102426405526) true).map Grid.toRows)
private def box17503_13_gram711_right : Option (Grid 11) := box17503_13_gram711_rightRows.map Grid.ofRows
private theorem box17503_13_gram711_right_eq : splitChild? row17503Orientation.signs box17503_13_gram711_run0 0 0 8 10 (-163102426405526) true = box17503_13_gram711_right := by decide +kernel

private def box17503_13_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram711_left.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a882a595a3a69287a184a192a1a081a980))).map Grid.toRows)
private def box17503_13_gram712_run0 : Option (Grid 11) := box17503_13_gram712_run0Rows.map Grid.ofRows
private theorem box17503_13_gram712_run0_eq : (box17503_13_gram711_left.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a882a595a3a69287a184a192a1a081a980)) = box17503_13_gram712_run0 := by decide +kernel

private def box17503_13_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram712_run0.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a8))).map Grid.toRows)
private def box17503_13_gram712_run8 : Option (Grid 11) := box17503_13_gram712_run8Rows.map Grid.ofRows
private theorem box17503_13_gram712_run8_eq : (box17503_13_gram712_run0.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a8)) = box17503_13_gram712_run8 := by decide +kernel

private def box17503_13_gram712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram712_run8.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321))).map Grid.toRows)
private def box17503_13_gram712_run16 : Option (Grid 11) := box17503_13_gram712_run16Rows.map Grid.ofRows
private theorem box17503_13_gram712_run16_eq : (box17503_13_gram712_run8.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321)) = box17503_13_gram712_run16 := by decide +kernel

private def box17503_13_gram712_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram712_run16.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a285))).map Grid.toRows)
private def box17503_13_gram712_run24 : Option (Grid 11) := box17503_13_gram712_run24Rows.map Grid.ofRows
private theorem box17503_13_gram712_run24_eq : (box17503_13_gram712_run16.bind (run row17503Orientation.signs 8 0x6194916491a26482618261528671872121808240612051987296429682a5a285)) = box17503_13_gram712_run24 := by decide +kernel

private def box17503_13_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram712_run24.bind (run row17503Orientation.signs 8 0x6194916491a264826182615286718721))).map Grid.toRows)
private def box17503_13_gram712_run32 : Option (Grid 11) := box17503_13_gram712_run32Rows.map Grid.ofRows
private theorem box17503_13_gram712_run32_eq : (box17503_13_gram712_run24.bind (run row17503Orientation.signs 8 0x6194916491a264826182615286718721)) = box17503_13_gram712_run32 := by decide +kernel

private theorem box17503_13_gram712_run : box17503_13_gram711_left.bind (run row17503Orientation.signs 40 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a882a595a3a69287a184a192a1a081a980) = box17503_13_gram712_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a882a595a3a69287a184a192a1a081a980 box17503_13_gram712_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a8 box17503_13_gram712_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321 box17503_13_gram712_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x6194916491a26482618261528671872121808240612051987296429682a5a285 box17503_13_gram712_run24_eq (box17503_13_gram712_run32_eq))))

def box17503_13_gram712 : Tree 11 := .close 40 0x6194916491a26482618261528671872121808240612051987296429682a5a2856194825495a36592605297819381a321a9804280218064a995a893a891a850a882a595a3a69287a184a192a1a081a980
private theorem box17503_13_gram712_checked : box17503_13_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram711_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram712_run (by decide +kernel)

private def box17503_13_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram711_right.bind (run row17503Orientation.signs 8 0x806460828690849090a286929052605292a182a050a882a5a28595a3a08282a1a081))).map Grid.toRows)
private def box17503_13_gram713_run0 : Option (Grid 11) := box17503_13_gram713_run0Rows.map Grid.ofRows
private theorem box17503_13_gram713_run0_eq : (box17503_13_gram711_right.bind (run row17503Orientation.signs 8 0x806460828690849090a286929052605292a182a050a882a5a28595a3a08282a1a081)) = box17503_13_gram713_run0 := by decide +kernel

private def box17503_13_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram713_run0.bind (run row17503Orientation.signs 8 0x806460828690849090a286929052605292a1))).map Grid.toRows)
private def box17503_13_gram713_run8 : Option (Grid 11) := box17503_13_gram713_run8Rows.map Grid.ofRows
private theorem box17503_13_gram713_run8_eq : (box17503_13_gram713_run0.bind (run row17503Orientation.signs 8 0x806460828690849090a286929052605292a1)) = box17503_13_gram713_run8 := by decide +kernel

private def box17503_13_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram713_run8.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_13_gram713_run16 : Option (Grid 11) := box17503_13_gram713_run16Rows.map Grid.ofRows
private theorem box17503_13_gram713_run16_eq : (box17503_13_gram713_run8.bind (run row17503Orientation.signs 1 0x8064)) = box17503_13_gram713_run16 := by decide +kernel

private theorem box17503_13_gram713_run : box17503_13_gram711_right.bind (run row17503Orientation.signs 17 0x806460828690849090a286929052605292a182a050a882a5a28595a3a08282a1a081) = box17503_13_gram713_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x806460828690849090a286929052605292a182a050a882a5a28595a3a08282a1a081 box17503_13_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x806460828690849090a286929052605292a1 box17503_13_gram713_run8_eq (box17503_13_gram713_run16_eq))

def box17503_13_gram713 : Tree 11 := .close 17 0x806460828690849090a286929052605292a182a050a882a5a28595a3a08282a1a081
private theorem box17503_13_gram713_checked : box17503_13_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram711_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram713_run (by decide +kernel)

def box17503_13_gram711 : Tree 11 := .split 8 0xa082218082a5a2858254428084a1a041 8 10 (-163102426405526) box17503_13_gram712 box17503_13_gram713
private theorem box17503_13_gram711_checked : box17503_13_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram710_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram711_run box17503_13_gram711_left_eq box17503_13_gram711_right_eq box17503_13_gram712_checked box17503_13_gram713_checked

private def box17503_13_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram710_right.bind (run row17503Orientation.signs 8 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a980428091a891a451a495a387a184a1a081a321))).map Grid.toRows)
private def box17503_13_gram714_run0 : Option (Grid 11) := box17503_13_gram714_run0Rows.map Grid.ofRows
private theorem box17503_13_gram714_run0_eq : (box17503_13_gram710_right.bind (run row17503Orientation.signs 8 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a980428091a891a451a495a387a184a1a081a321)) = box17503_13_gram714_run0 := by decide +kernel

private def box17503_13_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram714_run0.bind (run row17503Orientation.signs 8 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a9804280))).map Grid.toRows)
private def box17503_13_gram714_run8 : Option (Grid 11) := box17503_13_gram714_run8Rows.map Grid.ofRows
private theorem box17503_13_gram714_run8_eq : (box17503_13_gram714_run0.bind (run row17503Orientation.signs 8 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a9804280)) = box17503_13_gram714_run8 := by decide +kernel

private def box17503_13_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram714_run8.bind (run row17503Orientation.signs 8 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a3))).map Grid.toRows)
private def box17503_13_gram714_run16 : Option (Grid 11) := box17503_13_gram714_run16Rows.map Grid.ofRows
private theorem box17503_13_gram714_run16_eq : (box17503_13_gram714_run8.bind (run row17503Orientation.signs 8 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a3)) = box17503_13_gram714_run16 := by decide +kernel

private def box17503_13_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram714_run16.bind (run row17503Orientation.signs 8 0x429664926482645292a18671428021808240429661946592645261524081))).map Grid.toRows)
private def box17503_13_gram714_run24 : Option (Grid 11) := box17503_13_gram714_run24Rows.map Grid.ofRows
private theorem box17503_13_gram714_run24_eq : (box17503_13_gram714_run16.bind (run row17503Orientation.signs 8 0x429664926482645292a18671428021808240429661946592645261524081)) = box17503_13_gram714_run24 := by decide +kernel

private def box17503_13_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram714_run24.bind (run row17503Orientation.signs 7 0x429664926482645292a186714280))).map Grid.toRows)
private def box17503_13_gram714_run32 : Option (Grid 11) := box17503_13_gram714_run32Rows.map Grid.ofRows
private theorem box17503_13_gram714_run32_eq : (box17503_13_gram714_run24.bind (run row17503Orientation.signs 7 0x429664926482645292a186714280)) = box17503_13_gram714_run32 := by decide +kernel

private theorem box17503_13_gram714_run : box17503_13_gram710_right.bind (run row17503Orientation.signs 39 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a980428091a891a451a495a387a184a1a081a321) = box17503_13_gram714_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a980428091a891a451a495a387a184a1a081a321 box17503_13_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a9804280 box17503_13_gram714_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a3 box17503_13_gram714_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x429664926482645292a18671428021808240429661946592645261524081 box17503_13_gram714_run24_eq (box17503_13_gram714_run32_eq))))

def box17503_13_gram714 : Tree 11 := .close 39 0x429664926482645292a186714280218082404296619465926452615240818490a980428082a5a285825495a354a354a2659292a1938143819081a980428091a891a451a495a387a184a1a081a321
private theorem box17503_13_gram714_checked : box17503_13_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram710_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram714_run (by decide +kernel)

def box17503_13_gram710 : Tree 11 := .split 25 0x53a84296a38592a1a321218064a953a882a5a28582548490a98042804210321093819081a321218091a884a1a08140818031 1 10 (138346814106349) box17503_13_gram711 box17503_13_gram714
private theorem box17503_13_gram710_checked : box17503_13_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram708_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram710_run box17503_13_gram710_left_eq box17503_13_gram710_right_eq box17503_13_gram711_checked box17503_13_gram714_checked

def box17503_13_gram708 : Tree 11 := .split 2 0x91a882a5 1 8 (80014236450439) box17503_13_gram709 box17503_13_gram710
private theorem box17503_13_gram708_checked : box17503_13_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram704_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram708_run box17503_13_gram708_left_eq box17503_13_gram708_right_eq box17503_13_gram709_checked box17503_13_gram710_checked

def box17503_13_gram704 : Tree 11 := .split 5 0xa0419041408191a484a1 8 10 (-175480232555113) box17503_13_gram705 box17503_13_gram708
private theorem box17503_13_gram704_checked : box17503_13_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram696_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram704_run box17503_13_gram704_left_eq box17503_13_gram704_right_eq box17503_13_gram705_checked box17503_13_gram708_checked

def box17503_13_gram696 : Tree 11 := .split 1 0x8031 1 10 (125969007956762) box17503_13_gram697 box17503_13_gram704
private theorem box17503_13_gram696_checked : box17503_13_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram686_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram696_run box17503_13_gram696_left_eq box17503_13_gram696_right_eq box17503_13_gram697_checked box17503_13_gram704_checked

def box17503_13_gram686 : Tree 11 := .split 6 0x82a5a28582a5a28582a5a285 1 8 (55969914769670) box17503_13_gram687 box17503_13_gram696
theorem box17503_13_gram686_checked : box17503_13_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram685_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram686_run box17503_13_gram686_left_eq box17503_13_gram686_right_eq box17503_13_gram687_checked box17503_13_gram696_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
