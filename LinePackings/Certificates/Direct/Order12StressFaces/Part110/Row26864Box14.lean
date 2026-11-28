module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box26864_14_start : Option (Grid 12) := box26864_14_startRows.map Grid.ofRows
private theorem box26864_14_start_eq : (some (angleStart row26864Pattern row26864Cuts (208959985835573, 209329421742506))) = box26864_14_start := by decide +kernel

private def box26864_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_start.bind (run row26864Orientation.signs 6 0x71a4a0439043804380412130))).map Grid.toRows)
private def box26864_14_gram0_run0 : Option (Grid 12) := box26864_14_gram0_run0Rows.map Grid.ofRows
private theorem box26864_14_gram0_run0_eq : (box26864_14_start.bind (run row26864Orientation.signs 6 0x71a4a0439043804380412130)) = box26864_14_gram0_run0 := by decide +kernel

private theorem box26864_14_gram0_run : box26864_14_start.bind (run row26864Orientation.signs 6 0x71a4a0439043804380412130) = box26864_14_gram0_run0 :=
  box26864_14_gram0_run0_eq

private def box26864_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram0_run0 0 0 1 7 (-48453670194587) false).map Grid.toRows)
private def box26864_14_gram0_left : Option (Grid 12) := box26864_14_gram0_leftRows.map Grid.ofRows
private theorem box26864_14_gram0_left_eq : splitChild? row26864Orientation.signs box26864_14_gram0_run0 0 0 1 7 (-48453670194587) false = box26864_14_gram0_left := by decide +kernel

private def box26864_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram0_run0 0 0 1 7 (-48453670194587) true).map Grid.toRows)
private def box26864_14_gram0_right : Option (Grid 12) := box26864_14_gram0_rightRows.map Grid.ofRows
private theorem box26864_14_gram0_right_eq : splitChild? row26864Orientation.signs box26864_14_gram0_run0 0 0 1 7 (-48453670194587) true = box26864_14_gram0_right := by decide +kernel

private def box26864_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_14_gram1_run0 : Option (Grid 12) := box26864_14_gram1_run0Rows.map Grid.ofRows
private theorem box26864_14_gram1_run0_eq : (box26864_14_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_14_gram1_run0 := by decide +kernel

private theorem box26864_14_gram1_run : box26864_14_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_14_gram1_run0 :=
  box26864_14_gram1_run0_eq

private def box26864_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram1_run0 0 0 1 10 (102578464832004) false).map Grid.toRows)
private def box26864_14_gram1_left : Option (Grid 12) := box26864_14_gram1_leftRows.map Grid.ofRows
private theorem box26864_14_gram1_left_eq : splitChild? row26864Orientation.signs box26864_14_gram1_run0 0 0 1 10 (102578464832004) false = box26864_14_gram1_left := by decide +kernel

private def box26864_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram1_run0 0 0 1 10 (102578464832004) true).map Grid.toRows)
private def box26864_14_gram1_right : Option (Grid 12) := box26864_14_gram1_rightRows.map Grid.ofRows
private theorem box26864_14_gram1_right_eq : splitChild? row26864Orientation.signs box26864_14_gram1_run0 0 0 1 10 (102578464832004) true = box26864_14_gram1_right := by decide +kernel

private theorem box26864_14_gram2_run : box26864_14_gram1_left.bind (run row26864Orientation.signs 0 0x0) = box26864_14_gram1_left :=
  run_from_zero row26864Orientation.signs 0 box26864_14_gram1_left

private def box26864_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram1_left 0 0 1 7 (-103449619337155) false).map Grid.toRows)
private def box26864_14_gram2_left : Option (Grid 12) := box26864_14_gram2_leftRows.map Grid.ofRows
private theorem box26864_14_gram2_left_eq : splitChild? row26864Orientation.signs box26864_14_gram1_left 0 0 1 7 (-103449619337155) false = box26864_14_gram2_left := by decide +kernel

private def box26864_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram1_left 0 0 1 7 (-103449619337155) true).map Grid.toRows)
private def box26864_14_gram2_right : Option (Grid 12) := box26864_14_gram2_rightRows.map Grid.ofRows
private theorem box26864_14_gram2_right_eq : splitChild? row26864Orientation.signs box26864_14_gram1_left 0 0 1 7 (-103449619337155) true = box26864_14_gram2_right := by decide +kernel

private def box26864_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram2_left.bind (run row26864Orientation.signs 19 0x74a9a974742174a9423182303210428132802180823032102180823032107180827090727081))).map Grid.toRows)
private def box26864_14_gram3_run0 : Option (Grid 12) := box26864_14_gram3_run0Rows.map Grid.ofRows
private theorem box26864_14_gram3_run0_eq : (box26864_14_gram2_left.bind (run row26864Orientation.signs 19 0x74a9a974742174a9423182303210428132802180823032102180823032107180827090727081)) = box26864_14_gram3_run0 := by decide +kernel

private theorem box26864_14_gram3_run : box26864_14_gram2_left.bind (run row26864Orientation.signs 19 0x74a9a974742174a9423182303210428132802180823032102180823032107180827090727081) = box26864_14_gram3_run0 :=
  box26864_14_gram3_run0_eq

private def box26864_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram3_run0 0 0 1 10 (65678413545357) false).map Grid.toRows)
private def box26864_14_gram3_left : Option (Grid 12) := box26864_14_gram3_leftRows.map Grid.ofRows
private theorem box26864_14_gram3_left_eq : splitChild? row26864Orientation.signs box26864_14_gram3_run0 0 0 1 10 (65678413545357) false = box26864_14_gram3_left := by decide +kernel

private def box26864_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram3_run0 0 0 1 10 (65678413545357) true).map Grid.toRows)
private def box26864_14_gram3_right : Option (Grid 12) := box26864_14_gram3_rightRows.map Grid.ofRows
private theorem box26864_14_gram3_right_eq : splitChild? row26864Orientation.signs box26864_14_gram3_run0 0 0 1 10 (65678413545357) true = box26864_14_gram3_right := by decide +kernel

private def box26864_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram3_left.bind (run row26864Orientation.signs 27 0x749292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97474a1a481a081a041))).map Grid.toRows)
private def box26864_14_gram4_run0 : Option (Grid 12) := box26864_14_gram4_run0Rows.map Grid.ofRows
private theorem box26864_14_gram4_run0_eq : (box26864_14_gram3_left.bind (run row26864Orientation.signs 27 0x749292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97474a1a481a081a041)) = box26864_14_gram4_run0 := by decide +kernel

private theorem box26864_14_gram4_run : box26864_14_gram3_left.bind (run row26864Orientation.signs 27 0x749292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97474a1a481a081a041) = box26864_14_gram4_run0 :=
  box26864_14_gram4_run0_eq

def box26864_14_gram4 : Tree 12 := .close 27 0x749292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97474a1a481a081a041
private theorem box26864_14_gram4_checked : box26864_14_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_14_gram4_run (by decide +kernel)

private def box26864_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram3_right.bind (run row26864Orientation.signs 23 0x32403210429774809280328021808240429798a490a492a37481a38187a0a480a970a340a974a481a281a081a041))).map Grid.toRows)
private def box26864_14_gram5_run0 : Option (Grid 12) := box26864_14_gram5_run0Rows.map Grid.ofRows
private theorem box26864_14_gram5_run0_eq : (box26864_14_gram3_right.bind (run row26864Orientation.signs 23 0x32403210429774809280328021808240429798a490a492a37481a38187a0a480a970a340a974a481a281a081a041)) = box26864_14_gram5_run0 := by decide +kernel

private theorem box26864_14_gram5_run : box26864_14_gram3_right.bind (run row26864Orientation.signs 23 0x32403210429774809280328021808240429798a490a492a37481a38187a0a480a970a340a974a481a281a081a041) = box26864_14_gram5_run0 :=
  box26864_14_gram5_run0_eq

def box26864_14_gram5 : Tree 12 := .close 23 0x32403210429774809280328021808240429798a490a492a37481a38187a0a480a970a340a974a481a281a081a041
private theorem box26864_14_gram5_checked : box26864_14_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram5_run (by decide +kernel)

def box26864_14_gram3 : Tree 12 := .split 19 0x74a9a974742174a9423182303210428132802180823032102180823032107180827090727081 1 10 (65678413545357) box26864_14_gram4 box26864_14_gram5
private theorem box26864_14_gram3_checked : box26864_14_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram3_run box26864_14_gram3_left_eq box26864_14_gram3_right_eq box26864_14_gram4_checked box26864_14_gram5_checked

private def box26864_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram2_right.bind (run row26864Orientation.signs 1 0x8230))).map Grid.toRows)
private def box26864_14_gram6_run0 : Option (Grid 12) := box26864_14_gram6_run0Rows.map Grid.ofRows
private theorem box26864_14_gram6_run0_eq : (box26864_14_gram2_right.bind (run row26864Orientation.signs 1 0x8230)) = box26864_14_gram6_run0 := by decide +kernel

private theorem box26864_14_gram6_run : box26864_14_gram2_right.bind (run row26864Orientation.signs 1 0x8230) = box26864_14_gram6_run0 :=
  box26864_14_gram6_run0_eq

private def box26864_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram6_run0 0 0 1 10 (65678413545357) false).map Grid.toRows)
private def box26864_14_gram6_left : Option (Grid 12) := box26864_14_gram6_leftRows.map Grid.ofRows
private theorem box26864_14_gram6_left_eq : splitChild? row26864Orientation.signs box26864_14_gram6_run0 0 0 1 10 (65678413545357) false = box26864_14_gram6_left := by decide +kernel

private def box26864_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram6_run0 0 0 1 10 (65678413545357) true).map Grid.toRows)
private def box26864_14_gram6_right : Option (Grid 12) := box26864_14_gram6_rightRows.map Grid.ofRows
private theorem box26864_14_gram6_right_eq : splitChild? row26864Orientation.signs box26864_14_gram6_run0 0 0 1 10 (65678413545357) true = box26864_14_gram6_right := by decide +kernel

private def box26864_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram6_left.bind (run row26864Orientation.signs 13 0x8230321074a99084a974a480748074a987a170a1a081a971a041))).map Grid.toRows)
private def box26864_14_gram7_run0 : Option (Grid 12) := box26864_14_gram7_run0Rows.map Grid.ofRows
private theorem box26864_14_gram7_run0_eq : (box26864_14_gram6_left.bind (run row26864Orientation.signs 13 0x8230321074a99084a974a480748074a987a170a1a081a971a041)) = box26864_14_gram7_run0 := by decide +kernel

private theorem box26864_14_gram7_run : box26864_14_gram6_left.bind (run row26864Orientation.signs 13 0x8230321074a99084a974a480748074a987a170a1a081a971a041) = box26864_14_gram7_run0 :=
  box26864_14_gram7_run0_eq

private def box26864_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram7_run0 0 0 1 7 (-75951644765871) false).map Grid.toRows)
private def box26864_14_gram7_left : Option (Grid 12) := box26864_14_gram7_leftRows.map Grid.ofRows
private theorem box26864_14_gram7_left_eq : splitChild? row26864Orientation.signs box26864_14_gram7_run0 0 0 1 7 (-75951644765871) false = box26864_14_gram7_left := by decide +kernel

private def box26864_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram7_run0 0 0 1 7 (-75951644765871) true).map Grid.toRows)
private def box26864_14_gram7_right : Option (Grid 12) := box26864_14_gram7_rightRows.map Grid.ofRows
private theorem box26864_14_gram7_right_eq : splitChild? row26864Orientation.signs box26864_14_gram7_run0 0 0 1 7 (-75951644765871) true = box26864_14_gram7_right := by decide +kernel

private def box26864_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram7_left.bind (run row26864Orientation.signs 15 0x9084907292a17081a97121809870a270827090a4a974917487a174817081))).map Grid.toRows)
private def box26864_14_gram8_run0 : Option (Grid 12) := box26864_14_gram8_run0Rows.map Grid.ofRows
private theorem box26864_14_gram8_run0_eq : (box26864_14_gram7_left.bind (run row26864Orientation.signs 15 0x9084907292a17081a97121809870a270827090a4a974917487a174817081)) = box26864_14_gram8_run0 := by decide +kernel

private theorem box26864_14_gram8_run : box26864_14_gram7_left.bind (run row26864Orientation.signs 15 0x9084907292a17081a97121809870a270827090a4a974917487a174817081) = box26864_14_gram8_run0 :=
  box26864_14_gram8_run0_eq

def box26864_14_gram8 : Tree 12 := .close 15 0x9084907292a17081a97121809870a270827090a4a974917487a174817081
private theorem box26864_14_gram8_checked : box26864_14_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box26864_14_gram8_run (by decide +kernel)

private def box26864_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram7_right.bind (run row26864Orientation.signs 12 0x9084907298719231328021808270917487a1748170818271))).map Grid.toRows)
private def box26864_14_gram9_run0 : Option (Grid 12) := box26864_14_gram9_run0Rows.map Grid.ofRows
private theorem box26864_14_gram9_run0_eq : (box26864_14_gram7_right.bind (run row26864Orientation.signs 12 0x9084907298719231328021808270917487a1748170818271)) = box26864_14_gram9_run0 := by decide +kernel

private theorem box26864_14_gram9_run : box26864_14_gram7_right.bind (run row26864Orientation.signs 12 0x9084907298719231328021808270917487a1748170818271) = box26864_14_gram9_run0 :=
  box26864_14_gram9_run0_eq

def box26864_14_gram9 : Tree 12 := .close 12 0x9084907298719231328021808270917487a1748170818271
private theorem box26864_14_gram9_checked : box26864_14_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram9_run (by decide +kernel)

def box26864_14_gram7 : Tree 12 := .split 13 0x8230321074a99084a974a480748074a987a170a1a081a971a041 1 7 (-75951644765871) box26864_14_gram8 box26864_14_gram9
private theorem box26864_14_gram7_checked : box26864_14_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram7_run box26864_14_gram7_left_eq box26864_14_gram7_right_eq box26864_14_gram8_checked box26864_14_gram9_checked

private def box26864_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram6_right.bind (run row26864Orientation.signs 19 0x218082303210a28021808230321098a491a487a1a38187a082a0a4802180a34082a1a081a041))).map Grid.toRows)
private def box26864_14_gram10_run0 : Option (Grid 12) := box26864_14_gram10_run0Rows.map Grid.ofRows
private theorem box26864_14_gram10_run0_eq : (box26864_14_gram6_right.bind (run row26864Orientation.signs 19 0x218082303210a28021808230321098a491a487a1a38187a082a0a4802180a34082a1a081a041)) = box26864_14_gram10_run0 := by decide +kernel

private theorem box26864_14_gram10_run : box26864_14_gram6_right.bind (run row26864Orientation.signs 19 0x218082303210a28021808230321098a491a487a1a38187a082a0a4802180a34082a1a081a041) = box26864_14_gram10_run0 :=
  box26864_14_gram10_run0_eq

private def box26864_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram10_run0 0 0 1 7 (-75951644765871) false).map Grid.toRows)
private def box26864_14_gram10_left : Option (Grid 12) := box26864_14_gram10_leftRows.map Grid.ofRows
private theorem box26864_14_gram10_left_eq : splitChild? row26864Orientation.signs box26864_14_gram10_run0 0 0 1 7 (-75951644765871) false = box26864_14_gram10_left := by decide +kernel

private def box26864_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram10_run0 0 0 1 7 (-75951644765871) true).map Grid.toRows)
private def box26864_14_gram10_right : Option (Grid 12) := box26864_14_gram10_rightRows.map Grid.ofRows
private theorem box26864_14_gram10_right_eq : splitChild? row26864Orientation.signs box26864_14_gram10_run0 0 0 1 7 (-75951644765871) true = box26864_14_gram10_right := by decide +kernel

private def box26864_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram10_left.bind (run row26864Orientation.signs 18 0xa497a940907292819840907292819840907292a3a97191747481708174a987a1a971a271))).map Grid.toRows)
private def box26864_14_gram11_run0 : Option (Grid 12) := box26864_14_gram11_run0Rows.map Grid.ofRows
private theorem box26864_14_gram11_run0_eq : (box26864_14_gram10_left.bind (run row26864Orientation.signs 18 0xa497a940907292819840907292819840907292a3a97191747481708174a987a1a971a271)) = box26864_14_gram11_run0 := by decide +kernel

private theorem box26864_14_gram11_run : box26864_14_gram10_left.bind (run row26864Orientation.signs 18 0xa497a940907292819840907292819840907292a3a97191747481708174a987a1a971a271) = box26864_14_gram11_run0 :=
  box26864_14_gram11_run0_eq

def box26864_14_gram11 : Tree 12 := .close 18 0xa497a940907292819840907292819840907292a3a97191747481708174a987a1a971a271
private theorem box26864_14_gram11_checked : box26864_14_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box26864_14_gram11_run (by decide +kernel)

private def box26864_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram10_right.bind (run row26864Orientation.signs 18 0xa49774a1a497a9809840907292819041918098409072748192817081917487a174a17481))).map Grid.toRows)
private def box26864_14_gram12_run0 : Option (Grid 12) := box26864_14_gram12_run0Rows.map Grid.ofRows
private theorem box26864_14_gram12_run0_eq : (box26864_14_gram10_right.bind (run row26864Orientation.signs 18 0xa49774a1a497a9809840907292819041918098409072748192817081917487a174a17481)) = box26864_14_gram12_run0 := by decide +kernel

private theorem box26864_14_gram12_run : box26864_14_gram10_right.bind (run row26864Orientation.signs 18 0xa49774a1a497a9809840907292819041918098409072748192817081917487a174a17481) = box26864_14_gram12_run0 :=
  box26864_14_gram12_run0_eq

def box26864_14_gram12 : Tree 12 := .close 18 0xa49774a1a497a9809840907292819041918098409072748192817081917487a174a17481
private theorem box26864_14_gram12_checked : box26864_14_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram12_run (by decide +kernel)

def box26864_14_gram10 : Tree 12 := .split 19 0x218082303210a28021808230321098a491a487a1a38187a082a0a4802180a34082a1a081a041 1 7 (-75951644765871) box26864_14_gram11 box26864_14_gram12
private theorem box26864_14_gram10_checked : box26864_14_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_14_gram10_run box26864_14_gram10_left_eq box26864_14_gram10_right_eq box26864_14_gram11_checked box26864_14_gram12_checked

def box26864_14_gram6 : Tree 12 := .split 1 0x8230 1 10 (65678413545357) box26864_14_gram7 box26864_14_gram10
private theorem box26864_14_gram6_checked : box26864_14_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_14_gram6_run box26864_14_gram6_left_eq box26864_14_gram6_right_eq box26864_14_gram7_checked box26864_14_gram10_checked

def box26864_14_gram2 : Tree 12 := .split 0 0x0 1 7 (-103449619337155) box26864_14_gram3 box26864_14_gram6
private theorem box26864_14_gram2_checked : box26864_14_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram2_run box26864_14_gram2_left_eq box26864_14_gram2_right_eq box26864_14_gram3_checked box26864_14_gram6_checked

private def box26864_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram1_right.bind (run row26864Orientation.signs 9 0xa05454a354a1a381a051a341a184a451a041))).map Grid.toRows)
private def box26864_14_gram13_run0 : Option (Grid 12) := box26864_14_gram13_run0Rows.map Grid.ofRows
private theorem box26864_14_gram13_run0_eq : (box26864_14_gram1_right.bind (run row26864Orientation.signs 9 0xa05454a354a1a381a051a341a184a451a041)) = box26864_14_gram13_run0 := by decide +kernel

private theorem box26864_14_gram13_run : box26864_14_gram1_right.bind (run row26864Orientation.signs 9 0xa05454a354a1a381a051a341a184a451a041) = box26864_14_gram13_run0 :=
  box26864_14_gram13_run0_eq

def box26864_14_gram13 : Tree 12 := .close 9 0xa05454a354a1a381a051a341a184a451a041
private theorem box26864_14_gram13_checked : box26864_14_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram13_run (by decide +kernel)

def box26864_14_gram1 : Tree 12 := .split 2 0x87407081 1 10 (102578464832004) box26864_14_gram2 box26864_14_gram13
private theorem box26864_14_gram1_checked : box26864_14_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram1_run box26864_14_gram1_left_eq box26864_14_gram1_right_eq box26864_14_gram2_checked box26864_14_gram13_checked

private def box26864_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram0_right.bind (run row26864Orientation.signs 3 0xa07270818740))).map Grid.toRows)
private def box26864_14_gram14_run0 : Option (Grid 12) := box26864_14_gram14_run0Rows.map Grid.ofRows
private theorem box26864_14_gram14_run0_eq : (box26864_14_gram0_right.bind (run row26864Orientation.signs 3 0xa07270818740)) = box26864_14_gram14_run0 := by decide +kernel

private theorem box26864_14_gram14_run : box26864_14_gram0_right.bind (run row26864Orientation.signs 3 0xa07270818740) = box26864_14_gram14_run0 :=
  box26864_14_gram14_run0_eq

private def box26864_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram14_run0 0 0 1 10 (88648033382556) false).map Grid.toRows)
private def box26864_14_gram14_left : Option (Grid 12) := box26864_14_gram14_leftRows.map Grid.ofRows
private theorem box26864_14_gram14_left_eq : splitChild? row26864Orientation.signs box26864_14_gram14_run0 0 0 1 10 (88648033382556) false = box26864_14_gram14_left := by decide +kernel

private def box26864_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram14_run0 0 0 1 10 (88648033382556) true).map Grid.toRows)
private def box26864_14_gram14_right : Option (Grid 12) := box26864_14_gram14_rightRows.map Grid.ofRows
private theorem box26864_14_gram14_right_eq : splitChild? row26864Orientation.signs box26864_14_gram14_run0 0 0 1 10 (88648033382556) true = box26864_14_gram14_right := by decide +kernel

private def box26864_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram14_left.bind (run row26864Orientation.signs 8 0xa28782303210218082a082303210a081))).map Grid.toRows)
private def box26864_14_gram15_run0 : Option (Grid 12) := box26864_14_gram15_run0Rows.map Grid.ofRows
private theorem box26864_14_gram15_run0_eq : (box26864_14_gram14_left.bind (run row26864Orientation.signs 8 0xa28782303210218082a082303210a081)) = box26864_14_gram15_run0 := by decide +kernel

private theorem box26864_14_gram15_run : box26864_14_gram14_left.bind (run row26864Orientation.signs 8 0xa28782303210218082a082303210a081) = box26864_14_gram15_run0 :=
  box26864_14_gram15_run0_eq

private def box26864_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram15_run0 0 0 1 7 (5878894904173) false).map Grid.toRows)
private def box26864_14_gram15_left : Option (Grid 12) := box26864_14_gram15_leftRows.map Grid.ofRows
private theorem box26864_14_gram15_left_eq : splitChild? row26864Orientation.signs box26864_14_gram15_run0 0 0 1 7 (5878894904173) false = box26864_14_gram15_left := by decide +kernel

private def box26864_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram15_run0 0 0 1 7 (5878894904173) true).map Grid.toRows)
private def box26864_14_gram15_right : Option (Grid 12) := box26864_14_gram15_rightRows.map Grid.ofRows
private theorem box26864_14_gram15_right_eq : splitChild? row26864Orientation.signs box26864_14_gram15_run0 0 0 1 7 (5878894904173) true = box26864_14_gram15_right := by decide +kernel

private def box26864_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram15_left.bind (run row26864Orientation.signs 5 0x7081a974917487a17481))).map Grid.toRows)
private def box26864_14_gram16_run0 : Option (Grid 12) := box26864_14_gram16_run0Rows.map Grid.ofRows
private theorem box26864_14_gram16_run0_eq : (box26864_14_gram15_left.bind (run row26864Orientation.signs 5 0x7081a974917487a17481)) = box26864_14_gram16_run0 := by decide +kernel

private theorem box26864_14_gram16_run : box26864_14_gram15_left.bind (run row26864Orientation.signs 5 0x7081a974917487a17481) = box26864_14_gram16_run0 :=
  box26864_14_gram16_run0_eq

private def box26864_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram16_run0 0 0 1 10 (58713197820633) false).map Grid.toRows)
private def box26864_14_gram16_left : Option (Grid 12) := box26864_14_gram16_leftRows.map Grid.ofRows
private theorem box26864_14_gram16_left_eq : splitChild? row26864Orientation.signs box26864_14_gram16_run0 0 0 1 10 (58713197820633) false = box26864_14_gram16_left := by decide +kernel

private def box26864_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram16_run0 0 0 1 10 (58713197820633) true).map Grid.toRows)
private def box26864_14_gram16_right : Option (Grid 12) := box26864_14_gram16_rightRows.map Grid.ofRows
private theorem box26864_14_gram16_right_eq : splitChild? row26864Orientation.signs box26864_14_gram16_run0 0 0 1 10 (58713197820633) true = box26864_14_gram16_right := by decide +kernel

private def box26864_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram16_left.bind (run row26864Orientation.signs 32 0x9072904192a0a98091849072904192a0984091849072908192a0984091849072908192a0984091729072a27192a098a4a9749174907292a17481708121a0a48087a1a081a2712180))).map Grid.toRows)
private def box26864_14_gram17_run0 : Option (Grid 12) := box26864_14_gram17_run0Rows.map Grid.ofRows
private theorem box26864_14_gram17_run0_eq : (box26864_14_gram16_left.bind (run row26864Orientation.signs 32 0x9072904192a0a98091849072904192a0984091849072908192a0984091849072908192a0984091729072a27192a098a4a9749174907292a17481708121a0a48087a1a081a2712180)) = box26864_14_gram17_run0 := by decide +kernel

private def box26864_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram17_run0.bind (run row26864Orientation.signs 4 0x9072904192a0a980))).map Grid.toRows)
private def box26864_14_gram17_run32 : Option (Grid 12) := box26864_14_gram17_run32Rows.map Grid.ofRows
private theorem box26864_14_gram17_run32_eq : (box26864_14_gram17_run0.bind (run row26864Orientation.signs 4 0x9072904192a0a980)) = box26864_14_gram17_run32 := by decide +kernel

private theorem box26864_14_gram17_run : box26864_14_gram16_left.bind (run row26864Orientation.signs 36 0x9072904192a0a98091849072904192a0984091849072908192a0984091849072908192a0984091729072a27192a098a4a9749174907292a17481708121a0a48087a1a081a2712180) = box26864_14_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 4 0x9072904192a0a98091849072904192a0984091849072908192a0984091849072908192a0984091729072a27192a098a4a9749174907292a17481708121a0a48087a1a081a2712180 box26864_14_gram17_run0_eq (box26864_14_gram17_run32_eq)

private def box26864_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram17_run32 0 0 1 7 (-21287387645207) false).map Grid.toRows)
private def box26864_14_gram17_left : Option (Grid 12) := box26864_14_gram17_leftRows.map Grid.ofRows
private theorem box26864_14_gram17_left_eq : splitChild? row26864Orientation.signs box26864_14_gram17_run32 0 0 1 7 (-21287387645207) false = box26864_14_gram17_left := by decide +kernel

private def box26864_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_14_gram17_run32 0 0 1 7 (-21287387645207) true).map Grid.toRows)
private def box26864_14_gram17_right : Option (Grid 12) := box26864_14_gram17_rightRows.map Grid.ofRows
private theorem box26864_14_gram17_right_eq : splitChild? row26864Orientation.signs box26864_14_gram17_run32 0 0 1 7 (-21287387645207) true = box26864_14_gram17_right := by decide +kernel

private def box26864_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram17_left.bind (run row26864Orientation.signs 7 0x81977194917487a1748198409140))).map Grid.toRows)
private def box26864_14_gram18_run0 : Option (Grid 12) := box26864_14_gram18_run0Rows.map Grid.ofRows
private theorem box26864_14_gram18_run0_eq : (box26864_14_gram17_left.bind (run row26864Orientation.signs 7 0x81977194917487a1748198409140)) = box26864_14_gram18_run0 := by decide +kernel

private theorem box26864_14_gram18_run : box26864_14_gram17_left.bind (run row26864Orientation.signs 7 0x81977194917487a1748198409140) = box26864_14_gram18_run0 :=
  box26864_14_gram18_run0_eq

def box26864_14_gram18 : Tree 12 := .close 7 0x81977194917487a1748198409140
private theorem box26864_14_gram18_checked : box26864_14_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box26864_14_gram18_run (by decide +kernel)

private def box26864_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram17_right.bind (run row26864Orientation.signs 9 0xa072a0427081a27121a0a2404297748142a0))).map Grid.toRows)
private def box26864_14_gram19_run0 : Option (Grid 12) := box26864_14_gram19_run0Rows.map Grid.ofRows
private theorem box26864_14_gram19_run0_eq : (box26864_14_gram17_right.bind (run row26864Orientation.signs 9 0xa072a0427081a27121a0a2404297748142a0)) = box26864_14_gram19_run0 := by decide +kernel

private theorem box26864_14_gram19_run : box26864_14_gram17_right.bind (run row26864Orientation.signs 9 0xa072a0427081a27121a0a2404297748142a0) = box26864_14_gram19_run0 :=
  box26864_14_gram19_run0_eq

def box26864_14_gram19 : Tree 12 := .close 9 0xa072a0427081a27121a0a2404297748142a0
private theorem box26864_14_gram19_checked : box26864_14_gram19.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram19_run (by decide +kernel)

def box26864_14_gram17 : Tree 12 := .split 36 0x9072904192a0a98091849072904192a0984091849072908192a0984091849072908192a0984091729072a27192a098a4a9749174907292a17481708121a0a48087a1a081a2712180 1 7 (-21287387645207) box26864_14_gram18 box26864_14_gram19
private theorem box26864_14_gram17_checked : box26864_14_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram17_run box26864_14_gram17_left_eq box26864_14_gram17_right_eq box26864_14_gram18_checked box26864_14_gram19_checked

private def box26864_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram16_right.bind (run row26864Orientation.signs 32 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0a98021809840914070a290729281a271904182a091802180984070a2907292a1a27182a0a4802180b1a591a4a974917470a274a182a1ba81a481a081a2712180))).map Grid.toRows)
private def box26864_14_gram20_run0 : Option (Grid 12) := box26864_14_gram20_run0Rows.map Grid.ofRows
private theorem box26864_14_gram20_run0_eq : (box26864_14_gram16_right.bind (run row26864Orientation.signs 32 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0a98021809840914070a290729281a271904182a091802180984070a2907292a1a27182a0a4802180b1a591a4a974917470a274a182a1ba81a481a081a2712180)) = box26864_14_gram20_run0 := by decide +kernel

private def box26864_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram20_run0.bind (run row26864Orientation.signs 32 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0))).map Grid.toRows)
private def box26864_14_gram20_run32 : Option (Grid 12) := box26864_14_gram20_run32Rows.map Grid.ofRows
private theorem box26864_14_gram20_run32_eq : (box26864_14_gram20_run0.bind (run row26864Orientation.signs 32 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0)) = box26864_14_gram20_run32 := by decide +kernel

private def box26864_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram20_run32.bind (run row26864Orientation.signs 14 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281))).map Grid.toRows)
private def box26864_14_gram20_run64 : Option (Grid 12) := box26864_14_gram20_run64Rows.map Grid.ofRows
private theorem box26864_14_gram20_run64_eq : (box26864_14_gram20_run32.bind (run row26864Orientation.signs 14 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281)) = box26864_14_gram20_run64 := by decide +kernel

private theorem box26864_14_gram20_run : box26864_14_gram16_right.bind (run row26864Orientation.signs 78 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0a98021809840914070a290729281a271904182a091802180984070a2907292a1a27182a0a4802180b1a591a4a974917470a274a182a1ba81a481a081a2712180) = box26864_14_gram20_run64 :=
  run_from_eq row26864Orientation.signs 32 46 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0a98021809840914070a290729281a271904182a091802180984070a2907292a1a27182a0a4802180b1a591a4a974917470a274a182a1ba81a481a081a2712180 box26864_14_gram20_run0_eq (run_from_eq row26864Orientation.signs 32 14 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0 box26864_14_gram20_run32_eq (box26864_14_gram20_run64_eq))

def box26864_14_gram20 : Tree 12 := .close 78 0xb1a5ba82b182a18282b1ba81b28182a021b8a297b296b1a5b182b281ba2192a082a0a9802180984092a7a297b296b1a5a9749072b962b2a19041ba2192a082a07490a980218098409140a297b296a9749072b2a1b9819281904182a0a98021809840914070a290729281a271904182a091802180984070a2907292a1a27182a0a4802180b1a591a4a974917470a274a182a1ba81a481a081a2712180
private theorem box26864_14_gram20_checked : box26864_14_gram20.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram20_run (by decide +kernel)

def box26864_14_gram16 : Tree 12 := .split 5 0x7081a974917487a17481 1 10 (58713197820633) box26864_14_gram17 box26864_14_gram20
private theorem box26864_14_gram16_checked : box26864_14_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram16_run box26864_14_gram16_left_eq box26864_14_gram16_right_eq box26864_14_gram17_checked box26864_14_gram20_checked

private def box26864_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram15_right.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0a1809180218098408740714070a2a072907292a1748190817081a971a2718271a180718021808740a34082a7a974917470a2a07287a174a17081a27182718741))).map Grid.toRows)
private def box26864_14_gram21_run0 : Option (Grid 12) := box26864_14_gram21_run0Rows.map Grid.ofRows
private theorem box26864_14_gram21_run0_eq : (box26864_14_gram15_right.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0a1809180218098408740714070a2a072907292a1748190817081a971a2718271a180718021808740a34082a7a974917470a2a07287a174a17081a27182718741)) = box26864_14_gram21_run0 := by decide +kernel

private def box26864_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram21_run0.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0))).map Grid.toRows)
private def box26864_14_gram21_run32 : Option (Grid 12) := box26864_14_gram21_run32Rows.map Grid.ofRows
private theorem box26864_14_gram21_run32_eq : (box26864_14_gram21_run0.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0)) = box26864_14_gram21_run32 := by decide +kernel

private def box26864_14_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram21_run32.bind (run row26864Orientation.signs 7 0x20a8a29782b6b296b986a974b293))).map Grid.toRows)
private def box26864_14_gram21_run64 : Option (Grid 12) := box26864_14_gram21_run64Rows.map Grid.ofRows
private theorem box26864_14_gram21_run64_eq : (box26864_14_gram21_run32.bind (run row26864Orientation.signs 7 0x20a8a29782b6b296b986a974b293)) = box26864_14_gram21_run64 := by decide +kernel

private theorem box26864_14_gram21_run : box26864_14_gram15_right.bind (run row26864Orientation.signs 71 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0a1809180218098408740714070a2a072907292a1748190817081a971a2718271a180718021808740a34082a7a974917470a2a07287a174a17081a27182718741) = box26864_14_gram21_run64 :=
  run_from_eq row26864Orientation.signs 32 39 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0a1809180218098408740714070a2a072907292a1748190817081a971a2718271a180718021808740a34082a7a974917470a2a07287a174a17081a27182718741 box26864_14_gram21_run0_eq (run_from_eq row26864Orientation.signs 32 7 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0 box26864_14_gram21_run32_eq (box26864_14_gram21_run64_eq))

def box26864_14_gram21 : Tree 12 := .close 71 0x20a8a29782b6b296b986a974b293a072b9627081934192a082a08690a980a480b28032809840874091407140b3a8b0a8b296a9749174ba5370a2a07290726072a381928190817081a271984182a0a1809180218098408740714070a2a072907292a1748190817081a971a2718271a180718021808740a34082a7a974917470a2a07287a174a17081a27182718741
private theorem box26864_14_gram21_checked : box26864_14_gram21.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram21_run (by decide +kernel)

def box26864_14_gram15 : Tree 12 := .split 8 0xa28782303210218082a082303210a081 1 7 (5878894904173) box26864_14_gram16 box26864_14_gram21
private theorem box26864_14_gram15_checked : box26864_14_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box26864_14_gram15_run box26864_14_gram15_left_eq box26864_14_gram15_right_eq box26864_14_gram16_checked box26864_14_gram21_checked

private def box26864_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram14_right.bind (run row26864Orientation.signs 32 0xb296b962b981928182a09180218098408230b2103210b0849174907274a1b4819281b08170818271a05198418741b43182a0218082303210b1a591a471a49874a1749174504370a287a174a154a182a1ba81a451a041a180))).map Grid.toRows)
private def box26864_14_gram22_run0 : Option (Grid 12) := box26864_14_gram22_run0Rows.map Grid.ofRows
private theorem box26864_14_gram22_run0_eq : (box26864_14_gram14_right.bind (run row26864Orientation.signs 32 0xb296b962b981928182a09180218098408230b2103210b0849174907274a1b4819281b08170818271a05198418741b43182a0218082303210b1a591a471a49874a1749174504370a287a174a154a182a1ba81a451a041a180)) = box26864_14_gram22_run0 := by decide +kernel

private def box26864_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_14_gram22_run0.bind (run row26864Orientation.signs 12 0xb296b962b981928182a09180218098408230b2103210b084))).map Grid.toRows)
private def box26864_14_gram22_run32 : Option (Grid 12) := box26864_14_gram22_run32Rows.map Grid.ofRows
private theorem box26864_14_gram22_run32_eq : (box26864_14_gram22_run0.bind (run row26864Orientation.signs 12 0xb296b962b981928182a09180218098408230b2103210b084)) = box26864_14_gram22_run32 := by decide +kernel

private theorem box26864_14_gram22_run : box26864_14_gram14_right.bind (run row26864Orientation.signs 44 0xb296b962b981928182a09180218098408230b2103210b0849174907274a1b4819281b08170818271a05198418741b43182a0218082303210b1a591a471a49874a1749174504370a287a174a154a182a1ba81a451a041a180) = box26864_14_gram22_run32 :=
  run_from_eq row26864Orientation.signs 32 12 0xb296b962b981928182a09180218098408230b2103210b0849174907274a1b4819281b08170818271a05198418741b43182a0218082303210b1a591a471a49874a1749174504370a287a174a154a182a1ba81a451a041a180 box26864_14_gram22_run0_eq (box26864_14_gram22_run32_eq)

def box26864_14_gram22 : Tree 12 := .close 44 0xb296b962b981928182a09180218098408230b2103210b0849174907274a1b4819281b08170818271a05198418741b43182a0218082303210b1a591a471a49874a1749174504370a287a174a154a182a1ba81a451a041a180
private theorem box26864_14_gram22_checked : box26864_14_gram22.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_14_gram22_run (by decide +kernel)

def box26864_14_gram14 : Tree 12 := .split 3 0xa07270818740 1 10 (88648033382556) box26864_14_gram15 box26864_14_gram22
private theorem box26864_14_gram14_checked : box26864_14_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_14_gram14_run box26864_14_gram14_left_eq box26864_14_gram14_right_eq box26864_14_gram15_checked box26864_14_gram22_checked

def box26864_14_gram0 : Tree 12 := .split 6 0x71a4a0439043804380412130 1 7 (-48453670194587) box26864_14_gram1 box26864_14_gram14
private theorem box26864_14_gram0_checked : box26864_14_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_14_start = true :=
  Tree.checkToFrom_split_eq box26864_14_gram0_run box26864_14_gram0_left_eq box26864_14_gram0_right_eq box26864_14_gram1_checked box26864_14_gram14_checked

def box26864_14 : CoherenceTree 12 := .box box26864_14_gram0

theorem box26864_14_checked : box26864_14.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box26864_14_gram0)
    box26864_14_start_eq box26864_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
