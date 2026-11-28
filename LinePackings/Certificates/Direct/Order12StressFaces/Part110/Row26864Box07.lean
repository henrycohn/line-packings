module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26864_7_start : Option (Grid 12) := box26864_7_startRows.map Grid.ofRows
private theorem box26864_7_start_eq : (some (angleStart row26864Pattern row26864Cuts (206373934487043, 206743370393976))) = box26864_7_start := by decide +kernel

private def box26864_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_start.bind (run row26864Orientation.signs 10 0x21303210a0812130321074a99043804380412130))).map Grid.toRows)
private def box26864_7_gram0_run0 : Option (Grid 12) := box26864_7_gram0_run0Rows.map Grid.ofRows
private theorem box26864_7_gram0_run0_eq : (box26864_7_start.bind (run row26864Orientation.signs 10 0x21303210a0812130321074a99043804380412130)) = box26864_7_gram0_run0 := by decide +kernel

private theorem box26864_7_gram0_run : box26864_7_start.bind (run row26864Orientation.signs 10 0x21303210a0812130321074a99043804380412130) = box26864_7_gram0_run0 :=
  box26864_7_gram0_run0_eq

private def box26864_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram0_run0 0 0 1 7 (-40797606467230) false).map Grid.toRows)
private def box26864_7_gram0_left : Option (Grid 12) := box26864_7_gram0_leftRows.map Grid.ofRows
private theorem box26864_7_gram0_left_eq : splitChild? row26864Orientation.signs box26864_7_gram0_run0 0 0 1 7 (-40797606467230) false = box26864_7_gram0_left := by decide +kernel

private def box26864_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram0_run0 0 0 1 7 (-40797606467230) true).map Grid.toRows)
private def box26864_7_gram0_right : Option (Grid 12) := box26864_7_gram0_rightRows.map Grid.ofRows
private theorem box26864_7_gram0_right_eq : splitChild? row26864Orientation.signs box26864_7_gram0_run0 0 0 1 7 (-40797606467230) true = box26864_7_gram0_right := by decide +kernel

private def box26864_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_7_gram1_run0 : Option (Grid 12) := box26864_7_gram1_run0Rows.map Grid.ofRows
private theorem box26864_7_gram1_run0_eq : (box26864_7_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_7_gram1_run0 := by decide +kernel

private theorem box26864_7_gram1_run : box26864_7_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_7_gram1_run0 :=
  box26864_7_gram1_run0_eq

private def box26864_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram1_run0 0 0 1 10 (103916447472961) false).map Grid.toRows)
private def box26864_7_gram1_left : Option (Grid 12) := box26864_7_gram1_leftRows.map Grid.ofRows
private theorem box26864_7_gram1_left_eq : splitChild? row26864Orientation.signs box26864_7_gram1_run0 0 0 1 10 (103916447472961) false = box26864_7_gram1_left := by decide +kernel

private def box26864_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram1_run0 0 0 1 10 (103916447472961) true).map Grid.toRows)
private def box26864_7_gram1_right : Option (Grid 12) := box26864_7_gram1_rightRows.map Grid.ofRows
private theorem box26864_7_gram1_right_eq : splitChild? row26864Orientation.signs box26864_7_gram1_run0 0 0 1 10 (103916447472961) true = box26864_7_gram1_right := by decide +kernel

private def box26864_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_7_gram2_run0 : Option (Grid 12) := box26864_7_gram2_run0Rows.map Grid.ofRows
private theorem box26864_7_gram2_run0_eq : (box26864_7_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_7_gram2_run0 := by decide +kernel

private theorem box26864_7_gram2_run : box26864_7_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_7_gram2_run0 :=
  box26864_7_gram2_run0_eq

private def box26864_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram2_run0 0 0 1 7 (-104868952184987) false).map Grid.toRows)
private def box26864_7_gram2_left : Option (Grid 12) := box26864_7_gram2_leftRows.map Grid.ofRows
private theorem box26864_7_gram2_left_eq : splitChild? row26864Orientation.signs box26864_7_gram2_run0 0 0 1 7 (-104868952184987) false = box26864_7_gram2_left := by decide +kernel

private def box26864_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram2_run0 0 0 1 7 (-104868952184987) true).map Grid.toRows)
private def box26864_7_gram2_right : Option (Grid 12) := box26864_7_gram2_rightRows.map Grid.ofRows
private theorem box26864_7_gram2_right_eq : splitChild? row26864Orientation.signs box26864_7_gram2_run0 0 0 1 7 (-104868952184987) true = box26864_7_gram2_right := by decide +kernel

private def box26864_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram2_left.bind (run row26864Orientation.signs 8 0x82304210321071802180827082307081))).map Grid.toRows)
private def box26864_7_gram3_run0 : Option (Grid 12) := box26864_7_gram3_run0Rows.map Grid.ofRows
private theorem box26864_7_gram3_run0_eq : (box26864_7_gram2_left.bind (run row26864Orientation.signs 8 0x82304210321071802180827082307081)) = box26864_7_gram3_run0 := by decide +kernel

private theorem box26864_7_gram3_run : box26864_7_gram2_left.bind (run row26864Orientation.signs 8 0x82304210321071802180827082307081) = box26864_7_gram3_run0 :=
  box26864_7_gram3_run0_eq

private def box26864_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram3_run0 0 0 1 10 (62531524472870) false).map Grid.toRows)
private def box26864_7_gram3_left : Option (Grid 12) := box26864_7_gram3_leftRows.map Grid.ofRows
private theorem box26864_7_gram3_left_eq : splitChild? row26864Orientation.signs box26864_7_gram3_run0 0 0 1 10 (62531524472870) false = box26864_7_gram3_left := by decide +kernel

private def box26864_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram3_run0 0 0 1 10 (62531524472870) true).map Grid.toRows)
private def box26864_7_gram3_right : Option (Grid 12) := box26864_7_gram3_rightRows.map Grid.ofRows
private theorem box26864_7_gram3_right_eq : splitChild? row26864Orientation.signs box26864_7_gram3_run0 0 0 1 10 (62531524472870) true = box26864_7_gram3_right := by decide +kernel

private def box26864_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram3_left.bind (run row26864Orientation.signs 6 0x908787a0984090a7a081a041))).map Grid.toRows)
private def box26864_7_gram4_run0 : Option (Grid 12) := box26864_7_gram4_run0Rows.map Grid.ofRows
private theorem box26864_7_gram4_run0_eq : (box26864_7_gram3_left.bind (run row26864Orientation.signs 6 0x908787a0984090a7a081a041)) = box26864_7_gram4_run0 := by decide +kernel

private theorem box26864_7_gram4_run : box26864_7_gram3_left.bind (run row26864Orientation.signs 6 0x908787a0984090a7a081a041) = box26864_7_gram4_run0 :=
  box26864_7_gram4_run0_eq

def box26864_7_gram4 : Tree 12 := .close 6 0x908787a0984090a7a081a041
private theorem box26864_7_gram4_checked : box26864_7_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_7_gram4_run (by decide +kernel)

private def box26864_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram3_right.bind (run row26864Orientation.signs 26 0x429792b6b953923142317480218095a491a4a97454a187a074a082a0a480b21074a9b0a891a7b1a5a97474a1ba81a481a081a051))).map Grid.toRows)
private def box26864_7_gram5_run0 : Option (Grid 12) := box26864_7_gram5_run0Rows.map Grid.ofRows
private theorem box26864_7_gram5_run0_eq : (box26864_7_gram3_right.bind (run row26864Orientation.signs 26 0x429792b6b953923142317480218095a491a4a97454a187a074a082a0a480b21074a9b0a891a7b1a5a97474a1ba81a481a081a051)) = box26864_7_gram5_run0 := by decide +kernel

private theorem box26864_7_gram5_run : box26864_7_gram3_right.bind (run row26864Orientation.signs 26 0x429792b6b953923142317480218095a491a4a97454a187a074a082a0a480b21074a9b0a891a7b1a5a97474a1ba81a481a081a051) = box26864_7_gram5_run0 :=
  box26864_7_gram5_run0_eq

def box26864_7_gram5 : Tree 12 := .close 26 0x429792b6b953923142317480218095a491a4a97454a187a074a082a0a480b21074a9b0a891a7b1a5a97474a1ba81a481a081a051
private theorem box26864_7_gram5_checked : box26864_7_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_7_gram5_run (by decide +kernel)

def box26864_7_gram3 : Tree 12 := .split 8 0x82304210321071802180827082307081 1 10 (62531524472870) box26864_7_gram4 box26864_7_gram5
private theorem box26864_7_gram3_checked : box26864_7_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_7_gram3_run box26864_7_gram3_left_eq box26864_7_gram3_right_eq box26864_7_gram4_checked box26864_7_gram5_checked

private theorem box26864_7_gram6_run : box26864_7_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_7_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_7_gram2_right

private def box26864_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram2_right 0 0 1 10 (62531524472870) false).map Grid.toRows)
private def box26864_7_gram6_left : Option (Grid 12) := box26864_7_gram6_leftRows.map Grid.ofRows
private theorem box26864_7_gram6_left_eq : splitChild? row26864Orientation.signs box26864_7_gram2_right 0 0 1 10 (62531524472870) false = box26864_7_gram6_left := by decide +kernel

private def box26864_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram2_right 0 0 1 10 (62531524472870) true).map Grid.toRows)
private def box26864_7_gram6_right : Option (Grid 12) := box26864_7_gram6_rightRows.map Grid.ofRows
private theorem box26864_7_gram6_right_eq : splitChild? row26864Orientation.signs box26864_7_gram2_right 0 0 1 10 (62531524472870) true = box26864_7_gram6_right := by decide +kernel

private def box26864_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram6_left.bind (run row26864Orientation.signs 32 0x742074a9429770949084907292a1a97142a0987074a9a28790a490849174a97174802180827082304210321074a9a97491747081a480748074a9a97487a174a182a170a1a481a081a041))).map Grid.toRows)
private def box26864_7_gram7_run0 : Option (Grid 12) := box26864_7_gram7_run0Rows.map Grid.ofRows
private theorem box26864_7_gram7_run0_eq : (box26864_7_gram6_left.bind (run row26864Orientation.signs 32 0x742074a9429770949084907292a1a97142a0987074a9a28790a490849174a97174802180827082304210321074a9a97491747081a480748074a9a97487a174a182a170a1a481a081a041)) = box26864_7_gram7_run0 := by decide +kernel

private def box26864_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram7_run0.bind (run row26864Orientation.signs 5 0x742074a9429770949084))).map Grid.toRows)
private def box26864_7_gram7_run32 : Option (Grid 12) := box26864_7_gram7_run32Rows.map Grid.ofRows
private theorem box26864_7_gram7_run32_eq : (box26864_7_gram7_run0.bind (run row26864Orientation.signs 5 0x742074a9429770949084)) = box26864_7_gram7_run32 := by decide +kernel

private theorem box26864_7_gram7_run : box26864_7_gram6_left.bind (run row26864Orientation.signs 37 0x742074a9429770949084907292a1a97142a0987074a9a28790a490849174a97174802180827082304210321074a9a97491747081a480748074a9a97487a174a182a170a1a481a081a041) = box26864_7_gram7_run32 :=
  run_from_eq row26864Orientation.signs 32 5 0x742074a9429770949084907292a1a97142a0987074a9a28790a490849174a97174802180827082304210321074a9a97491747081a480748074a9a97487a174a182a170a1a481a081a041 box26864_7_gram7_run0_eq (box26864_7_gram7_run32_eq)

def box26864_7_gram7 : Tree 12 := .close 37 0x742074a9429770949084907292a1a97142a0987074a9a28790a490849174a97174802180827082304210321074a9a97491747081a480748074a9a97487a174a182a170a1a481a081a041
private theorem box26864_7_gram7_checked : box26864_7_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_7_gram7_run (by decide +kernel)

private def box26864_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram6_right.bind (run row26864Orientation.signs 26 0x321074a93280218082303210a974a28021808230321074a92180823098a491a4a97487a174a1a38187a082a0a480a340a081a051))).map Grid.toRows)
private def box26864_7_gram8_run0 : Option (Grid 12) := box26864_7_gram8_run0Rows.map Grid.ofRows
private theorem box26864_7_gram8_run0_eq : (box26864_7_gram6_right.bind (run row26864Orientation.signs 26 0x321074a93280218082303210a974a28021808230321074a92180823098a491a4a97487a174a1a38187a082a0a480a340a081a051)) = box26864_7_gram8_run0 := by decide +kernel

private theorem box26864_7_gram8_run : box26864_7_gram6_right.bind (run row26864Orientation.signs 26 0x321074a93280218082303210a974a28021808230321074a92180823098a491a4a97487a174a1a38187a082a0a480a340a081a051) = box26864_7_gram8_run0 :=
  box26864_7_gram8_run0_eq

private def box26864_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram8_run0 0 0 1 7 (-72833279326109) false).map Grid.toRows)
private def box26864_7_gram8_left : Option (Grid 12) := box26864_7_gram8_leftRows.map Grid.ofRows
private theorem box26864_7_gram8_left_eq : splitChild? row26864Orientation.signs box26864_7_gram8_run0 0 0 1 7 (-72833279326109) false = box26864_7_gram8_left := by decide +kernel

private def box26864_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram8_run0 0 0 1 7 (-72833279326109) true).map Grid.toRows)
private def box26864_7_gram8_right : Option (Grid 12) := box26864_7_gram8_rightRows.map Grid.ofRows
private theorem box26864_7_gram8_right_eq : splitChild? row26864Orientation.signs box26864_7_gram8_run0 0 0 1 7 (-72833279326109) true = box26864_7_gram8_right := by decide +kernel

private def box26864_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram8_left.bind (run row26864Orientation.signs 18 0x9084907292819870984090a4a974917490727481708174a9a97492a387a174a1a971a271))).map Grid.toRows)
private def box26864_7_gram9_run0 : Option (Grid 12) := box26864_7_gram9_run0Rows.map Grid.ofRows
private theorem box26864_7_gram9_run0_eq : (box26864_7_gram8_left.bind (run row26864Orientation.signs 18 0x9084907292819870984090a4a974917490727481708174a9a97492a387a174a1a971a271)) = box26864_7_gram9_run0 := by decide +kernel

private theorem box26864_7_gram9_run : box26864_7_gram8_left.bind (run row26864Orientation.signs 18 0x9084907292819870984090a4a974917490727481708174a9a97492a387a174a1a971a271) = box26864_7_gram9_run0 :=
  box26864_7_gram9_run0_eq

def box26864_7_gram9 : Tree 12 := .close 18 0x9084907292819870984090a4a974917490727481708174a9a97492a387a174a1a971a271
private theorem box26864_7_gram9_checked : box26864_7_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_7_gram9_run (by decide +kernel)

private def box26864_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram8_right.bind (run row26864Orientation.signs 8 0xa497a980984090729281708191747481))).map Grid.toRows)
private def box26864_7_gram10_run0 : Option (Grid 12) := box26864_7_gram10_run0Rows.map Grid.ofRows
private theorem box26864_7_gram10_run0_eq : (box26864_7_gram8_right.bind (run row26864Orientation.signs 8 0xa497a980984090729281708191747481)) = box26864_7_gram10_run0 := by decide +kernel

private theorem box26864_7_gram10_run : box26864_7_gram8_right.bind (run row26864Orientation.signs 8 0xa497a980984090729281708191747481) = box26864_7_gram10_run0 :=
  box26864_7_gram10_run0_eq

def box26864_7_gram10 : Tree 12 := .close 8 0xa497a980984090729281708191747481
private theorem box26864_7_gram10_checked : box26864_7_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_7_gram10_run (by decide +kernel)

def box26864_7_gram8 : Tree 12 := .split 26 0x321074a93280218082303210a974a28021808230321074a92180823098a491a4a97487a174a1a38187a082a0a480a340a081a051 1 7 (-72833279326109) box26864_7_gram9 box26864_7_gram10
private theorem box26864_7_gram8_checked : box26864_7_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_7_gram8_run box26864_7_gram8_left_eq box26864_7_gram8_right_eq box26864_7_gram9_checked box26864_7_gram10_checked

def box26864_7_gram6 : Tree 12 := .split 0 0x0 1 10 (62531524472870) box26864_7_gram7 box26864_7_gram8
private theorem box26864_7_gram6_checked : box26864_7_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_7_gram6_run box26864_7_gram6_left_eq box26864_7_gram6_right_eq box26864_7_gram7_checked box26864_7_gram8_checked

def box26864_7_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-104868952184987) box26864_7_gram3 box26864_7_gram6
private theorem box26864_7_gram2_checked : box26864_7_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_7_gram2_run box26864_7_gram2_left_eq box26864_7_gram2_right_eq box26864_7_gram3_checked box26864_7_gram6_checked

private def box26864_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041))).map Grid.toRows)
private def box26864_7_gram11_run0 : Option (Grid 12) := box26864_7_gram11_run0Rows.map Grid.ofRows
private theorem box26864_7_gram11_run0_eq : (box26864_7_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041)) = box26864_7_gram11_run0 := by decide +kernel

private theorem box26864_7_gram11_run : box26864_7_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041) = box26864_7_gram11_run0 :=
  box26864_7_gram11_run0_eq

def box26864_7_gram11 : Tree 12 := .close 10 0x40a550a4a05454a354a1a381a184a084a451a041
private theorem box26864_7_gram11_checked : box26864_7_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_7_gram11_run (by decide +kernel)

def box26864_7_gram1 : Tree 12 := .split 2 0x87407081 1 10 (103916447472961) box26864_7_gram2 box26864_7_gram11
private theorem box26864_7_gram1_checked : box26864_7_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_7_gram1_run box26864_7_gram1_left_eq box26864_7_gram1_right_eq box26864_7_gram2_checked box26864_7_gram11_checked

private def box26864_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram0_right.bind (run row26864Orientation.signs 6 0x82a0a07270818740708171a4))).map Grid.toRows)
private def box26864_7_gram12_run0 : Option (Grid 12) := box26864_7_gram12_run0Rows.map Grid.ofRows
private theorem box26864_7_gram12_run0_eq : (box26864_7_gram0_right.bind (run row26864Orientation.signs 6 0x82a0a07270818740708171a4)) = box26864_7_gram12_run0 := by decide +kernel

private theorem box26864_7_gram12_run : box26864_7_gram0_right.bind (run row26864Orientation.signs 6 0x82a0a07270818740708171a4) = box26864_7_gram12_run0 :=
  box26864_7_gram12_run0_eq

private def box26864_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram12_run0 0 0 1 7 (23291931395079) false).map Grid.toRows)
private def box26864_7_gram12_left : Option (Grid 12) := box26864_7_gram12_leftRows.map Grid.ofRows
private theorem box26864_7_gram12_left_eq : splitChild? row26864Orientation.signs box26864_7_gram12_run0 0 0 1 7 (23291931395079) false = box26864_7_gram12_left := by decide +kernel

private def box26864_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram12_run0 0 0 1 7 (23291931395079) true).map Grid.toRows)
private def box26864_7_gram12_right : Option (Grid 12) := box26864_7_gram12_rightRows.map Grid.ofRows
private theorem box26864_7_gram12_right_eq : splitChild? row26864Orientation.signs box26864_7_gram12_run0 0 0 1 7 (23291931395079) true = box26864_7_gram12_right := by decide +kernel

private def box26864_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram12_left.bind (run row26864Orientation.signs 7 0x823032109174a180218082303210))).map Grid.toRows)
private def box26864_7_gram13_run0 : Option (Grid 12) := box26864_7_gram13_run0Rows.map Grid.ofRows
private theorem box26864_7_gram13_run0_eq : (box26864_7_gram12_left.bind (run row26864Orientation.signs 7 0x823032109174a180218082303210)) = box26864_7_gram13_run0 := by decide +kernel

private theorem box26864_7_gram13_run : box26864_7_gram12_left.bind (run row26864Orientation.signs 7 0x823032109174a180218082303210) = box26864_7_gram13_run0 :=
  box26864_7_gram13_run0_eq

private def box26864_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram13_run0 0 0 1 10 (81185445098489) false).map Grid.toRows)
private def box26864_7_gram13_left : Option (Grid 12) := box26864_7_gram13_leftRows.map Grid.ofRows
private theorem box26864_7_gram13_left_eq : splitChild? row26864Orientation.signs box26864_7_gram13_run0 0 0 1 10 (81185445098489) false = box26864_7_gram13_left := by decide +kernel

private def box26864_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram13_run0 0 0 1 10 (81185445098489) true).map Grid.toRows)
private def box26864_7_gram13_right : Option (Grid 12) := box26864_7_gram13_rightRows.map Grid.ofRows
private theorem box26864_7_gram13_right_eq : splitChild? row26864Orientation.signs box26864_7_gram13_run0 0 0 1 10 (81185445098489) true = box26864_7_gram13_right := by decide +kernel

private def box26864_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram13_left.bind (run row26864Orientation.signs 13 0x82a0a271218082a0a2712180a2874283827182a0a48087a1a081))).map Grid.toRows)
private def box26864_7_gram14_run0 : Option (Grid 12) := box26864_7_gram14_run0Rows.map Grid.ofRows
private theorem box26864_7_gram14_run0_eq : (box26864_7_gram13_left.bind (run row26864Orientation.signs 13 0x82a0a271218082a0a2712180a2874283827182a0a48087a1a081)) = box26864_7_gram14_run0 := by decide +kernel

private theorem box26864_7_gram14_run : box26864_7_gram13_left.bind (run row26864Orientation.signs 13 0x82a0a271218082a0a2712180a2874283827182a0a48087a1a081) = box26864_7_gram14_run0 :=
  box26864_7_gram14_run0_eq

private def box26864_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram14_run0 0 0 1 7 (-8752837536076) false).map Grid.toRows)
private def box26864_7_gram14_left : Option (Grid 12) := box26864_7_gram14_leftRows.map Grid.ofRows
private theorem box26864_7_gram14_left_eq : splitChild? row26864Orientation.signs box26864_7_gram14_run0 0 0 1 7 (-8752837536076) false = box26864_7_gram14_left := by decide +kernel

private def box26864_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_7_gram14_run0 0 0 1 7 (-8752837536076) true).map Grid.toRows)
private def box26864_7_gram14_right : Option (Grid 12) := box26864_7_gram14_rightRows.map Grid.ofRows
private theorem box26864_7_gram14_right_eq : splitChild? row26864Orientation.signs box26864_7_gram14_run0 0 0 1 7 (-8752837536076) true = box26864_7_gram14_right := by decide +kernel

private def box26864_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram14_left.bind (run row26864Orientation.signs 14 0x7240742042977481708192a042a0907287a192a17081a971a2712180))).map Grid.toRows)
private def box26864_7_gram15_run0 : Option (Grid 12) := box26864_7_gram15_run0Rows.map Grid.ofRows
private theorem box26864_7_gram15_run0_eq : (box26864_7_gram14_left.bind (run row26864Orientation.signs 14 0x7240742042977481708192a042a0907287a192a17081a971a2712180)) = box26864_7_gram15_run0 := by decide +kernel

private theorem box26864_7_gram15_run : box26864_7_gram14_left.bind (run row26864Orientation.signs 14 0x7240742042977481708192a042a0907287a192a17081a971a2712180) = box26864_7_gram15_run0 :=
  box26864_7_gram15_run0_eq

def box26864_7_gram15 : Tree 12 := .close 14 0x7240742042977481708192a042a0907287a192a17081a971a2712180
private theorem box26864_7_gram15_checked : box26864_7_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_7_gram15_run (by decide +kernel)

private def box26864_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram14_right.bind (run row26864Orientation.signs 32 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a190817081a971a2719841a38091802180a940984082a798a49174907287a192a174817081a971a271903182a0a480a180218082a79174a07287a174817081a2718271))).map Grid.toRows)
private def box26864_7_gram16_run0 : Option (Grid 12) := box26864_7_gram16_run0Rows.map Grid.ofRows
private theorem box26864_7_gram16_run0_eq : (box26864_7_gram14_right.bind (run row26864Orientation.signs 32 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a190817081a971a2719841a38091802180a940984082a798a49174907287a192a174817081a971a271903182a0a480a180218082a79174a07287a174817081a2718271)) = box26864_7_gram16_run0 := by decide +kernel

private def box26864_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram16_run0.bind (run row26864Orientation.signs 32 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a19081))).map Grid.toRows)
private def box26864_7_gram16_run32 : Option (Grid 12) := box26864_7_gram16_run32Rows.map Grid.ofRows
private theorem box26864_7_gram16_run32_eq : (box26864_7_gram16_run0.bind (run row26864Orientation.signs 32 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a19081)) = box26864_7_gram16_run32 := by decide +kernel

private def box26864_7_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram16_run32.bind (run row26864Orientation.signs 14 0x20966094608460a2a6928692a082907290817081a271927182719841))).map Grid.toRows)
private def box26864_7_gram16_run64 : Option (Grid 12) := box26864_7_gram16_run64Rows.map Grid.ofRows
private theorem box26864_7_gram16_run64_eq : (box26864_7_gram16_run32.bind (run row26864Orientation.signs 14 0x20966094608460a2a6928692a082907290817081a271927182719841)) = box26864_7_gram16_run64 := by decide +kernel

private theorem box26864_7_gram16_run : box26864_7_gram14_right.bind (run row26864Orientation.signs 78 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a190817081a971a2719841a38091802180a940984082a798a49174907287a192a174817081a971a271903182a0a480a180218082a79174a07287a174817081a2718271) = box26864_7_gram16_run64 :=
  run_from_eq row26864Orientation.signs 32 46 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a190817081a971a2719841a38091802180a940984082a798a49174907287a192a174817081a971a271903182a0a480a180218082a79174a07287a174817081a2718271 box26864_7_gram16_run0_eq (run_from_eq row26864Orientation.signs 32 14 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a19081 box26864_7_gram16_run32_eq (box26864_7_gram16_run64_eq))

def box26864_7_gram16 : Tree 12 := .close 78 0x20966094608460a2a6928692a082907290817081a271927182719841872164a0a690a980a480a180218098409140a620a6b8a29782969072607292719841904192a082a08690a980984091409184ba5370a2a0729072607292a190817081a971a2719841a38091802180a940984082a798a49174907287a192a174817081a971a271903182a0a480a180218082a79174a07287a174817081a2718271
private theorem box26864_7_gram16_checked : box26864_7_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_7_gram16_run (by decide +kernel)

def box26864_7_gram14 : Tree 12 := .split 13 0x82a0a271218082a0a2712180a2874283827182a0a48087a1a081 1 7 (-8752837536076) box26864_7_gram15 box26864_7_gram16
private theorem box26864_7_gram14_checked : box26864_7_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_7_gram14_run box26864_7_gram14_left_eq box26864_7_gram14_right_eq box26864_7_gram15_checked box26864_7_gram16_checked

private def box26864_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram13_right.bind (run row26864Orientation.signs 32 0xb296b962b98192819180218098408230b2103210b08491749072b4817481b0817081b431923182a021808740714082a7b1a591a4917470a287a174a1ba81a081a451))).map Grid.toRows)
private def box26864_7_gram17_run0 : Option (Grid 12) := box26864_7_gram17_run0Rows.map Grid.ofRows
private theorem box26864_7_gram17_run0_eq : (box26864_7_gram13_right.bind (run row26864Orientation.signs 32 0xb296b962b98192819180218098408230b2103210b08491749072b4817481b0817081b431923182a021808740714082a7b1a591a4917470a287a174a1ba81a081a451)) = box26864_7_gram17_run0 := by decide +kernel

private def box26864_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram17_run0.bind (run row26864Orientation.signs 1 0xb296))).map Grid.toRows)
private def box26864_7_gram17_run32 : Option (Grid 12) := box26864_7_gram17_run32Rows.map Grid.ofRows
private theorem box26864_7_gram17_run32_eq : (box26864_7_gram17_run0.bind (run row26864Orientation.signs 1 0xb296)) = box26864_7_gram17_run32 := by decide +kernel

private theorem box26864_7_gram17_run : box26864_7_gram13_right.bind (run row26864Orientation.signs 33 0xb296b962b98192819180218098408230b2103210b08491749072b4817481b0817081b431923182a021808740714082a7b1a591a4917470a287a174a1ba81a081a451) = box26864_7_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 1 0xb296b962b98192819180218098408230b2103210b08491749072b4817481b0817081b431923182a021808740714082a7b1a591a4917470a287a174a1ba81a081a451 box26864_7_gram17_run0_eq (box26864_7_gram17_run32_eq)

def box26864_7_gram17 : Tree 12 := .close 33 0xb296b962b98192819180218098408230b2103210b08491749072b4817481b0817081b431923182a021808740714082a7b1a591a4917470a287a174a1ba81a081a451
private theorem box26864_7_gram17_checked : box26864_7_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_7_gram17_run (by decide +kernel)

def box26864_7_gram13 : Tree 12 := .split 7 0x823032109174a180218082303210 1 10 (81185445098489) box26864_7_gram14 box26864_7_gram17
private theorem box26864_7_gram13_checked : box26864_7_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_7_gram13_run box26864_7_gram13_left_eq box26864_7_gram13_right_eq box26864_7_gram14_checked box26864_7_gram17_checked

private def box26864_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram12_right.bind (run row26864Orientation.signs 32 0xb286b2938692b962986298419231b2803280918021809840824082104210b0a821a74297b2969174ba53907292a17481a27142a0a380a18071802180827082a721a7a2874287a9749174a07287a17481a2817081a9718271874121808230))).map Grid.toRows)
private def box26864_7_gram18_run0 : Option (Grid 12) := box26864_7_gram18_run0Rows.map Grid.ofRows
private theorem box26864_7_gram18_run0_eq : (box26864_7_gram12_right.bind (run row26864Orientation.signs 32 0xb286b2938692b962986298419231b2803280918021809840824082104210b0a821a74297b2969174ba53907292a17481a27142a0a380a18071802180827082a721a7a2874287a9749174a07287a17481a2817081a9718271874121808230)) = box26864_7_gram18_run0 := by decide +kernel

private def box26864_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_7_gram18_run0.bind (run row26864Orientation.signs 15 0xb286b2938692b962986298419231b2803280918021809840824082104210))).map Grid.toRows)
private def box26864_7_gram18_run32 : Option (Grid 12) := box26864_7_gram18_run32Rows.map Grid.ofRows
private theorem box26864_7_gram18_run32_eq : (box26864_7_gram18_run0.bind (run row26864Orientation.signs 15 0xb286b2938692b962986298419231b2803280918021809840824082104210)) = box26864_7_gram18_run32 := by decide +kernel

private theorem box26864_7_gram18_run : box26864_7_gram12_right.bind (run row26864Orientation.signs 47 0xb286b2938692b962986298419231b2803280918021809840824082104210b0a821a74297b2969174ba53907292a17481a27142a0a380a18071802180827082a721a7a2874287a9749174a07287a17481a2817081a9718271874121808230) = box26864_7_gram18_run32 :=
  run_from_eq row26864Orientation.signs 32 15 0xb286b2938692b962986298419231b2803280918021809840824082104210b0a821a74297b2969174ba53907292a17481a27142a0a380a18071802180827082a721a7a2874287a9749174a07287a17481a2817081a9718271874121808230 box26864_7_gram18_run0_eq (box26864_7_gram18_run32_eq)

def box26864_7_gram18 : Tree 12 := .close 47 0xb286b2938692b962986298419231b2803280918021809840824082104210b0a821a74297b2969174ba53907292a17481a27142a0a380a18071802180827082a721a7a2874287a9749174a07287a17481a2817081a9718271874121808230
private theorem box26864_7_gram18_checked : box26864_7_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_7_gram18_run (by decide +kernel)

def box26864_7_gram12 : Tree 12 := .split 6 0x82a0a07270818740708171a4 1 7 (23291931395079) box26864_7_gram13 box26864_7_gram18
private theorem box26864_7_gram12_checked : box26864_7_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_7_gram12_run box26864_7_gram12_left_eq box26864_7_gram12_right_eq box26864_7_gram13_checked box26864_7_gram18_checked

def box26864_7_gram0 : Tree 12 := .split 10 0x21303210a0812130321074a99043804380412130 1 7 (-40797606467230) box26864_7_gram1 box26864_7_gram12
private theorem box26864_7_gram0_checked : box26864_7_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_7_start = true :=
  Tree.checkToFrom_split_eq box26864_7_gram0_run box26864_7_gram0_left_eq box26864_7_gram0_right_eq box26864_7_gram1_checked box26864_7_gram12_checked

def box26864_7 : CoherenceTree 12 := .box box26864_7_gram0

theorem box26864_7_checked : box26864_7.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26864_7_gram0)
    box26864_7_start_eq box26864_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
