module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_5_gram149_run : box30328_5_gram148_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram148_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram148_left

private def box30328_5_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram148_left 0 0 0 5 (181320498889141) false).map Grid.toRows)
private def box30328_5_gram149_left : Option (Grid 12) := box30328_5_gram149_leftRows.map Grid.ofRows
private theorem box30328_5_gram149_left_eq : splitChild? row30328Orientation.signs box30328_5_gram148_left 0 0 0 5 (181320498889141) false = box30328_5_gram149_left := by decide +kernel

private def box30328_5_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram148_left 0 0 0 5 (181320498889141) true).map Grid.toRows)
private def box30328_5_gram149_right : Option (Grid 12) := box30328_5_gram149_rightRows.map Grid.ofRows
private theorem box30328_5_gram149_right_eq : splitChild? row30328Orientation.signs box30328_5_gram148_left 0 0 0 5 (181320498889141) true = box30328_5_gram149_right := by decide +kernel

private def box30328_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram149_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_5_gram150_run0 : Option (Grid 12) := box30328_5_gram150_run0Rows.map Grid.ofRows
private theorem box30328_5_gram150_run0_eq : (box30328_5_gram149_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_5_gram150_run0 := by decide +kernel

private theorem box30328_5_gram150_run : box30328_5_gram149_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_5_gram150_run0 :=
  box30328_5_gram150_run0_eq

private def box30328_5_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram150_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram150_left : Option (Grid 12) := box30328_5_gram150_leftRows.map Grid.ofRows
private theorem box30328_5_gram150_left_eq : splitChild? row30328Orientation.signs box30328_5_gram150_run0 0 0 0 7 (87017731008459) false = box30328_5_gram150_left := by decide +kernel

private def box30328_5_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram150_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram150_right : Option (Grid 12) := box30328_5_gram150_rightRows.map Grid.ofRows
private theorem box30328_5_gram150_right_eq : splitChild? row30328Orientation.signs box30328_5_gram150_run0 0 0 0 7 (87017731008459) true = box30328_5_gram150_right := by decide +kernel

private theorem box30328_5_gram151_run : box30328_5_gram150_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram150_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram150_left

private def box30328_5_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram150_left 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram151_left : Option (Grid 12) := box30328_5_gram151_leftRows.map Grid.ofRows
private theorem box30328_5_gram151_left_eq : splitChild? row30328Orientation.signs box30328_5_gram150_left 0 0 5 7 (-182148929108199) false = box30328_5_gram151_left := by decide +kernel

private def box30328_5_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram150_left 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram151_right : Option (Grid 12) := box30328_5_gram151_rightRows.map Grid.ofRows
private theorem box30328_5_gram151_right_eq : splitChild? row30328Orientation.signs box30328_5_gram150_left 0 0 5 7 (-182148929108199) true = box30328_5_gram151_right := by decide +kernel

private def box30328_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram151_left.bind (run row30328Orientation.signs 31 0x92a6a0b5b0a5a6726072b052a051a6b0a1b0b2a072a0b0a5a051a1b072b5a0b571a5b0a56072b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram152_run0 : Option (Grid 12) := box30328_5_gram152_run0Rows.map Grid.ofRows
private theorem box30328_5_gram152_run0_eq : (box30328_5_gram151_left.bind (run row30328Orientation.signs 31 0x92a6a0b5b0a5a6726072b052a051a6b0a1b0b2a072a0b0a5a051a1b072b5a0b571a5b0a56072b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_5_gram152_run0 := by decide +kernel

private theorem box30328_5_gram152_run : box30328_5_gram151_left.bind (run row30328Orientation.signs 31 0x92a6a0b5b0a5a6726072b052a051a6b0a1b0b2a072a0b0a5a051a1b072b5a0b571a5b0a56072b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_5_gram152_run0 :=
  box30328_5_gram152_run0_eq

private def box30328_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram152_run0 0 0 0 5 (169532652904056) false).map Grid.toRows)
private def box30328_5_gram152_left : Option (Grid 12) := box30328_5_gram152_leftRows.map Grid.ofRows
private theorem box30328_5_gram152_left_eq : splitChild? row30328Orientation.signs box30328_5_gram152_run0 0 0 0 5 (169532652904056) false = box30328_5_gram152_left := by decide +kernel

private def box30328_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram152_run0 0 0 0 5 (169532652904056) true).map Grid.toRows)
private def box30328_5_gram152_right : Option (Grid 12) := box30328_5_gram152_rightRows.map Grid.ofRows
private theorem box30328_5_gram152_right_eq : splitChild? row30328Orientation.signs box30328_5_gram152_run0 0 0 0 5 (169532652904056) true = box30328_5_gram152_right := by decide +kernel

private def box30328_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram152_left.bind (run row30328Orientation.signs 32 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150))).map Grid.toRows)
private def box30328_5_gram153_run0 : Option (Grid 12) := box30328_5_gram153_run0Rows.map Grid.ofRows
private theorem box30328_5_gram153_run0_eq : (box30328_5_gram152_left.bind (run row30328Orientation.signs 32 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150)) = box30328_5_gram153_run0 := by decide +kernel

private def box30328_5_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram153_run0.bind (run row30328Orientation.signs 14 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b0))).map Grid.toRows)
private def box30328_5_gram153_run32 : Option (Grid 12) := box30328_5_gram153_run32Rows.map Grid.ofRows
private theorem box30328_5_gram153_run32_eq : (box30328_5_gram153_run0.bind (run row30328Orientation.signs 14 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b0)) = box30328_5_gram153_run32 := by decide +kernel

private theorem box30328_5_gram153_run : box30328_5_gram152_left.bind (run row30328Orientation.signs 46 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150) = box30328_5_gram153_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150 box30328_5_gram153_run0_eq (box30328_5_gram153_run32_eq)

def box30328_5_gram153 : Tree 12 := .close 46 0x762176b061a9217671a2a672a1726072b052b26172617621a6b071b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b071b0b2a072a092a6a0b5b0a597a2b1a26072b052a2b1a051ba21a6b0a1b0b2a072a02150
private theorem box30328_5_gram153_checked : box30328_5_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram153_run (by decide +kernel)

private def box30328_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram152_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram154_run0 : Option (Grid 12) := box30328_5_gram154_run0Rows.map Grid.ofRows
private theorem box30328_5_gram154_run0_eq : (box30328_5_gram152_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram154_run0 := by decide +kernel

private theorem box30328_5_gram154_run : box30328_5_gram152_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram154_run0 :=
  box30328_5_gram154_run0_eq

def box30328_5_gram154 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram154_checked : box30328_5_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram154_run (by decide +kernel)

def box30328_5_gram152 : Tree 12 := .split 31 0x92a6a0b5b0a5a6726072b052a051a6b0a1b0b2a072a0b0a5a051a1b072b5a0b571a5b0a56072b052a051a1b0b2a0a0b5b0a5b052a05172b5a1b5b2a5ba75 0 5 (169532652904056) box30328_5_gram153 box30328_5_gram154
private theorem box30328_5_gram152_checked : box30328_5_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram152_run box30328_5_gram152_left_eq box30328_5_gram152_right_eq box30328_5_gram153_checked box30328_5_gram154_checked

private def box30328_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram151_right.bind (run row30328Orientation.signs 32 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b571a5a672a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram155_run0 : Option (Grid 12) := box30328_5_gram155_run0Rows.map Grid.ofRows
private theorem box30328_5_gram155_run0_eq : (box30328_5_gram151_right.bind (run row30328Orientation.signs 32 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b571a5a672a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_5_gram155_run0 := by decide +kernel

private def box30328_5_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram155_run0.bind (run row30328Orientation.signs 32 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_5_gram155_run32 : Option (Grid 12) := box30328_5_gram155_run32Rows.map Grid.ofRows
private theorem box30328_5_gram155_run32_eq : (box30328_5_gram155_run0.bind (run row30328Orientation.signs 32 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a0)) = box30328_5_gram155_run32 := by decide +kernel

private def box30328_5_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram155_run32.bind (run row30328Orientation.signs 32 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b8))).map Grid.toRows)
private def box30328_5_gram155_run64 : Option (Grid 12) := box30328_5_gram155_run64Rows.map Grid.ofRows
private theorem box30328_5_gram155_run64_eq : (box30328_5_gram155_run32.bind (run row30328Orientation.signs 32 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b8)) = box30328_5_gram155_run64 := by decide +kernel

private def box30328_5_gram155_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram155_run64.bind (run row30328Orientation.signs 11 0x632132a0316061302130312061a963b83276217672b5))).map Grid.toRows)
private def box30328_5_gram155_run96 : Option (Grid 12) := box30328_5_gram155_run96Rows.map Grid.ofRows
private theorem box30328_5_gram155_run96_eq : (box30328_5_gram155_run64.bind (run row30328Orientation.signs 11 0x632132a0316061302130312061a963b83276217672b5)) = box30328_5_gram155_run96 := by decide +kernel

private theorem box30328_5_gram155_run : box30328_5_gram151_right.bind (run row30328Orientation.signs 107 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b571a5a672a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_5_gram155_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b571a5a672a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75 box30328_5_gram155_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a0 box30328_5_gram155_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b8 box30328_5_gram155_run64_eq (box30328_5_gram155_run96_eq)))

def box30328_5_gram155 : Tree 12 := .close 107 0x632132a0316061302130312061a963b83276217672b56385b26565838653a253a672a3726372a0726532a051a6b0a1b072a032a061a963b853b7b1a586738753a253a37263729172a07232a0b3706510b310531063b853b792a6a2b597a2a372a0726072b05286b1b071a051a6b0a1b071b0b2a072a032a0b3703170b310a37261723172a0726072b052b071a051a1b071b0b2a072a032a0a37092a672b571a5a672a072b052b271b071a051a1b071b072a0712072b571a5b0a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_5_gram155_checked : box30328_5_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram155_run (by decide +kernel)

def box30328_5_gram151 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram152 box30328_5_gram155
private theorem box30328_5_gram151_checked : box30328_5_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram150_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram151_run box30328_5_gram151_left_eq box30328_5_gram151_right_eq box30328_5_gram152_checked box30328_5_gram155_checked

private theorem box30328_5_gram156_run : box30328_5_gram150_right.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram150_right :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram150_right

private def box30328_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram150_right 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram156_left : Option (Grid 12) := box30328_5_gram156_leftRows.map Grid.ofRows
private theorem box30328_5_gram156_left_eq : splitChild? row30328Orientation.signs box30328_5_gram150_right 0 0 5 7 (-182148929108199) false = box30328_5_gram156_left := by decide +kernel

private def box30328_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram150_right 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram156_right : Option (Grid 12) := box30328_5_gram156_rightRows.map Grid.ofRows
private theorem box30328_5_gram156_right_eq : splitChild? row30328Orientation.signs box30328_5_gram150_right 0 0 5 7 (-182148929108199) true = box30328_5_gram156_right := by decide +kernel

private def box30328_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram156_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram157_run0 : Option (Grid 12) := box30328_5_gram157_run0Rows.map Grid.ofRows
private theorem box30328_5_gram157_run0_eq : (box30328_5_gram156_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram157_run0 := by decide +kernel

private theorem box30328_5_gram157_run : box30328_5_gram156_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram157_run0 :=
  box30328_5_gram157_run0_eq

def box30328_5_gram157 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram157_checked : box30328_5_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram156_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram157_run (by decide +kernel)

private def box30328_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram156_right.bind (run row30328Orientation.signs 32 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a051a1b0327072b5a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram158_run0 : Option (Grid 12) := box30328_5_gram158_run0Rows.map Grid.ofRows
private theorem box30328_5_gram158_run0_eq : (box30328_5_gram156_right.bind (run row30328Orientation.signs 32 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a051a1b0327072b5a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_5_gram158_run0 := by decide +kernel

private def box30328_5_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram158_run0.bind (run row30328Orientation.signs 29 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5))).map Grid.toRows)
private def box30328_5_gram158_run32 : Option (Grid 12) := box30328_5_gram158_run32Rows.map Grid.ofRows
private theorem box30328_5_gram158_run32_eq : (box30328_5_gram158_run0.bind (run row30328Orientation.signs 29 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5)) = box30328_5_gram158_run32 := by decide +kernel

private theorem box30328_5_gram158_run : box30328_5_gram156_right.bind (run row30328Orientation.signs 61 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a051a1b0327072b5a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_5_gram158_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a051a1b0327072b5a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a05172b5a1b5b2a5ba75 box30328_5_gram158_run0_eq (box30328_5_gram158_run32_eq)

private def box30328_5_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram158_run32 0 0 0 7 (98805576993544) false).map Grid.toRows)
private def box30328_5_gram158_left : Option (Grid 12) := box30328_5_gram158_leftRows.map Grid.ofRows
private theorem box30328_5_gram158_left_eq : splitChild? row30328Orientation.signs box30328_5_gram158_run32 0 0 0 7 (98805576993544) false = box30328_5_gram158_left := by decide +kernel

private def box30328_5_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram158_run32 0 0 0 7 (98805576993544) true).map Grid.toRows)
private def box30328_5_gram158_right : Option (Grid 12) := box30328_5_gram158_rightRows.map Grid.ofRows
private theorem box30328_5_gram158_right_eq : splitChild? row30328Orientation.signs box30328_5_gram158_run32 0 0 0 7 (98805576993544) true = box30328_5_gram158_right := by decide +kernel

private def box30328_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram158_left.bind (run row30328Orientation.signs 31 0x86538562536286526352653263b86583865382538670652063b853b782b68673827380738753b37063703270b31053106072b052b2a072a03170b07171b0))).map Grid.toRows)
private def box30328_5_gram159_run0 : Option (Grid 12) := box30328_5_gram159_run0Rows.map Grid.ofRows
private theorem box30328_5_gram159_run0_eq : (box30328_5_gram158_left.bind (run row30328Orientation.signs 31 0x86538562536286526352653263b86583865382538670652063b853b782b68673827380738753b37063703270b31053106072b052b2a072a03170b07171b0)) = box30328_5_gram159_run0 := by decide +kernel

private theorem box30328_5_gram159_run : box30328_5_gram158_left.bind (run row30328Orientation.signs 31 0x86538562536286526352653263b86583865382538670652063b853b782b68673827380738753b37063703270b31053106072b052b2a072a03170b07171b0) = box30328_5_gram159_run0 :=
  box30328_5_gram159_run0_eq

def box30328_5_gram159 : Tree 12 := .close 31 0x86538562536286526352653263b86583865382538670652063b853b782b68673827380738753b37063703270b31053106072b052b2a072a03170b07171b0
private theorem box30328_5_gram159_checked : box30328_5_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram159_run (by decide +kernel)

private def box30328_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram158_right.bind (run row30328Orientation.signs 32 0x312021b77286327676b572b56385b2656583876386538253538287326532873063b882b680b6867080738753825382a063708230713065205310a8b7a0738073a8538753b3a2a372607253703270317072507150))).map Grid.toRows)
private def box30328_5_gram160_run0 : Option (Grid 12) := box30328_5_gram160_run0Rows.map Grid.ofRows
private theorem box30328_5_gram160_run0_eq : (box30328_5_gram158_right.bind (run row30328Orientation.signs 32 0x312021b77286327676b572b56385b2656583876386538253538287326532873063b882b680b6867080738753825382a063708230713065205310a8b7a0738073a8538753b3a2a372607253703270317072507150)) = box30328_5_gram160_run0 := by decide +kernel

private def box30328_5_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram160_run0.bind (run row30328Orientation.signs 10 0x312021b77286327676b572b56385b26565838763))).map Grid.toRows)
private def box30328_5_gram160_run32 : Option (Grid 12) := box30328_5_gram160_run32Rows.map Grid.ofRows
private theorem box30328_5_gram160_run32_eq : (box30328_5_gram160_run0.bind (run row30328Orientation.signs 10 0x312021b77286327676b572b56385b26565838763)) = box30328_5_gram160_run32 := by decide +kernel

private theorem box30328_5_gram160_run : box30328_5_gram158_right.bind (run row30328Orientation.signs 42 0x312021b77286327676b572b56385b2656583876386538253538287326532873063b882b680b6867080738753825382a063708230713065205310a8b7a0738073a8538753b3a2a372607253703270317072507150) = box30328_5_gram160_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x312021b77286327676b572b56385b2656583876386538253538287326532873063b882b680b6867080738753825382a063708230713065205310a8b7a0738073a8538753b3a2a372607253703270317072507150 box30328_5_gram160_run0_eq (box30328_5_gram160_run32_eq)

def box30328_5_gram160 : Tree 12 := .close 42 0x312021b77286327676b572b56385b2656583876386538253538287326532873063b882b680b6867080738753825382a063708230713065205310a8b7a0738073a8538753b3a2a372607253703270317072507150
private theorem box30328_5_gram160_checked : box30328_5_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram160_run (by decide +kernel)

def box30328_5_gram158 : Tree 12 := .split 61 0x317232a072b5a372a051a1b0b2a032a072b5a0b5a372b052a051a1b0b2a032a072b5a0b571a5b0a5a372b052a051a1b0b2a032a072b5a0b5b0a5a372b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a051a1b0327072b5a0b5b0a56372b052a051a1b0b2a03270a0b5b0a5b052a05172b5a1b5b2a5ba75 0 7 (98805576993544) box30328_5_gram159 box30328_5_gram160
private theorem box30328_5_gram158_checked : box30328_5_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram156_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram158_run box30328_5_gram158_left_eq box30328_5_gram158_right_eq box30328_5_gram159_checked box30328_5_gram160_checked

def box30328_5_gram156 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram157 box30328_5_gram158
private theorem box30328_5_gram156_checked : box30328_5_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram150_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram156_run box30328_5_gram156_left_eq box30328_5_gram156_right_eq box30328_5_gram157_checked box30328_5_gram158_checked

def box30328_5_gram150 : Tree 12 := .split 2 0x61202150 0 7 (87017731008459) box30328_5_gram151 box30328_5_gram156
private theorem box30328_5_gram150_checked : box30328_5_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram149_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram150_run box30328_5_gram150_left_eq box30328_5_gram150_right_eq box30328_5_gram151_checked box30328_5_gram156_checked

private def box30328_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram149_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_5_gram161_run0 : Option (Grid 12) := box30328_5_gram161_run0Rows.map Grid.ofRows
private theorem box30328_5_gram161_run0_eq : (box30328_5_gram149_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_5_gram161_run0 := by decide +kernel

private theorem box30328_5_gram161_run : box30328_5_gram149_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_5_gram161_run0 :=
  box30328_5_gram161_run0_eq

private def box30328_5_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram161_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram161_left : Option (Grid 12) := box30328_5_gram161_leftRows.map Grid.ofRows
private theorem box30328_5_gram161_left_eq : splitChild? row30328Orientation.signs box30328_5_gram161_run0 0 0 0 7 (87017731008459) false = box30328_5_gram161_left := by decide +kernel

private def box30328_5_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram161_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram161_right : Option (Grid 12) := box30328_5_gram161_rightRows.map Grid.ofRows
private theorem box30328_5_gram161_right_eq : splitChild? row30328Orientation.signs box30328_5_gram161_run0 0 0 0 7 (87017731008459) true = box30328_5_gram161_right := by decide +kernel

private theorem box30328_5_gram162_run : box30328_5_gram161_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram161_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram161_left

private def box30328_5_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram161_left 0 0 5 7 (-182148929108199) false).map Grid.toRows)
private def box30328_5_gram162_left : Option (Grid 12) := box30328_5_gram162_leftRows.map Grid.ofRows
private theorem box30328_5_gram162_left_eq : splitChild? row30328Orientation.signs box30328_5_gram161_left 0 0 5 7 (-182148929108199) false = box30328_5_gram162_left := by decide +kernel

private def box30328_5_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram161_left 0 0 5 7 (-182148929108199) true).map Grid.toRows)
private def box30328_5_gram162_right : Option (Grid 12) := box30328_5_gram162_rightRows.map Grid.ofRows
private theorem box30328_5_gram162_right_eq : splitChild? row30328Orientation.signs box30328_5_gram161_left 0 0 5 7 (-182148929108199) true = box30328_5_gram162_right := by decide +kernel

private def box30328_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram162_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram163_run0 : Option (Grid 12) := box30328_5_gram163_run0Rows.map Grid.ofRows
private theorem box30328_5_gram163_run0_eq : (box30328_5_gram162_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram163_run0 := by decide +kernel

private theorem box30328_5_gram163_run : box30328_5_gram162_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram163_run0 :=
  box30328_5_gram163_run0_eq

def box30328_5_gram163 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram163_checked : box30328_5_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram163_run (by decide +kernel)

private def box30328_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram162_right.bind (run row30328Orientation.signs 32 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a021ba92a6a0b5b0a5b0a2a0b1b052b2a0a0b5b052b2a1a1b5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram164_run0 : Option (Grid 12) := box30328_5_gram164_run0Rows.map Grid.ofRows
private theorem box30328_5_gram164_run0_eq : (box30328_5_gram162_right.bind (run row30328Orientation.signs 32 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a021ba92a6a0b5b0a5b0a2a0b1b052b2a0a0b5b052b2a1a1b5b0a5ba75)) = box30328_5_gram164_run0 := by decide +kernel

private def box30328_5_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram164_run0.bind (run row30328Orientation.signs 17 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0))).map Grid.toRows)
private def box30328_5_gram164_run32 : Option (Grid 12) := box30328_5_gram164_run32Rows.map Grid.ofRows
private theorem box30328_5_gram164_run32_eq : (box30328_5_gram164_run0.bind (run row30328Orientation.signs 17 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0)) = box30328_5_gram164_run32 := by decide +kernel

private theorem box30328_5_gram164_run : box30328_5_gram162_right.bind (run row30328Orientation.signs 49 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a021ba92a6a0b5b0a5b0a2a0b1b052b2a0a0b5b052b2a1a1b5b0a5ba75) = box30328_5_gram164_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a021ba92a6a0b5b0a5b0a2a0b1b052b2a0a0b5b052b2a1a1b5b0a5ba75 box30328_5_gram164_run0_eq (box30328_5_gram164_run32_eq)

private def box30328_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram164_run32 0 0 0 5 (193108344874226) false).map Grid.toRows)
private def box30328_5_gram164_left : Option (Grid 12) := box30328_5_gram164_leftRows.map Grid.ofRows
private theorem box30328_5_gram164_left_eq : splitChild? row30328Orientation.signs box30328_5_gram164_run32 0 0 0 5 (193108344874226) false = box30328_5_gram164_left := by decide +kernel

private def box30328_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram164_run32 0 0 0 5 (193108344874226) true).map Grid.toRows)
private def box30328_5_gram164_right : Option (Grid 12) := box30328_5_gram164_rightRows.map Grid.ofRows
private theorem box30328_5_gram164_right_eq : splitChild? row30328Orientation.signs box30328_5_gram164_run32 0 0 0 5 (193108344874226) true = box30328_5_gram164_right := by decide +kernel

private def box30328_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram164_left.bind (run row30328Orientation.signs 32 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b0b2a072a092a6a2b5a0b5b1a5b0a597a2a672a17260727152b052a2b17251a051ba21a6b0a1b0b2a02150))).map Grid.toRows)
private def box30328_5_gram165_run0 : Option (Grid 12) := box30328_5_gram165_run0Rows.map Grid.ofRows
private theorem box30328_5_gram165_run0_eq : (box30328_5_gram164_left.bind (run row30328Orientation.signs 32 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b0b2a072a092a6a2b5a0b5b1a5b0a597a2a672a17260727152b052a2b17251a051ba21a6b0a1b0b2a02150)) = box30328_5_gram165_run0 := by decide +kernel

private def box30328_5_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram165_run0.bind (run row30328Orientation.signs 19 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5))).map Grid.toRows)
private def box30328_5_gram165_run32 : Option (Grid 12) := box30328_5_gram165_run32Rows.map Grid.ofRows
private theorem box30328_5_gram165_run32_eq : (box30328_5_gram165_run0.bind (run row30328Orientation.signs 19 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5)) = box30328_5_gram165_run32 := by decide +kernel

private theorem box30328_5_gram165_run : box30328_5_gram164_left.bind (run row30328Orientation.signs 51 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b0b2a072a092a6a2b5a0b5b1a5b0a597a2a672a17260727152b052a2b17251a051ba21a6b0a1b0b2a02150) = box30328_5_gram165_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b0b2a072a092a6a2b5a0b5b1a5b0a597a2a672a17260727152b052a2b17251a051ba21a6b0a1b0b2a02150 box30328_5_gram165_run0_eq (box30328_5_gram165_run32_eq)

def box30328_5_gram165 : Tree 12 := .close 51 0x762172a0716061a9217671a2a672a1729172a072607271527261a051a6b0a1b072a061a9a2b5a0b5b1a5b0a5917261726072b052a051ba21a6b0a1b0b2a072a092a6a2b5a0b5b1a5b0a597a2a672a17260727152b052a2b17251a051ba21a6b0a1b0b2a02150
private theorem box30328_5_gram165_checked : box30328_5_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram165_run (by decide +kernel)

private def box30328_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram164_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram166_run0 : Option (Grid 12) := box30328_5_gram166_run0Rows.map Grid.ofRows
private theorem box30328_5_gram166_run0_eq : (box30328_5_gram164_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram166_run0 := by decide +kernel

private theorem box30328_5_gram166_run : box30328_5_gram164_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram166_run0 :=
  box30328_5_gram166_run0_eq

def box30328_5_gram166 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram166_checked : box30328_5_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram166_run (by decide +kernel)

def box30328_5_gram164 : Tree 12 := .split 49 0xa0b571a5b0a5b0a26072a0b1ba21a1b0b2a072b5a0b5b0a5b0a2a0b1ba21a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a021ba92a6a0b5b0a5b0a2a0b1b052b2a0a0b5b052b2a1a1b5b0a5ba75 0 5 (193108344874226) box30328_5_gram165 box30328_5_gram166
private theorem box30328_5_gram164_checked : box30328_5_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram162_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram164_run box30328_5_gram164_left_eq box30328_5_gram164_right_eq box30328_5_gram165_checked box30328_5_gram166_checked

def box30328_5_gram162 : Tree 12 := .split 0 0x0 5 7 (-182148929108199) box30328_5_gram163 box30328_5_gram164
private theorem box30328_5_gram162_checked : box30328_5_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram161_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram162_run box30328_5_gram162_left_eq box30328_5_gram162_right_eq box30328_5_gram163_checked box30328_5_gram164_checked

private def box30328_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram161_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram167_run0 : Option (Grid 12) := box30328_5_gram167_run0Rows.map Grid.ofRows
private theorem box30328_5_gram167_run0_eq : (box30328_5_gram161_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram167_run0 := by decide +kernel

private theorem box30328_5_gram167_run : box30328_5_gram161_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram167_run0 :=
  box30328_5_gram167_run0_eq

def box30328_5_gram167 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram167_checked : box30328_5_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram167_run (by decide +kernel)

def box30328_5_gram161 : Tree 12 := .split 2 0x61202150 0 7 (87017731008459) box30328_5_gram162 box30328_5_gram167
private theorem box30328_5_gram161_checked : box30328_5_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram161_run box30328_5_gram161_left_eq box30328_5_gram161_right_eq box30328_5_gram162_checked box30328_5_gram167_checked

def box30328_5_gram149 : Tree 12 := .split 0 0x0 0 5 (181320498889141) box30328_5_gram150 box30328_5_gram161
theorem box30328_5_gram149_checked : box30328_5_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram149_run box30328_5_gram149_left_eq box30328_5_gram149_right_eq box30328_5_gram150_checked box30328_5_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
