module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram205_right.bind (run row30328Orientation.signs 6 0xa0b56152b052a05140512150))).map Grid.toRows)
private def box30328_27_gram215_run0 : Option (Grid 12) := box30328_27_gram215_run0Rows.map Grid.ofRows
private theorem box30328_27_gram215_run0_eq : (box30328_27_gram205_right.bind (run row30328Orientation.signs 6 0xa0b56152b052a05140512150)) = box30328_27_gram215_run0 := by decide +kernel

private theorem box30328_27_gram215_run : box30328_27_gram205_right.bind (run row30328Orientation.signs 6 0xa0b56152b052a05140512150) = box30328_27_gram215_run0 :=
  box30328_27_gram215_run0_eq

private def box30328_27_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram215_run0 0 0 0 7 (50821322375375) false).map Grid.toRows)
private def box30328_27_gram215_left : Option (Grid 12) := box30328_27_gram215_leftRows.map Grid.ofRows
private theorem box30328_27_gram215_left_eq : splitChild? row30328Orientation.signs box30328_27_gram215_run0 0 0 0 7 (50821322375375) false = box30328_27_gram215_left := by decide +kernel

private def box30328_27_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram215_run0 0 0 0 7 (50821322375375) true).map Grid.toRows)
private def box30328_27_gram215_right : Option (Grid 12) := box30328_27_gram215_rightRows.map Grid.ofRows
private theorem box30328_27_gram215_right_eq : splitChild? row30328Orientation.signs box30328_27_gram215_run0 0 0 0 7 (50821322375375) true = box30328_27_gram215_right := by decide +kernel

private def box30328_27_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram215_left.bind (run row30328Orientation.signs 32 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a27072b571a5a172a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5b052b271a05172a0ba70a120a072b052b27172a07120))).map Grid.toRows)
private def box30328_27_gram216_run0 : Option (Grid 12) := box30328_27_gram216_run0Rows.map Grid.ofRows
private theorem box30328_27_gram216_run0_eq : (box30328_27_gram215_left.bind (run row30328Orientation.signs 32 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a27072b571a5a172a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5b052b271a05172a0ba70a120a072b052b27172a07120)) = box30328_27_gram216_run0 := by decide +kernel

private def box30328_27_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram216_run0.bind (run row30328Orientation.signs 31 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b0))).map Grid.toRows)
private def box30328_27_gram216_run32 : Option (Grid 12) := box30328_27_gram216_run32Rows.map Grid.ofRows
private theorem box30328_27_gram216_run32_eq : (box30328_27_gram216_run0.bind (run row30328Orientation.signs 31 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b0)) = box30328_27_gram216_run32 := by decide +kernel

private theorem box30328_27_gram216_run : box30328_27_gram215_left.bind (run row30328Orientation.signs 63 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a27072b571a5a172a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5b052b271a05172a0ba70a120a072b052b27172a07120) = box30328_27_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a27072b571a5a172a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5b052b271a05172a0ba70a120a072b052b27172a07120 box30328_27_gram216_run0_eq (box30328_27_gram216_run32_eq)

def box30328_27_gram216 : Tree 12 := .close 63 0x5041546064a940a990a790a6907697a290a2a67265726072a451a051a6b076b065b0a1b072a0ba70a270b17092a6a672a0726072b052b071a051a6b0a1b071b0b2a072a0ba70a27072b571a5a172a0726072b052b271b071a051a1b071b072a0ba7072b571a5b0a5b052b271a05172a0ba70a120a072b052b27172a07120
private theorem box30328_27_gram216_checked : box30328_27_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram215_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram216_run (by decide +kernel)

private theorem box30328_27_gram217_run : box30328_27_gram215_right.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram215_right :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram215_right

private def box30328_27_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram215_right 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram217_left : Option (Grid 12) := box30328_27_gram217_leftRows.map Grid.ofRows
private theorem box30328_27_gram217_left_eq : splitChild? row30328Orientation.signs box30328_27_gram215_right 0 0 5 7 (-188716769876642) false = box30328_27_gram217_left := by decide +kernel

private def box30328_27_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram215_right 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram217_right : Option (Grid 12) := box30328_27_gram217_rightRows.map Grid.ofRows
private theorem box30328_27_gram217_right_eq : splitChild? row30328Orientation.signs box30328_27_gram215_right 0 0 5 7 (-188716769876642) true = box30328_27_gram217_right := by decide +kernel

private def box30328_27_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram217_left.bind (run row30328Orientation.signs 22 0xa6b0a172a0726072b052b07172a072b571a5a051a1b071b0b2a0b0a5a072b052a05172b5a1b571b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram218_run0 : Option (Grid 12) := box30328_27_gram218_run0Rows.map Grid.ofRows
private theorem box30328_27_gram218_run0_eq : (box30328_27_gram217_left.bind (run row30328Orientation.signs 22 0xa6b0a172a0726072b052b07172a072b571a5a051a1b071b0b2a0b0a5a072b052a05172b5a1b571b5b2a5ba75)) = box30328_27_gram218_run0 := by decide +kernel

private theorem box30328_27_gram218_run : box30328_27_gram217_left.bind (run row30328Orientation.signs 22 0xa6b0a172a0726072b052b07172a072b571a5a051a1b071b0b2a0b0a5a072b052a05172b5a1b571b5b2a5ba75) = box30328_27_gram218_run0 :=
  box30328_27_gram218_run0_eq

private def box30328_27_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram218_run0 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram218_left : Option (Grid 12) := box30328_27_gram218_leftRows.map Grid.ofRows
private theorem box30328_27_gram218_left_eq : splitChild? row30328Orientation.signs box30328_27_gram218_run0 0 0 0 5 (152481891742644) false = box30328_27_gram218_left := by decide +kernel

private def box30328_27_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram218_run0 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram218_right : Option (Grid 12) := box30328_27_gram218_rightRows.map Grid.ofRows
private theorem box30328_27_gram218_right_eq : splitChild? row30328Orientation.signs box30328_27_gram218_run0 0 0 0 5 (152481891742644) true = box30328_27_gram218_right := by decide +kernel

private def box30328_27_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram218_left.bind (run row30328Orientation.signs 26 0x31b7b3a0a372637232a0a37232a092a6a0b5b0a5a672a372a17271b0b2a072a032a0ba70a370a270b170b4104210b052a0512150))).map Grid.toRows)
private def box30328_27_gram219_run0 : Option (Grid 12) := box30328_27_gram219_run0Rows.map Grid.ofRows
private theorem box30328_27_gram219_run0_eq : (box30328_27_gram218_left.bind (run row30328Orientation.signs 26 0x31b7b3a0a372637232a0a37232a092a6a0b5b0a5a672a372a17271b0b2a072a032a0ba70a370a270b170b4104210b052a0512150)) = box30328_27_gram219_run0 := by decide +kernel

private theorem box30328_27_gram219_run : box30328_27_gram218_left.bind (run row30328Orientation.signs 26 0x31b7b3a0a372637232a0a37232a092a6a0b5b0a5a672a372a17271b0b2a072a032a0ba70a370a270b170b4104210b052a0512150) = box30328_27_gram219_run0 :=
  box30328_27_gram219_run0_eq

private def box30328_27_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram219_run0 0 0 0 7 (62116941193960) false).map Grid.toRows)
private def box30328_27_gram219_left : Option (Grid 12) := box30328_27_gram219_leftRows.map Grid.ofRows
private theorem box30328_27_gram219_left_eq : splitChild? row30328Orientation.signs box30328_27_gram219_run0 0 0 0 7 (62116941193960) false = box30328_27_gram219_left := by decide +kernel

private def box30328_27_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram219_run0 0 0 0 7 (62116941193960) true).map Grid.toRows)
private def box30328_27_gram219_right : Option (Grid 12) := box30328_27_gram219_rightRows.map Grid.ofRows
private theorem box30328_27_gram219_right_eq : splitChild? row30328Orientation.signs box30328_27_gram219_run0 0 0 0 7 (62116941193960) true = box30328_27_gram219_right := by decide +kernel

private def box30328_27_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram219_left.bind (run row30328Orientation.signs 32 0x643163703170431064a961a940a963b843b831b790a69076865360a2a6729172a451a6b076b065b0a1b071b097a072a0b37053b790a263726172a0726072b07176b071b072a032a0ba70a270b170))).map Grid.toRows)
private def box30328_27_gram220_run0 : Option (Grid 12) := box30328_27_gram220_run0Rows.map Grid.ofRows
private theorem box30328_27_gram220_run0_eq : (box30328_27_gram219_left.bind (run row30328Orientation.signs 32 0x643163703170431064a961a940a963b843b831b790a69076865360a2a6729172a451a6b076b065b0a1b071b097a072a0b37053b790a263726172a0726072b07176b071b072a032a0ba70a270b170)) = box30328_27_gram220_run0 := by decide +kernel

private def box30328_27_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram220_run0.bind (run row30328Orientation.signs 7 0x643163703170431064a961a940a9))).map Grid.toRows)
private def box30328_27_gram220_run32 : Option (Grid 12) := box30328_27_gram220_run32Rows.map Grid.ofRows
private theorem box30328_27_gram220_run32_eq : (box30328_27_gram220_run0.bind (run row30328Orientation.signs 7 0x643163703170431064a961a940a9)) = box30328_27_gram220_run32 := by decide +kernel

private theorem box30328_27_gram220_run : box30328_27_gram219_left.bind (run row30328Orientation.signs 39 0x643163703170431064a961a940a963b843b831b790a69076865360a2a6729172a451a6b076b065b0a1b071b097a072a0b37053b790a263726172a0726072b07176b071b072a032a0ba70a270b170) = box30328_27_gram220_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x643163703170431064a961a940a963b843b831b790a69076865360a2a6729172a451a6b076b065b0a1b071b097a072a0b37053b790a263726172a0726072b07176b071b072a032a0ba70a270b170 box30328_27_gram220_run0_eq (box30328_27_gram220_run32_eq)

def box30328_27_gram220 : Tree 12 := .close 39 0x643163703170431064a961a940a963b843b831b790a69076865360a2a6729172a451a6b076b065b0a1b071b097a072a0b37053b790a263726172a0726072b07176b071b072a032a0ba70a270b170
private theorem box30328_27_gram220_checked : box30328_27_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram220_run (by decide +kernel)

private def box30328_27_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram219_right.bind (run row30328Orientation.signs 32 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b882b692a68653805260526532a6b0637063b882b68653825376b065b0637063b882b686536072605276b065b063705310321043b853b7607276b0b370a3703170))).map Grid.toRows)
private def box30328_27_gram221_run0 : Option (Grid 12) := box30328_27_gram221_run0Rows.map Grid.ofRows
private theorem box30328_27_gram221_run0_eq : (box30328_27_gram219_right.bind (run row30328Orientation.signs 32 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b882b692a68653805260526532a6b0637063b882b68653825376b065b0637063b882b686536072605276b065b063705310321043b853b7607276b0b370a3703170)) = box30328_27_gram221_run0 := by decide +kernel

private def box30328_27_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram221_run0.bind (run row30328Orientation.signs 32 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b8))).map Grid.toRows)
private def box30328_27_gram221_run32 : Option (Grid 12) := box30328_27_gram221_run32Rows.map Grid.ofRows
private theorem box30328_27_gram221_run32_eq : (box30328_27_gram221_run0.bind (run row30328Orientation.signs 32 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b8)) = box30328_27_gram221_run32 := by decide +kernel

private def box30328_27_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram221_run32.bind (run row30328Orientation.signs 29 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a69184))).map Grid.toRows)
private def box30328_27_gram221_run64 : Option (Grid 12) := box30328_27_gram221_run64Rows.map Grid.ofRows
private theorem box30328_27_gram221_run64_eq : (box30328_27_gram221_run32.bind (run row30328Orientation.signs 29 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a69184)) = box30328_27_gram221_run64 := by decide +kernel

private theorem box30328_27_gram221_run : box30328_27_gram219_right.bind (run row30328Orientation.signs 93 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b882b692a68653805260526532a6b0637063b882b68653825376b065b0637063b882b686536072605276b065b063705310321043b853b7607276b0b370a3703170) = box30328_27_gram221_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b882b692a68653805260526532a6b0637063b882b68653825376b065b0637063b882b686536072605276b065b063705310321043b853b7607276b0b370a3703170 box30328_27_gram221_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b8 box30328_27_gram221_run32_eq (box30328_27_gram221_run64_eq))

def box30328_27_gram221 : Tree 12 := .close 93 0x42a342634361634164a963b842b6a496619491849864867291726172643187b0a6b076b0a480a870a8508730813064a961a963b882b692a691848073867291726172607280526052653287b0a6b076b097a0a480a870a8508730813063b882b68073865390a2607280526052653287b076b065b06370a83063b882b692a68653805260526532a6b0637063b882b68653825376b065b0637063b882b686536072605276b065b063705310321043b853b7607276b0b370a3703170
private theorem box30328_27_gram221_checked : box30328_27_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram219_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram221_run (by decide +kernel)

def box30328_27_gram219 : Tree 12 := .split 26 0x31b7b3a0a372637232a0a37232a092a6a0b5b0a5a672a372a17271b0b2a072a032a0ba70a370a270b170b4104210b052a0512150 0 7 (62116941193960) box30328_27_gram220 box30328_27_gram221
private theorem box30328_27_gram219_checked : box30328_27_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram219_run box30328_27_gram219_left_eq box30328_27_gram219_right_eq box30328_27_gram220_checked box30328_27_gram221_checked

private def box30328_27_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram218_right.bind (run row30328Orientation.signs 32 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0b2a0ba70a370a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba7065a04210a0b5b0a5b052b271a0512150))).map Grid.toRows)
private def box30328_27_gram222_run0 : Option (Grid 12) := box30328_27_gram222_run0Rows.map Grid.ofRows
private theorem box30328_27_gram222_run0_eq : (box30328_27_gram218_right.bind (run row30328Orientation.signs 32 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0b2a0ba70a370a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba7065a04210a0b5b0a5b052b271a0512150)) = box30328_27_gram222_run0 := by decide +kernel

private def box30328_27_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram222_run0.bind (run row30328Orientation.signs 23 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0))).map Grid.toRows)
private def box30328_27_gram222_run32 : Option (Grid 12) := box30328_27_gram222_run32Rows.map Grid.ofRows
private theorem box30328_27_gram222_run32_eq : (box30328_27_gram222_run0.bind (run row30328Orientation.signs 23 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0)) = box30328_27_gram222_run32 := by decide +kernel

private theorem box30328_27_gram222_run : box30328_27_gram218_right.bind (run row30328Orientation.signs 55 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0b2a0ba70a370a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba7065a04210a0b5b0a5b052b271a0512150) = box30328_27_gram222_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0b2a0ba70a370a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba7065a04210a0b5b0a5b052b271a0512150 box30328_27_gram222_run0_eq (box30328_27_gram222_run32_eq)

private def box30328_27_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram222_run32 0 0 0 7 (62116941193960) false).map Grid.toRows)
private def box30328_27_gram222_left : Option (Grid 12) := box30328_27_gram222_leftRows.map Grid.ofRows
private theorem box30328_27_gram222_left_eq : splitChild? row30328Orientation.signs box30328_27_gram222_run32 0 0 0 7 (62116941193960) false = box30328_27_gram222_left := by decide +kernel

private def box30328_27_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram222_run32 0 0 0 7 (62116941193960) true).map Grid.toRows)
private def box30328_27_gram222_right : Option (Grid 12) := box30328_27_gram222_rightRows.map Grid.ofRows
private theorem box30328_27_gram222_right_eq : splitChild? row30328Orientation.signs box30328_27_gram222_run32 0 0 0 7 (62116941193960) true = box30328_27_gram222_right := by decide +kernel

private def box30328_27_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram222_left.bind (run row30328Orientation.signs 32 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b071b061b0b2a072a0ba70b3706370a270b31031b792a6a0b5b0a5637261726072b052b271a051a6b076b0a1b071b0b3a072a032a0ba70a3705370a270b170ba50))).map Grid.toRows)
private def box30328_27_gram223_run0 : Option (Grid 12) := box30328_27_gram223_run0Rows.map Grid.ofRows
private theorem box30328_27_gram223_run0_eq : (box30328_27_gram222_left.bind (run row30328Orientation.signs 32 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b071b061b0b2a072a0ba70b3706370a270b31031b792a6a0b5b0a5637261726072b052b271a051a6b076b0a1b071b0b3a072a032a0ba70a3705370a270b170ba50)) = box30328_27_gram223_run0 := by decide +kernel

private def box30328_27_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram223_run0.bind (run row30328Orientation.signs 32 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b0))).map Grid.toRows)
private def box30328_27_gram223_run32 : Option (Grid 12) := box30328_27_gram223_run32Rows.map Grid.ofRows
private theorem box30328_27_gram223_run32_eq : (box30328_27_gram223_run0.bind (run row30328Orientation.signs 32 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b0)) = box30328_27_gram223_run32 := by decide +kernel

private def box30328_27_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram223_run32.bind (run row30328Orientation.signs 12 0x63416370317064a963b843b843a6a4966194917261726072))).map Grid.toRows)
private def box30328_27_gram223_run64 : Option (Grid 12) := box30328_27_gram223_run64Rows.map Grid.ofRows
private theorem box30328_27_gram223_run64_eq : (box30328_27_gram223_run32.bind (run row30328Orientation.signs 12 0x63416370317064a963b843b843a6a4966194917261726072)) = box30328_27_gram223_run64 := by decide +kernel

private theorem box30328_27_gram223_run : box30328_27_gram222_left.bind (run row30328Orientation.signs 76 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b071b061b0b2a072a0ba70b3706370a270b31031b792a6a0b5b0a5637261726072b052b271a051a6b076b0a1b071b0b3a072a032a0ba70a3705370a270b170ba50) = box30328_27_gram223_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b071b061b0b2a072a0ba70b3706370a270b31031b792a6a0b5b0a5637261726072b052b271a051a6b076b0a1b071b0b3a072a032a0ba70a3705370a270b170ba50 box30328_27_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b0 box30328_27_gram223_run32_eq (box30328_27_gram223_run64_eq))

def box30328_27_gram223 : Tree 12 := .close 76 0x63416370317064a963b843b843a6a4966194917261726072a4516431a6b076b0a1b071b097a072a0ba70b370a3706370a270b1703170ba5064a963b843b831b7a0b5b0a5865390a26072b052a451a051a6b076b065b0a1b071b061b0b2a072a0ba70b3706370a270b31031b792a6a0b5b0a5637261726072b052b271a051a6b076b0a1b071b0b3a072a032a0ba70a3705370a270b170ba50
private theorem box30328_27_gram223_checked : box30328_27_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram222_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram223_run (by decide +kernel)

private def box30328_27_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram222_right.bind (run row30328Orientation.signs 32 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b686538052653263b882b68653825363b882b6865342315310321043b853b7b37031703120a8b5b0a5617286b1a6b065b074b071b061b0b3a0ba70a37063703270ba50))).map Grid.toRows)
private def box30328_27_gram224_run0 : Option (Grid 12) := box30328_27_gram224_run0Rows.map Grid.ofRows
private theorem box30328_27_gram224_run0_eq : (box30328_27_gram222_right.bind (run row30328Orientation.signs 32 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b686538052653263b882b68653825363b882b6865342315310321043b853b7b37031703120a8b5b0a5617286b1a6b065b074b071b061b0b3a0ba70a37063703270ba50)) = box30328_27_gram224_run0 := by decide +kernel

private def box30328_27_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram224_run0.bind (run row30328Orientation.signs 29 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b68653))).map Grid.toRows)
private def box30328_27_gram224_run32 : Option (Grid 12) := box30328_27_gram224_run32Rows.map Grid.ofRows
private theorem box30328_27_gram224_run32_eq : (box30328_27_gram224_run0.bind (run row30328Orientation.signs 29 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b68653)) = box30328_27_gram224_run32 := by decide +kernel

private theorem box30328_27_gram224_run : box30328_27_gram222_right.bind (run row30328Orientation.signs 61 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b686538052653263b882b68653825363b882b6865342315310321043b853b7b37031703120a8b5b0a5617286b1a6b065b074b071b061b0b3a0ba70a37063703270ba50) = box30328_27_gram224_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b686538052653263b882b68653825363b882b6865342315310321043b853b7b37031703120a8b5b0a5617286b1a6b065b074b071b061b0b3a0ba70a37063703270ba50 box30328_27_gram224_run0_eq (box30328_27_gram224_run32_eq)

def box30328_27_gram224 : Tree 12 := .close 61 0x42a742b6b471746164a961846471a480748064a974838073805287b0a480a870a8508730813082b68073865380526532405187b063b882b686538052653263b882b68653825363b882b6865342315310321043b853b7b37031703120a8b5b0a5617286b1a6b065b074b071b061b0b3a0ba70a37063703270ba50
private theorem box30328_27_gram224_checked : box30328_27_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram222_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram224_run (by decide +kernel)

def box30328_27_gram222 : Tree 12 := .split 55 0xa0b56072b052a051a1b0b2a072a0ba70a0b5b0a563726172b052a051a1b0b2a032a0ba70a0b5b0a5b052a051a1b0b2a0ba70a370a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba70a0b5b0a5b052a051a1b0b2a0ba7065a04210a0b5b0a5b052b271a0512150 0 7 (62116941193960) box30328_27_gram223 box30328_27_gram224
private theorem box30328_27_gram222_checked : box30328_27_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram218_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram222_run box30328_27_gram222_left_eq box30328_27_gram222_right_eq box30328_27_gram223_checked box30328_27_gram224_checked

def box30328_27_gram218 : Tree 12 := .split 22 0xa6b0a172a0726072b052b07172a072b571a5a051a1b071b0b2a0b0a5a072b052a05172b5a1b571b5b2a5ba75 0 5 (152481891742644) box30328_27_gram219 box30328_27_gram222
private theorem box30328_27_gram218_checked : box30328_27_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram217_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram218_run box30328_27_gram218_left_eq box30328_27_gram218_right_eq box30328_27_gram219_checked box30328_27_gram222_checked

private def box30328_27_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram217_right.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a0726072b052b271b071a051a1b071b072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a0b0a7a072b052a05172a0712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_27_gram225_run0 : Option (Grid 12) := box30328_27_gram225_run0Rows.map Grid.ofRows
private theorem box30328_27_gram225_run0_eq : (box30328_27_gram217_right.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a0726072b052b271b071a051a1b071b072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a0b0a7a072b052a05172a0712072b5a1b5b2a571a5ba75)) = box30328_27_gram225_run0 := by decide +kernel

private def box30328_27_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram225_run0.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a072))).map Grid.toRows)
private def box30328_27_gram225_run32 : Option (Grid 12) := box30328_27_gram225_run32Rows.map Grid.ofRows
private theorem box30328_27_gram225_run32_eq : (box30328_27_gram225_run0.bind (run row30328Orientation.signs 32 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a072)) = box30328_27_gram225_run32 := by decide +kernel

private def box30328_27_gram225_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram225_run32.bind (run row30328Orientation.signs 20 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b0))).map Grid.toRows)
private def box30328_27_gram225_run64 : Option (Grid 12) := box30328_27_gram225_run64Rows.map Grid.ofRows
private theorem box30328_27_gram225_run64_eq : (box30328_27_gram225_run32.bind (run row30328Orientation.signs 20 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b0)) = box30328_27_gram225_run64 := by decide +kernel

private theorem box30328_27_gram225_run : box30328_27_gram217_right.bind (run row30328Orientation.signs 84 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a0726072b052b271b071a051a1b071b072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a0b0a7a072b052a05172a0712072b5a1b5b2a571a5ba75) = box30328_27_gram225_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a0726072b052b271b071a051a1b071b072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a0b0a7a072b052a05172a0712072b5a1b5b2a571a5ba75 box30328_27_gram225_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a072 box30328_27_gram225_run32_eq (box30328_27_gram225_run64_eq))

def box30328_27_gram225 : Tree 12 := .close 84 0x918498729172873297a032a08730813082b680b692768273865397a290a26572a372637286b176b072a032a0a2703170531053b781b731b792a68765a6726572a3726072b05286b1b071a051a6b076b065b0a1b071b0b3a0b2a072a032a0ba70b370a3706172a0726072b052b271b071a051a1b071b072a0a270b170217072b571a5a072b052b271b071a051a1b071b072a0b0a7a072b052a05172a0712072b5a1b5b2a571a5ba75
private theorem box30328_27_gram225_checked : box30328_27_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram217_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram225_run (by decide +kernel)

def box30328_27_gram217 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram218 box30328_27_gram225
private theorem box30328_27_gram217_checked : box30328_27_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram215_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram217_run box30328_27_gram217_left_eq box30328_27_gram217_right_eq box30328_27_gram218_checked box30328_27_gram225_checked

def box30328_27_gram215 : Tree 12 := .split 6 0xa0b56152b052a05140512150 0 7 (50821322375375) box30328_27_gram216 box30328_27_gram217
theorem box30328_27_gram215_checked : box30328_27_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram215_run box30328_27_gram215_left_eq box30328_27_gram215_right_eq box30328_27_gram216_checked box30328_27_gram217_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
