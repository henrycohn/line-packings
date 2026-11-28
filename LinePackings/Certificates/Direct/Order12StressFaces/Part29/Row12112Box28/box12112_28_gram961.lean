module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram960_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_28_gram961_run0 : Option (Grid 12) := box12112_28_gram961_run0Rows.map Grid.ofRows
private theorem box12112_28_gram961_run0_eq : (box12112_28_gram960_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_28_gram961_run0 := by decide +kernel

private theorem box12112_28_gram961_run : box12112_28_gram960_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_28_gram961_run0 :=
  box12112_28_gram961_run0_eq

private def box12112_28_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram961_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram961_left : Option (Grid 12) := box12112_28_gram961_leftRows.map Grid.ofRows
private theorem box12112_28_gram961_left_eq : splitChild? row12112Orientation.signs box12112_28_gram961_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram961_left := by decide +kernel

private def box12112_28_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram961_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram961_right : Option (Grid 12) := box12112_28_gram961_rightRows.map Grid.ofRows
private theorem box12112_28_gram961_right_eq : splitChild? row12112Orientation.signs box12112_28_gram961_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram961_right := by decide +kernel

private theorem box12112_28_gram962_run : box12112_28_gram961_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram961_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram961_left

private def box12112_28_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram961_left 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram962_left : Option (Grid 12) := box12112_28_gram962_leftRows.map Grid.ofRows
private theorem box12112_28_gram962_left_eq : splitChild? row12112Orientation.signs box12112_28_gram961_left 0 0 2 3 (76339006400543) false = box12112_28_gram962_left := by decide +kernel

private def box12112_28_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram961_left 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram962_right : Option (Grid 12) := box12112_28_gram962_rightRows.map Grid.ofRows
private theorem box12112_28_gram962_right_eq : splitChild? row12112Orientation.signs box12112_28_gram961_left 0 0 2 3 (76339006400543) true = box12112_28_gram962_right := by decide +kernel

private def box12112_28_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram962_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_28_gram963_run0 : Option (Grid 12) := box12112_28_gram963_run0Rows.map Grid.ofRows
private theorem box12112_28_gram963_run0_eq : (box12112_28_gram962_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_28_gram963_run0 := by decide +kernel

private theorem box12112_28_gram963_run : box12112_28_gram962_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_28_gram963_run0 :=
  box12112_28_gram963_run0_eq

private def box12112_28_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram963_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram963_left : Option (Grid 12) := box12112_28_gram963_leftRows.map Grid.ofRows
private theorem box12112_28_gram963_left_eq : splitChild? row12112Orientation.signs box12112_28_gram963_run0 0 0 3 6 (32717475763326) false = box12112_28_gram963_left := by decide +kernel

private def box12112_28_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram963_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram963_right : Option (Grid 12) := box12112_28_gram963_rightRows.map Grid.ofRows
private theorem box12112_28_gram963_right_eq : splitChild? row12112Orientation.signs box12112_28_gram963_run0 0 0 3 6 (32717475763326) true = box12112_28_gram963_right := by decide +kernel

private def box12112_28_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram963_left.bind (run row12112Orientation.signs 2 0x72637683))).map Grid.toRows)
private def box12112_28_gram964_run0 : Option (Grid 12) := box12112_28_gram964_run0Rows.map Grid.ofRows
private theorem box12112_28_gram964_run0_eq : (box12112_28_gram963_left.bind (run row12112Orientation.signs 2 0x72637683)) = box12112_28_gram964_run0 := by decide +kernel

private theorem box12112_28_gram964_run : box12112_28_gram963_left.bind (run row12112Orientation.signs 2 0x72637683) = box12112_28_gram964_run0 :=
  box12112_28_gram964_run0_eq

private def box12112_28_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram964_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram964_left : Option (Grid 12) := box12112_28_gram964_leftRows.map Grid.ofRows
private theorem box12112_28_gram964_left_eq : splitChild? row12112Orientation.signs box12112_28_gram964_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram964_left := by decide +kernel

private def box12112_28_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram964_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram964_right : Option (Grid 12) := box12112_28_gram964_rightRows.map Grid.ofRows
private theorem box12112_28_gram964_right_eq : splitChild? row12112Orientation.signs box12112_28_gram964_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram964_right := by decide +kernel

private def box12112_28_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram964_left.bind (run row12112Orientation.signs 7 0x7683865281526532513272835382))).map Grid.toRows)
private def box12112_28_gram965_run0 : Option (Grid 12) := box12112_28_gram965_run0Rows.map Grid.ofRows
private theorem box12112_28_gram965_run0_eq : (box12112_28_gram964_left.bind (run row12112Orientation.signs 7 0x7683865281526532513272835382)) = box12112_28_gram965_run0 := by decide +kernel

private theorem box12112_28_gram965_run : box12112_28_gram964_left.bind (run row12112Orientation.signs 7 0x7683865281526532513272835382) = box12112_28_gram965_run0 :=
  box12112_28_gram965_run0_eq

private def box12112_28_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram965_run0 0 0 2 3 (68412232376904) false).map Grid.toRows)
private def box12112_28_gram965_left : Option (Grid 12) := box12112_28_gram965_leftRows.map Grid.ofRows
private theorem box12112_28_gram965_left_eq : splitChild? row12112Orientation.signs box12112_28_gram965_run0 0 0 2 3 (68412232376904) false = box12112_28_gram965_left := by decide +kernel

private def box12112_28_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram965_run0 0 0 2 3 (68412232376904) true).map Grid.toRows)
private def box12112_28_gram965_right : Option (Grid 12) := box12112_28_gram965_rightRows.map Grid.ofRows
private theorem box12112_28_gram965_right_eq : splitChild? row12112Orientation.signs box12112_28_gram965_run0 0 0 2 3 (68412232376904) true = box12112_28_gram965_right := by decide +kernel

private def box12112_28_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram965_left.bind (run row12112Orientation.signs 15 0x619491846483845343818461546153829182518286326532813261322130))).map Grid.toRows)
private def box12112_28_gram966_run0 : Option (Grid 12) := box12112_28_gram966_run0Rows.map Grid.ofRows
private theorem box12112_28_gram966_run0_eq : (box12112_28_gram965_left.bind (run row12112Orientation.signs 15 0x619491846483845343818461546153829182518286326532813261322130)) = box12112_28_gram966_run0 := by decide +kernel

private theorem box12112_28_gram966_run : box12112_28_gram965_left.bind (run row12112Orientation.signs 15 0x619491846483845343818461546153829182518286326532813261322130) = box12112_28_gram966_run0 :=
  box12112_28_gram966_run0_eq

def box12112_28_gram966 : Tree 12 := .close 15 0x619491846483845343818461546153829182518286326532813261322130
private theorem box12112_28_gram966_checked : box12112_28_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram965_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram966_run (by decide +kernel)

private def box12112_28_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram965_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563b372b172b263b3726532813271325132b276a19476837283918372638163538293628632813292712130))).map Grid.toRows)
private def box12112_28_gram967_run0 : Option (Grid 12) := box12112_28_gram967_run0Rows.map Grid.ofRows
private theorem box12112_28_gram967_run0_eq : (box12112_28_gram965_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563b372b172b263b3726532813271325132b276a19476837283918372638163538293628632813292712130)) = box12112_28_gram967_run0 := by decide +kernel

private theorem box12112_28_gram967_run : box12112_28_gram965_right.bind (run row12112Orientation.signs 25 0x825151bab1a5b563b372b172b263b3726532813271325132b276a19476837283918372638163538293628632813292712130) = box12112_28_gram967_run0 :=
  box12112_28_gram967_run0_eq

def box12112_28_gram967 : Tree 12 := .close 25 0x825151bab1a5b563b372b172b263b3726532813271325132b276a19476837283918372638163538293628632813292712130
private theorem box12112_28_gram967_checked : box12112_28_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram965_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram967_run (by decide +kernel)

def box12112_28_gram965 : Tree 12 := .split 7 0x7683865281526532513272835382 2 3 (68412232376904) box12112_28_gram966 box12112_28_gram967
private theorem box12112_28_gram965_checked : box12112_28_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram964_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram965_run box12112_28_gram965_left_eq box12112_28_gram965_right_eq box12112_28_gram966_checked box12112_28_gram967_checked

private def box12112_28_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram964_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b432648142818431432143104210b387408140318465b873b863b26343b2b37265324251549695865386b2635182b372653281325132b276428576837283538281628632))).map Grid.toRows)
private def box12112_28_gram968_run0 : Option (Grid 12) := box12112_28_gram968_run0Rows.map Grid.ofRows
private theorem box12112_28_gram968_run0_eq : (box12112_28_gram964_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b432648142818431432143104210b387408140318465b873b863b26343b2b37265324251549695865386b2635182b372653281325132b276428576837283538281628632)) = box12112_28_gram968_run0 := by decide +kernel

private def box12112_28_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram968_run0.bind (run row12112Orientation.signs 5 0x42b3426343b2b4326481))).map Grid.toRows)
private def box12112_28_gram968_run32 : Option (Grid 12) := box12112_28_gram968_run32Rows.map Grid.ofRows
private theorem box12112_28_gram968_run32_eq : (box12112_28_gram968_run0.bind (run row12112Orientation.signs 5 0x42b3426343b2b4326481)) = box12112_28_gram968_run32 := by decide +kernel

private theorem box12112_28_gram968_run : box12112_28_gram964_right.bind (run row12112Orientation.signs 37 0x42b3426343b2b432648142818431432143104210b387408140318465b873b863b26343b2b37265324251549695865386b2635182b372653281325132b276428576837283538281628632) = box12112_28_gram968_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x42b3426343b2b432648142818431432143104210b387408140318465b873b863b26343b2b37265324251549695865386b2635182b372653281325132b276428576837283538281628632 box12112_28_gram968_run0_eq (box12112_28_gram968_run32_eq)

def box12112_28_gram968 : Tree 12 := .close 37 0x42b3426343b2b432648142818431432143104210b387408140318465b873b863b26343b2b37265324251549695865386b2635182b372653281325132b276428576837283538281628632
private theorem box12112_28_gram968_checked : box12112_28_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram964_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram968_run (by decide +kernel)

def box12112_28_gram964 : Tree 12 := .split 2 0x72637683 2 8 (-107688636678230) box12112_28_gram965 box12112_28_gram968
private theorem box12112_28_gram964_checked : box12112_28_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram963_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram964_run box12112_28_gram964_left_eq box12112_28_gram964_right_eq box12112_28_gram965_checked box12112_28_gram968_checked

private def box12112_28_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram963_right.bind (run row12112Orientation.signs 9 0x916393629271726376838652653261326032))).map Grid.toRows)
private def box12112_28_gram969_run0 : Option (Grid 12) := box12112_28_gram969_run0Rows.map Grid.ofRows
private theorem box12112_28_gram969_run0_eq : (box12112_28_gram963_right.bind (run row12112Orientation.signs 9 0x916393629271726376838652653261326032)) = box12112_28_gram969_run0 := by decide +kernel

private theorem box12112_28_gram969_run : box12112_28_gram963_right.bind (run row12112Orientation.signs 9 0x916393629271726376838652653261326032) = box12112_28_gram969_run0 :=
  box12112_28_gram969_run0_eq

private def box12112_28_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram969_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram969_left : Option (Grid 12) := box12112_28_gram969_leftRows.map Grid.ofRows
private theorem box12112_28_gram969_left_eq : splitChild? row12112Orientation.signs box12112_28_gram969_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram969_left := by decide +kernel

private def box12112_28_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram969_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram969_right : Option (Grid 12) := box12112_28_gram969_rightRows.map Grid.ofRows
private theorem box12112_28_gram969_right_eq : splitChild? row12112Orientation.signs box12112_28_gram969_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram969_right := by decide +kernel

private def box12112_28_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram969_left.bind (run row12112Orientation.signs 6 0x728575638152653251325382))).map Grid.toRows)
private def box12112_28_gram970_run0 : Option (Grid 12) := box12112_28_gram970_run0Rows.map Grid.ofRows
private theorem box12112_28_gram970_run0_eq : (box12112_28_gram969_left.bind (run row12112Orientation.signs 6 0x728575638152653251325382)) = box12112_28_gram970_run0 := by decide +kernel

private theorem box12112_28_gram970_run : box12112_28_gram969_left.bind (run row12112Orientation.signs 6 0x728575638152653251325382) = box12112_28_gram970_run0 :=
  box12112_28_gram970_run0_eq

private def box12112_28_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram970_run0 0 0 2 3 (68412232376904) false).map Grid.toRows)
private def box12112_28_gram970_left : Option (Grid 12) := box12112_28_gram970_leftRows.map Grid.ofRows
private theorem box12112_28_gram970_left_eq : splitChild? row12112Orientation.signs box12112_28_gram970_run0 0 0 2 3 (68412232376904) false = box12112_28_gram970_left := by decide +kernel

private def box12112_28_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram970_run0 0 0 2 3 (68412232376904) true).map Grid.toRows)
private def box12112_28_gram970_right : Option (Grid 12) := box12112_28_gram970_rightRows.map Grid.ofRows
private theorem box12112_28_gram970_right_eq : splitChild? row12112Orientation.signs box12112_28_gram970_run0 0 0 2 3 (68412232376904) true = box12112_28_gram970_right := by decide +kernel

private def box12112_28_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram970_left.bind (run row12112Orientation.signs 12 0x619491848461645154969586863265328132613251322130))).map Grid.toRows)
private def box12112_28_gram971_run0 : Option (Grid 12) := box12112_28_gram971_run0Rows.map Grid.ofRows
private theorem box12112_28_gram971_run0_eq : (box12112_28_gram970_left.bind (run row12112Orientation.signs 12 0x619491848461645154969586863265328132613251322130)) = box12112_28_gram971_run0 := by decide +kernel

private theorem box12112_28_gram971_run : box12112_28_gram970_left.bind (run row12112Orientation.signs 12 0x619491848461645154969586863265328132613251322130) = box12112_28_gram971_run0 :=
  box12112_28_gram971_run0_eq

def box12112_28_gram971 : Tree 12 := .close 12 0x619491848461645154969586863265328132613251322130
private theorem box12112_28_gram971_checked : box12112_28_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram970_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram971_run (by decide +kernel)

private def box12112_28_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram970_right.bind (run row12112Orientation.signs 24 0x5283532151bab1a5b563b372b172b2635182b3726532813271325132a19472839183b263538293628152813292712130))).map Grid.toRows)
private def box12112_28_gram972_run0 : Option (Grid 12) := box12112_28_gram972_run0Rows.map Grid.ofRows
private theorem box12112_28_gram972_run0_eq : (box12112_28_gram970_right.bind (run row12112Orientation.signs 24 0x5283532151bab1a5b563b372b172b2635182b3726532813271325132a19472839183b263538293628152813292712130)) = box12112_28_gram972_run0 := by decide +kernel

private theorem box12112_28_gram972_run : box12112_28_gram970_right.bind (run row12112Orientation.signs 24 0x5283532151bab1a5b563b372b172b2635182b3726532813271325132a19472839183b263538293628152813292712130) = box12112_28_gram972_run0 :=
  box12112_28_gram972_run0_eq

def box12112_28_gram972 : Tree 12 := .close 24 0x5283532151bab1a5b563b372b172b2635182b3726532813271325132a19472839183b263538293628152813292712130
private theorem box12112_28_gram972_checked : box12112_28_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram970_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram972_run (by decide +kernel)

def box12112_28_gram970 : Tree 12 := .split 6 0x728575638152653251325382 2 3 (68412232376904) box12112_28_gram971 box12112_28_gram972
private theorem box12112_28_gram970_checked : box12112_28_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram969_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram970_run box12112_28_gram970_left_eq box12112_28_gram970_right_eq box12112_28_gram971_checked box12112_28_gram972_checked

private def box12112_28_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram969_right.bind (run row12112Orientation.signs 32 0xb241b421b45054964296b563b263b06360825082b372b1326481408154616451549695868465b26365328132513253869286b376768372838163806365828632))).map Grid.toRows)
private def box12112_28_gram973_run0 : Option (Grid 12) := box12112_28_gram973_run0Rows.map Grid.ofRows
private theorem box12112_28_gram973_run0_eq : (box12112_28_gram969_right.bind (run row12112Orientation.signs 32 0xb241b421b45054964296b563b263b06360825082b372b1326481408154616451549695868465b26365328132513253869286b376768372838163806365828632)) = box12112_28_gram973_run0 := by decide +kernel

private theorem box12112_28_gram973_run : box12112_28_gram969_right.bind (run row12112Orientation.signs 32 0xb241b421b45054964296b563b263b06360825082b372b1326481408154616451549695868465b26365328132513253869286b376768372838163806365828632) = box12112_28_gram973_run0 :=
  box12112_28_gram973_run0_eq

def box12112_28_gram973 : Tree 12 := .close 32 0xb241b421b45054964296b563b263b06360825082b372b1326481408154616451549695868465b26365328132513253869286b376768372838163806365828632
private theorem box12112_28_gram973_checked : box12112_28_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram969_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram973_run (by decide +kernel)

def box12112_28_gram969 : Tree 12 := .split 9 0x916393629271726376838652653261326032 2 8 (-107688636678230) box12112_28_gram970 box12112_28_gram973
private theorem box12112_28_gram969_checked : box12112_28_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram963_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram969_run box12112_28_gram969_left_eq box12112_28_gram969_right_eq box12112_28_gram970_checked box12112_28_gram973_checked

def box12112_28_gram963 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (32717475763326) box12112_28_gram964 box12112_28_gram969
private theorem box12112_28_gram963_checked : box12112_28_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram962_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram963_run box12112_28_gram963_left_eq box12112_28_gram963_right_eq box12112_28_gram964_checked box12112_28_gram969_checked

private def box12112_28_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram962_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130))).map Grid.toRows)
private def box12112_28_gram974_run0 : Option (Grid 12) := box12112_28_gram974_run0Rows.map Grid.ofRows
private theorem box12112_28_gram974_run0_eq : (box12112_28_gram962_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130)) = box12112_28_gram974_run0 := by decide +kernel

private theorem box12112_28_gram974_run : box12112_28_gram962_right.bind (run row12112Orientation.signs 7 0x9271752172834253513272302130) = box12112_28_gram974_run0 :=
  box12112_28_gram974_run0_eq

private def box12112_28_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram974_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram974_left : Option (Grid 12) := box12112_28_gram974_leftRows.map Grid.ofRows
private theorem box12112_28_gram974_left_eq : splitChild? row12112Orientation.signs box12112_28_gram974_run0 0 0 3 6 (32717475763326) false = box12112_28_gram974_left := by decide +kernel

private def box12112_28_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram974_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram974_right : Option (Grid 12) := box12112_28_gram974_rightRows.map Grid.ofRows
private theorem box12112_28_gram974_right_eq : splitChild? row12112Orientation.signs box12112_28_gram974_run0 0 0 3 6 (32717475763326) true = box12112_28_gram974_right := by decide +kernel

private def box12112_28_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram974_left.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_28_gram975_run0 : Option (Grid 12) := box12112_28_gram975_run0Rows.map Grid.ofRows
private theorem box12112_28_gram975_run0_eq : (box12112_28_gram974_left.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_28_gram975_run0 := by decide +kernel

private theorem box12112_28_gram975_run : box12112_28_gram974_left.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_28_gram975_run0 :=
  box12112_28_gram975_run0_eq

private def box12112_28_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram975_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram975_left : Option (Grid 12) := box12112_28_gram975_leftRows.map Grid.ofRows
private theorem box12112_28_gram975_left_eq : splitChild? row12112Orientation.signs box12112_28_gram975_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram975_left := by decide +kernel

private def box12112_28_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram975_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram975_right : Option (Grid 12) := box12112_28_gram975_rightRows.map Grid.ofRows
private theorem box12112_28_gram975_right_eq : splitChild? row12112Orientation.signs box12112_28_gram975_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram975_right := by decide +kernel

private def box12112_28_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram975_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_28_gram976_run0 : Option (Grid 12) := box12112_28_gram976_run0Rows.map Grid.ofRows
private theorem box12112_28_gram976_run0_eq : (box12112_28_gram975_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_28_gram976_run0 := by decide +kernel

private theorem box12112_28_gram976_run : box12112_28_gram975_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_28_gram976_run0 :=
  box12112_28_gram976_run0_eq

private def box12112_28_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram976_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram976_left : Option (Grid 12) := box12112_28_gram976_leftRows.map Grid.ofRows
private theorem box12112_28_gram976_left_eq : splitChild? row12112Orientation.signs box12112_28_gram976_run0 0 0 2 3 (84265780424182) false = box12112_28_gram976_left := by decide +kernel

private def box12112_28_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram976_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram976_right : Option (Grid 12) := box12112_28_gram976_rightRows.map Grid.ofRows
private theorem box12112_28_gram976_right_eq : splitChild? row12112Orientation.signs box12112_28_gram976_run0 0 0 2 3 (84265780424182) true = box12112_28_gram976_right := by decide +kernel

private def box12112_28_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram976_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130))).map Grid.toRows)
private def box12112_28_gram977_run0 : Option (Grid 12) := box12112_28_gram977_run0Rows.map Grid.ofRows
private theorem box12112_28_gram977_run0_eq : (box12112_28_gram976_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130)) = box12112_28_gram977_run0 := by decide +kernel

private theorem box12112_28_gram977_run : box12112_28_gram976_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391936292717285728391839362815281326132513292712130) = box12112_28_gram977_run0 :=
  box12112_28_gram977_run0_eq

def box12112_28_gram977 : Tree 12 := .close 18 0x619464304031432142104391936292717285728391839362815281326132513292712130
private theorem box12112_28_gram977_checked : box12112_28_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram976_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram977_run (by decide +kernel)

private def box12112_28_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram976_right.bind (run row12112Orientation.signs 17 0x81968193918386929362927192867285752186907283906286328132613260322130))).map Grid.toRows)
private def box12112_28_gram978_run0 : Option (Grid 12) := box12112_28_gram978_run0Rows.map Grid.ofRows
private theorem box12112_28_gram978_run0_eq : (box12112_28_gram976_right.bind (run row12112Orientation.signs 17 0x81968193918386929362927192867285752186907283906286328132613260322130)) = box12112_28_gram978_run0 := by decide +kernel

private theorem box12112_28_gram978_run : box12112_28_gram976_right.bind (run row12112Orientation.signs 17 0x81968193918386929362927192867285752186907283906286328132613260322130) = box12112_28_gram978_run0 :=
  box12112_28_gram978_run0_eq

def box12112_28_gram978 : Tree 12 := .close 17 0x81968193918386929362927192867285752186907283906286328132613260322130
private theorem box12112_28_gram978_checked : box12112_28_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram976_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram978_run (by decide +kernel)

def box12112_28_gram976 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (84265780424182) box12112_28_gram977 box12112_28_gram978
private theorem box12112_28_gram976_checked : box12112_28_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram975_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram976_run box12112_28_gram976_left_eq box12112_28_gram976_right_eq box12112_28_gram977_checked box12112_28_gram978_checked

private def box12112_28_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram975_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_28_gram979_run0 : Option (Grid 12) := box12112_28_gram979_run0Rows.map Grid.ofRows
private theorem box12112_28_gram979_run0_eq : (box12112_28_gram975_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_28_gram979_run0 := by decide +kernel

private theorem box12112_28_gram979_run : box12112_28_gram975_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_28_gram979_run0 :=
  box12112_28_gram979_run0_eq

private def box12112_28_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram979_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram979_left : Option (Grid 12) := box12112_28_gram979_leftRows.map Grid.ofRows
private theorem box12112_28_gram979_left_eq : splitChild? row12112Orientation.signs box12112_28_gram979_run0 0 0 2 3 (84265780424182) false = box12112_28_gram979_left := by decide +kernel

private def box12112_28_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram979_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram979_right : Option (Grid 12) := box12112_28_gram979_rightRows.map Grid.ofRows
private theorem box12112_28_gram979_right_eq : splitChild? row12112Orientation.signs box12112_28_gram979_run0 0 0 2 3 (84265780424182) true = box12112_28_gram979_right := by decide +kernel

private def box12112_28_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram979_left.bind (run row12112Orientation.signs 32 0x214343b2b482b37284524352b83242b15461425151bab1a5b563b263b372b1725496b2639582b37292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130))).map Grid.toRows)
private def box12112_28_gram980_run0 : Option (Grid 12) := box12112_28_gram980_run0Rows.map Grid.ofRows
private theorem box12112_28_gram980_run0_eq : (box12112_28_gram979_left.bind (run row12112Orientation.signs 32 0x214343b2b482b37284524352b83242b15461425151bab1a5b563b263b372b1725496b2639582b37292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130)) = box12112_28_gram980_run0 := by decide +kernel

private def box12112_28_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram980_run0.bind (run row12112Orientation.signs 9 0x214343b2b482b37284524352b83242b15461))).map Grid.toRows)
private def box12112_28_gram980_run32 : Option (Grid 12) := box12112_28_gram980_run32Rows.map Grid.ofRows
private theorem box12112_28_gram980_run32_eq : (box12112_28_gram980_run0.bind (run row12112Orientation.signs 9 0x214343b2b482b37284524352b83242b15461)) = box12112_28_gram980_run32 := by decide +kernel

private theorem box12112_28_gram980_run : box12112_28_gram979_left.bind (run row12112Orientation.signs 41 0x214343b2b482b37284524352b83242b15461425151bab1a5b563b263b372b1725496b2639582b37292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130) = box12112_28_gram980_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x214343b2b482b37284524352b83242b15461425151bab1a5b563b263b372b1725496b2639582b37292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130 box12112_28_gram980_run0_eq (box12112_28_gram980_run32_eq)

def box12112_28_gram980 : Tree 12 := .close 41 0x214343b2b482b37284524352b83242b15461425151bab1a5b563b263b372b1725496b2639582b37292715461b2635182b372653281327132a19472839183b263b16353829362815281326132513292712130
private theorem box12112_28_gram980_checked : box12112_28_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram979_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram980_run (by decide +kernel)

private def box12112_28_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram979_right.bind (run row12112Orientation.signs 14 0x90717063b16276329271425172839183863281326132513260322130))).map Grid.toRows)
private def box12112_28_gram981_run0 : Option (Grid 12) := box12112_28_gram981_run0Rows.map Grid.ofRows
private theorem box12112_28_gram981_run0_eq : (box12112_28_gram979_right.bind (run row12112Orientation.signs 14 0x90717063b16276329271425172839183863281326132513260322130)) = box12112_28_gram981_run0 := by decide +kernel

private theorem box12112_28_gram981_run : box12112_28_gram979_right.bind (run row12112Orientation.signs 14 0x90717063b16276329271425172839183863281326132513260322130) = box12112_28_gram981_run0 :=
  box12112_28_gram981_run0_eq

private def box12112_28_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram981_run0 0 0 3 6 (26836568162469) false).map Grid.toRows)
private def box12112_28_gram981_left : Option (Grid 12) := box12112_28_gram981_leftRows.map Grid.ofRows
private theorem box12112_28_gram981_left_eq : splitChild? row12112Orientation.signs box12112_28_gram981_run0 0 0 3 6 (26836568162469) false = box12112_28_gram981_left := by decide +kernel

private def box12112_28_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram981_run0 0 0 3 6 (26836568162469) true).map Grid.toRows)
private def box12112_28_gram981_right : Option (Grid 12) := box12112_28_gram981_rightRows.map Grid.ofRows
private theorem box12112_28_gram981_right_eq : splitChild? row12112Orientation.signs box12112_28_gram981_run0 0 0 3 6 (26836568162469) true = box12112_28_gram981_right := by decide +kernel

private def box12112_28_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram981_left.bind (run row12112Orientation.signs 32 0xb241b4214210b1a4a194b463b2634063b372b172b4326432403143214210b263b3724391403172839183b2637263936243919271b376768371838163863286909071918370639362906276326032))).map Grid.toRows)
private def box12112_28_gram982_run0 : Option (Grid 12) := box12112_28_gram982_run0Rows.map Grid.ofRows
private theorem box12112_28_gram982_run0_eq : (box12112_28_gram981_left.bind (run row12112Orientation.signs 32 0xb241b4214210b1a4a194b463b2634063b372b172b4326432403143214210b263b3724391403172839183b2637263936243919271b376768371838163863286909071918370639362906276326032)) = box12112_28_gram982_run0 := by decide +kernel

private def box12112_28_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram982_run0.bind (run row12112Orientation.signs 7 0xb241b4214210b1a4a194b463b263))).map Grid.toRows)
private def box12112_28_gram982_run32 : Option (Grid 12) := box12112_28_gram982_run32Rows.map Grid.ofRows
private theorem box12112_28_gram982_run32_eq : (box12112_28_gram982_run0.bind (run row12112Orientation.signs 7 0xb241b4214210b1a4a194b463b263)) = box12112_28_gram982_run32 := by decide +kernel

private theorem box12112_28_gram982_run : box12112_28_gram981_left.bind (run row12112Orientation.signs 39 0xb241b4214210b1a4a194b463b2634063b372b172b4326432403143214210b263b3724391403172839183b2637263936243919271b376768371838163863286909071918370639362906276326032) = box12112_28_gram982_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b4214210b1a4a194b463b2634063b372b172b4326432403143214210b263b3724391403172839183b2637263936243919271b376768371838163863286909071918370639362906276326032 box12112_28_gram982_run0_eq (box12112_28_gram982_run32_eq)

def box12112_28_gram982 : Tree 12 := .close 39 0xb241b4214210b1a4a194b463b2634063b372b172b4326432403143214210b263b3724391403172839183b2637263936243919271b376768371838163863286909071918370639362906276326032
private theorem box12112_28_gram982_checked : box12112_28_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram981_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram982_run (by decide +kernel)

private def box12112_28_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram981_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b3424281843143216430423042107283b263726340638132403143214210b376768381638632439140318690918381638063936243919271907186909183718381637063907186907683918370639362906261326032))).map Grid.toRows)
private def box12112_28_gram983_run0 : Option (Grid 12) := box12112_28_gram983_run0Rows.map Grid.ofRows
private theorem box12112_28_gram983_run0_eq : (box12112_28_gram981_right.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b3424281843143216430423042107283b263726340638132403143214210b376768381638632439140318690918381638063936243919271907186909183718381637063907186907683918370639362906261326032)) = box12112_28_gram983_run0 := by decide +kernel

private def box12112_28_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram983_run0.bind (run row12112Orientation.signs 15 0x42b3b2634263b372b3424281843143216430423042107283b26372634063))).map Grid.toRows)
private def box12112_28_gram983_run32 : Option (Grid 12) := box12112_28_gram983_run32Rows.map Grid.ofRows
private theorem box12112_28_gram983_run32_eq : (box12112_28_gram983_run0.bind (run row12112Orientation.signs 15 0x42b3b2634263b372b3424281843143216430423042107283b26372634063)) = box12112_28_gram983_run32 := by decide +kernel

private theorem box12112_28_gram983_run : box12112_28_gram981_right.bind (run row12112Orientation.signs 47 0x42b3b2634263b372b3424281843143216430423042107283b263726340638132403143214210b376768381638632439140318690918381638063936243919271907186909183718381637063907186907683918370639362906261326032) = box12112_28_gram983_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x42b3b2634263b372b3424281843143216430423042107283b263726340638132403143214210b376768381638632439140318690918381638063936243919271907186909183718381637063907186907683918370639362906261326032 box12112_28_gram983_run0_eq (box12112_28_gram983_run32_eq)

def box12112_28_gram983 : Tree 12 := .close 47 0x42b3b2634263b372b3424281843143216430423042107283b263726340638132403143214210b376768381638632439140318690918381638063936243919271907186909183718381637063907186907683918370639362906261326032
private theorem box12112_28_gram983_checked : box12112_28_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram981_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram983_run (by decide +kernel)

def box12112_28_gram981 : Tree 12 := .split 14 0x90717063b16276329271425172839183863281326132513260322130 3 6 (26836568162469) box12112_28_gram982 box12112_28_gram983
private theorem box12112_28_gram981_checked : box12112_28_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram979_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram981_run box12112_28_gram981_left_eq box12112_28_gram981_right_eq box12112_28_gram982_checked box12112_28_gram983_checked

def box12112_28_gram979 : Tree 12 := .split 1 0x7285 2 3 (84265780424182) box12112_28_gram980 box12112_28_gram981
private theorem box12112_28_gram979_checked : box12112_28_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram975_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram979_run box12112_28_gram979_left_eq box12112_28_gram979_right_eq box12112_28_gram980_checked box12112_28_gram981_checked

def box12112_28_gram975 : Tree 12 := .split 4 0x8673936290626032 2 8 (-107688636678230) box12112_28_gram976 box12112_28_gram979
private theorem box12112_28_gram975_checked : box12112_28_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram974_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram975_run box12112_28_gram975_left_eq box12112_28_gram975_right_eq box12112_28_gram976_checked box12112_28_gram979_checked

private def box12112_28_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram974_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_28_gram984_run0 : Option (Grid 12) := box12112_28_gram984_run0Rows.map Grid.ofRows
private theorem box12112_28_gram984_run0_eq : (box12112_28_gram974_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_28_gram984_run0 := by decide +kernel

private theorem box12112_28_gram984_run : box12112_28_gram974_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_28_gram984_run0 :=
  box12112_28_gram984_run0_eq

private def box12112_28_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram984_run0 0 0 2 8 (-107688636678230) false).map Grid.toRows)
private def box12112_28_gram984_left : Option (Grid 12) := box12112_28_gram984_leftRows.map Grid.ofRows
private theorem box12112_28_gram984_left_eq : splitChild? row12112Orientation.signs box12112_28_gram984_run0 0 0 2 8 (-107688636678230) false = box12112_28_gram984_left := by decide +kernel

private def box12112_28_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram984_run0 0 0 2 8 (-107688636678230) true).map Grid.toRows)
private def box12112_28_gram984_right : Option (Grid 12) := box12112_28_gram984_rightRows.map Grid.ofRows
private theorem box12112_28_gram984_right_eq : splitChild? row12112Orientation.signs box12112_28_gram984_run0 0 0 2 8 (-107688636678230) true = box12112_28_gram984_right := by decide +kernel

private def box12112_28_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram984_left.bind (run row12112Orientation.signs 3 0x728391838132))).map Grid.toRows)
private def box12112_28_gram985_run0 : Option (Grid 12) := box12112_28_gram985_run0Rows.map Grid.ofRows
private theorem box12112_28_gram985_run0_eq : (box12112_28_gram984_left.bind (run row12112Orientation.signs 3 0x728391838132)) = box12112_28_gram985_run0 := by decide +kernel

private theorem box12112_28_gram985_run : box12112_28_gram984_left.bind (run row12112Orientation.signs 3 0x728391838132) = box12112_28_gram985_run0 :=
  box12112_28_gram985_run0_eq

private def box12112_28_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram985_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram985_left : Option (Grid 12) := box12112_28_gram985_leftRows.map Grid.ofRows
private theorem box12112_28_gram985_left_eq : splitChild? row12112Orientation.signs box12112_28_gram985_run0 0 0 2 3 (84265780424182) false = box12112_28_gram985_left := by decide +kernel

private def box12112_28_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram985_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram985_right : Option (Grid 12) := box12112_28_gram985_rightRows.map Grid.ofRows
private theorem box12112_28_gram985_right_eq : splitChild? row12112Orientation.signs box12112_28_gram985_run0 0 0 2 3 (84265780424182) true = box12112_28_gram985_right := by decide +kernel

private def box12112_28_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram985_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_28_gram986_run0 : Option (Grid 12) := box12112_28_gram986_run0Rows.map Grid.ofRows
private theorem box12112_28_gram986_run0_eq : (box12112_28_gram985_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130)) = box12112_28_gram986_run0 := by decide +kernel

private theorem box12112_28_gram986_run : box12112_28_gram985_left.bind (run row12112Orientation.signs 15 0x619464304031432143914210918393628152813261325132603292712130) = box12112_28_gram986_run0 :=
  box12112_28_gram986_run0_eq

def box12112_28_gram986 : Tree 12 := .close 15 0x619464304031432143914210918393628152813261325132603292712130
private theorem box12112_28_gram986_checked : box12112_28_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram985_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram986_run (by decide +kernel)

private def box12112_28_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram985_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918381326132513260322130))).map Grid.toRows)
private def box12112_28_gram987_run0 : Option (Grid 12) := box12112_28_gram987_run0Rows.map Grid.ofRows
private theorem box12112_28_gram987_run0_eq : (box12112_28_gram985_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918381326132513260322130)) = box12112_28_gram987_run0 := by decide +kernel

private theorem box12112_28_gram987_run : box12112_28_gram985_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142514210918381326132513260322130) = box12112_28_gram987_run0 :=
  box12112_28_gram987_run0_eq

def box12112_28_gram987 : Tree 12 := .close 13 0x6194643040314321439142514210918381326132513260322130
private theorem box12112_28_gram987_checked : box12112_28_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram985_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram987_run (by decide +kernel)

def box12112_28_gram985 : Tree 12 := .split 3 0x728391838132 2 3 (84265780424182) box12112_28_gram986 box12112_28_gram987
private theorem box12112_28_gram985_checked : box12112_28_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram984_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram985_run box12112_28_gram985_left_eq box12112_28_gram985_right_eq box12112_28_gram986_checked box12112_28_gram987_checked

private theorem box12112_28_gram988_run : box12112_28_gram984_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram984_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram984_right

private def box12112_28_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram984_right 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram988_left : Option (Grid 12) := box12112_28_gram988_leftRows.map Grid.ofRows
private theorem box12112_28_gram988_left_eq : splitChild? row12112Orientation.signs box12112_28_gram984_right 0 0 2 3 (84265780424182) false = box12112_28_gram988_left := by decide +kernel

private def box12112_28_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram984_right 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram988_right : Option (Grid 12) := box12112_28_gram988_rightRows.map Grid.ofRows
private theorem box12112_28_gram988_right_eq : splitChild? row12112Orientation.signs box12112_28_gram984_right 0 0 2 3 (84265780424182) true = box12112_28_gram988_right := by decide +kernel

private def box12112_28_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram988_left.bind (run row12112Orientation.signs 22 0x4281846186418431432142854381546142515496958651828632653281325382865281526532613251322130))).map Grid.toRows)
private def box12112_28_gram989_run0 : Option (Grid 12) := box12112_28_gram989_run0Rows.map Grid.ofRows
private theorem box12112_28_gram989_run0_eq : (box12112_28_gram988_left.bind (run row12112Orientation.signs 22 0x4281846186418431432142854381546142515496958651828632653281325382865281526532613251322130)) = box12112_28_gram989_run0 := by decide +kernel

private theorem box12112_28_gram989_run : box12112_28_gram988_left.bind (run row12112Orientation.signs 22 0x4281846186418431432142854381546142515496958651828632653281325382865281526532613251322130) = box12112_28_gram989_run0 :=
  box12112_28_gram989_run0_eq

def box12112_28_gram989 : Tree 12 := .close 22 0x4281846186418431432142854381546142515496958651828632653281325382865281526532613251322130
private theorem box12112_28_gram989_checked : box12112_28_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram988_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram989_run (by decide +kernel)

private def box12112_28_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram988_right.bind (run row12112Orientation.signs 7 0x9271425172838652813251322130))).map Grid.toRows)
private def box12112_28_gram990_run0 : Option (Grid 12) := box12112_28_gram990_run0Rows.map Grid.ofRows
private theorem box12112_28_gram990_run0_eq : (box12112_28_gram988_right.bind (run row12112Orientation.signs 7 0x9271425172838652813251322130)) = box12112_28_gram990_run0 := by decide +kernel

private theorem box12112_28_gram990_run : box12112_28_gram988_right.bind (run row12112Orientation.signs 7 0x9271425172838652813251322130) = box12112_28_gram990_run0 :=
  box12112_28_gram990_run0_eq

private def box12112_28_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram990_run0 0 0 3 6 (38598383364183) false).map Grid.toRows)
private def box12112_28_gram990_left : Option (Grid 12) := box12112_28_gram990_leftRows.map Grid.ofRows
private theorem box12112_28_gram990_left_eq : splitChild? row12112Orientation.signs box12112_28_gram990_run0 0 0 3 6 (38598383364183) false = box12112_28_gram990_left := by decide +kernel

private def box12112_28_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram990_run0 0 0 3 6 (38598383364183) true).map Grid.toRows)
private def box12112_28_gram990_right : Option (Grid 12) := box12112_28_gram990_rightRows.map Grid.ofRows
private theorem box12112_28_gram990_right_eq : splitChild? row12112Orientation.signs box12112_28_gram990_run0 0 0 3 6 (38598383364183) true = box12112_28_gram990_right := by decide +kernel

private def box12112_28_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram990_left.bind (run row12112Orientation.signs 26 0x61946430403143214391918381638690421090717183816386907063936290719261768391837063936290628632763261326032))).map Grid.toRows)
private def box12112_28_gram991_run0 : Option (Grid 12) := box12112_28_gram991_run0Rows.map Grid.ofRows
private theorem box12112_28_gram991_run0_eq : (box12112_28_gram990_left.bind (run row12112Orientation.signs 26 0x61946430403143214391918381638690421090717183816386907063936290719261768391837063936290628632763261326032)) = box12112_28_gram991_run0 := by decide +kernel

private theorem box12112_28_gram991_run : box12112_28_gram990_left.bind (run row12112Orientation.signs 26 0x61946430403143214391918381638690421090717183816386907063936290719261768391837063936290628632763261326032) = box12112_28_gram991_run0 :=
  box12112_28_gram991_run0_eq

def box12112_28_gram991 : Tree 12 := .close 26 0x61946430403143214391918381638690421090717183816386907063936290719261768391837063936290628632763261326032
private theorem box12112_28_gram991_checked : box12112_28_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram990_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram991_run (by decide +kernel)

private def box12112_28_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram990_right.bind (run row12112Orientation.signs 13 0x4210439186909362907192619183706393629062763261326032))).map Grid.toRows)
private def box12112_28_gram992_run0 : Option (Grid 12) := box12112_28_gram992_run0Rows.map Grid.ofRows
private theorem box12112_28_gram992_run0_eq : (box12112_28_gram990_right.bind (run row12112Orientation.signs 13 0x4210439186909362907192619183706393629062763261326032)) = box12112_28_gram992_run0 := by decide +kernel

private theorem box12112_28_gram992_run : box12112_28_gram990_right.bind (run row12112Orientation.signs 13 0x4210439186909362907192619183706393629062763261326032) = box12112_28_gram992_run0 :=
  box12112_28_gram992_run0_eq

private def box12112_28_gram992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram992_run0 0 0 2 8 (-102052188505407) false).map Grid.toRows)
private def box12112_28_gram992_left : Option (Grid 12) := box12112_28_gram992_leftRows.map Grid.ofRows
private theorem box12112_28_gram992_left_eq : splitChild? row12112Orientation.signs box12112_28_gram992_run0 0 0 2 8 (-102052188505407) false = box12112_28_gram992_left := by decide +kernel

private def box12112_28_gram992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram992_run0 0 0 2 8 (-102052188505407) true).map Grid.toRows)
private def box12112_28_gram992_right : Option (Grid 12) := box12112_28_gram992_rightRows.map Grid.ofRows
private theorem box12112_28_gram992_right_eq : splitChild? row12112Orientation.signs box12112_28_gram992_run0 0 0 2 8 (-102052188505407) true = box12112_28_gram992_right := by decide +kernel

private def box12112_28_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram992_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_28_gram993_run0 : Option (Grid 12) := box12112_28_gram993_run0Rows.map Grid.ofRows
private theorem box12112_28_gram993_run0_eq : (box12112_28_gram992_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_28_gram993_run0 := by decide +kernel

private theorem box12112_28_gram993_run : box12112_28_gram992_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_28_gram993_run0 :=
  box12112_28_gram993_run0_eq

def box12112_28_gram993 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_28_gram993_checked : box12112_28_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram992_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram993_run (by decide +kernel)

private def box12112_28_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram992_right.bind (run row12112Orientation.signs 8 0x61946481648081638063845353828632))).map Grid.toRows)
private def box12112_28_gram994_run0 : Option (Grid 12) := box12112_28_gram994_run0Rows.map Grid.ofRows
private theorem box12112_28_gram994_run0_eq : (box12112_28_gram992_right.bind (run row12112Orientation.signs 8 0x61946481648081638063845353828632)) = box12112_28_gram994_run0 := by decide +kernel

private theorem box12112_28_gram994_run : box12112_28_gram992_right.bind (run row12112Orientation.signs 8 0x61946481648081638063845353828632) = box12112_28_gram994_run0 :=
  box12112_28_gram994_run0_eq

def box12112_28_gram994 : Tree 12 := .close 8 0x61946481648081638063845353828632
private theorem box12112_28_gram994_checked : box12112_28_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram992_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram994_run (by decide +kernel)

def box12112_28_gram992 : Tree 12 := .split 13 0x4210439186909362907192619183706393629062763261326032 2 8 (-102052188505407) box12112_28_gram993 box12112_28_gram994
private theorem box12112_28_gram992_checked : box12112_28_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram990_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram992_run box12112_28_gram992_left_eq box12112_28_gram992_right_eq box12112_28_gram993_checked box12112_28_gram994_checked

def box12112_28_gram990 : Tree 12 := .split 7 0x9271425172838652813251322130 3 6 (38598383364183) box12112_28_gram991 box12112_28_gram992
private theorem box12112_28_gram990_checked : box12112_28_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram988_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram990_run box12112_28_gram990_left_eq box12112_28_gram990_right_eq box12112_28_gram991_checked box12112_28_gram992_checked

def box12112_28_gram988 : Tree 12 := .split 0 0x0 2 3 (84265780424182) box12112_28_gram989 box12112_28_gram990
private theorem box12112_28_gram988_checked : box12112_28_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram984_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram988_run box12112_28_gram988_left_eq box12112_28_gram988_right_eq box12112_28_gram989_checked box12112_28_gram990_checked

def box12112_28_gram984 : Tree 12 := .split 1 0x9362 2 8 (-107688636678230) box12112_28_gram985 box12112_28_gram988
private theorem box12112_28_gram984_checked : box12112_28_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram974_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram984_run box12112_28_gram984_left_eq box12112_28_gram984_right_eq box12112_28_gram985_checked box12112_28_gram988_checked

def box12112_28_gram974 : Tree 12 := .split 7 0x9271752172834253513272302130 3 6 (32717475763326) box12112_28_gram975 box12112_28_gram984
private theorem box12112_28_gram974_checked : box12112_28_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram962_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram974_run box12112_28_gram974_left_eq box12112_28_gram974_right_eq box12112_28_gram975_checked box12112_28_gram984_checked

def box12112_28_gram962 : Tree 12 := .split 0 0x0 2 3 (76339006400543) box12112_28_gram963 box12112_28_gram974
private theorem box12112_28_gram962_checked : box12112_28_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram961_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram962_run box12112_28_gram962_left_eq box12112_28_gram962_right_eq box12112_28_gram963_checked box12112_28_gram974_checked

private def box12112_28_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram961_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram995_run0 : Option (Grid 12) := box12112_28_gram995_run0Rows.map Grid.ofRows
private theorem box12112_28_gram995_run0_eq : (box12112_28_gram961_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram995_run0 := by decide +kernel

private theorem box12112_28_gram995_run : box12112_28_gram961_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram995_run0 :=
  box12112_28_gram995_run0_eq

private def box12112_28_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram995_run0 0 0 2 3 (76339006400543) false).map Grid.toRows)
private def box12112_28_gram995_left : Option (Grid 12) := box12112_28_gram995_leftRows.map Grid.ofRows
private theorem box12112_28_gram995_left_eq : splitChild? row12112Orientation.signs box12112_28_gram995_run0 0 0 2 3 (76339006400543) false = box12112_28_gram995_left := by decide +kernel

private def box12112_28_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram995_run0 0 0 2 3 (76339006400543) true).map Grid.toRows)
private def box12112_28_gram995_right : Option (Grid 12) := box12112_28_gram995_rightRows.map Grid.ofRows
private theorem box12112_28_gram995_right_eq : splitChild? row12112Orientation.signs box12112_28_gram995_run0 0 0 2 3 (76339006400543) true = box12112_28_gram995_right := by decide +kernel

private def box12112_28_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram995_left.bind (run row12112Orientation.signs 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130))).map Grid.toRows)
private def box12112_28_gram996_run0 : Option (Grid 12) := box12112_28_gram996_run0Rows.map Grid.ofRows
private theorem box12112_28_gram996_run0_eq : (box12112_28_gram995_left.bind (run row12112Orientation.signs 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130)) = box12112_28_gram996_run0 := by decide +kernel

private theorem box12112_28_gram996_run : box12112_28_gram995_left.bind (run row12112Orientation.signs 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130) = box12112_28_gram996_run0 :=
  box12112_28_gram996_run0_eq

def box12112_28_gram996 : Tree 12 := .close 21 0x814242818461425121305496958632865186846581636582638261828632865265328132613251322130
private theorem box12112_28_gram996_checked : box12112_28_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram995_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram996_run (by decide +kernel)

private def box12112_28_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram995_right.bind (run row12112Orientation.signs 3 0x421086522130))).map Grid.toRows)
private def box12112_28_gram997_run0 : Option (Grid 12) := box12112_28_gram997_run0Rows.map Grid.ofRows
private theorem box12112_28_gram997_run0_eq : (box12112_28_gram995_right.bind (run row12112Orientation.signs 3 0x421086522130)) = box12112_28_gram997_run0 := by decide +kernel

private theorem box12112_28_gram997_run : box12112_28_gram995_right.bind (run row12112Orientation.signs 3 0x421086522130) = box12112_28_gram997_run0 :=
  box12112_28_gram997_run0_eq

private def box12112_28_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram997_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram997_left : Option (Grid 12) := box12112_28_gram997_leftRows.map Grid.ofRows
private theorem box12112_28_gram997_left_eq : splitChild? row12112Orientation.signs box12112_28_gram997_run0 0 0 3 6 (32717475763326) false = box12112_28_gram997_left := by decide +kernel

private def box12112_28_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram997_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram997_right : Option (Grid 12) := box12112_28_gram997_rightRows.map Grid.ofRows
private theorem box12112_28_gram997_right_eq : splitChild? row12112Orientation.signs box12112_28_gram997_run0 0 0 3 6 (32717475763326) true = box12112_28_gram997_right := by decide +kernel

private theorem box12112_28_gram998_run : box12112_28_gram997_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram997_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram997_left

private def box12112_28_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram997_left 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram998_left : Option (Grid 12) := box12112_28_gram998_leftRows.map Grid.ofRows
private theorem box12112_28_gram998_left_eq : splitChild? row12112Orientation.signs box12112_28_gram997_left 0 0 2 8 (-85142843986939) false = box12112_28_gram998_left := by decide +kernel

private def box12112_28_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram997_left 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram998_right : Option (Grid 12) := box12112_28_gram998_rightRows.map Grid.ofRows
private theorem box12112_28_gram998_right_eq : splitChild? row12112Orientation.signs box12112_28_gram997_left 0 0 2 8 (-85142843986939) true = box12112_28_gram998_right := by decide +kernel

private theorem box12112_28_gram999_run : box12112_28_gram998_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram998_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram998_left

private def box12112_28_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram998_left 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram999_left : Option (Grid 12) := box12112_28_gram999_leftRows.map Grid.ofRows
private theorem box12112_28_gram999_left_eq : splitChild? row12112Orientation.signs box12112_28_gram998_left 0 0 2 3 (84265780424182) false = box12112_28_gram999_left := by decide +kernel

private def box12112_28_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram998_left 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram999_right : Option (Grid 12) := box12112_28_gram999_rightRows.map Grid.ofRows
private theorem box12112_28_gram999_right_eq : splitChild? row12112Orientation.signs box12112_28_gram998_left 0 0 2 3 (84265780424182) true = box12112_28_gram999_right := by decide +kernel

private def box12112_28_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram999_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846565825182863265328132613251322130))).map Grid.toRows)
private def box12112_28_gram1000_run0 : Option (Grid 12) := box12112_28_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1000_run0_eq : (box12112_28_gram999_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846565825182863265328132613251322130)) = box12112_28_gram1000_run0 := by decide +kernel

private theorem box12112_28_gram1000_run : box12112_28_gram999_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846565825182863265328132613251322130) = box12112_28_gram1000_run0 :=
  box12112_28_gram1000_run0_eq

def box12112_28_gram1000 : Tree 12 := .close 17 0x54324381428184615461425154969586846565825182863265328132613251322130
private theorem box12112_28_gram1000_checked : box12112_28_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram999_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1000_run (by decide +kernel)

private def box12112_28_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram999_right.bind (run row12112Orientation.signs 19 0x5432438142818461425184314321431042105496958665825182863265328132613240212130))).map Grid.toRows)
private def box12112_28_gram1001_run0 : Option (Grid 12) := box12112_28_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1001_run0_eq : (box12112_28_gram999_right.bind (run row12112Orientation.signs 19 0x5432438142818461425184314321431042105496958665825182863265328132613240212130)) = box12112_28_gram1001_run0 := by decide +kernel

private theorem box12112_28_gram1001_run : box12112_28_gram999_right.bind (run row12112Orientation.signs 19 0x5432438142818461425184314321431042105496958665825182863265328132613240212130) = box12112_28_gram1001_run0 :=
  box12112_28_gram1001_run0_eq

def box12112_28_gram1001 : Tree 12 := .close 19 0x5432438142818461425184314321431042105496958665825182863265328132613240212130
private theorem box12112_28_gram1001_checked : box12112_28_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram999_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1001_run (by decide +kernel)

def box12112_28_gram999 : Tree 12 := .split 0 0x0 2 3 (84265780424182) box12112_28_gram1000 box12112_28_gram1001
private theorem box12112_28_gram999_checked : box12112_28_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram998_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram999_run box12112_28_gram999_left_eq box12112_28_gram999_right_eq box12112_28_gram1000_checked box12112_28_gram1001_checked

private def box12112_28_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram998_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132))).map Grid.toRows)
private def box12112_28_gram1002_run0 : Option (Grid 12) := box12112_28_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1002_run0_eq : (box12112_28_gram998_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132)) = box12112_28_gram1002_run0 := by decide +kernel

private theorem box12112_28_gram1002_run : box12112_28_gram998_right.bind (run row12112Orientation.signs 12 0x814242814251842154969586428584656582518286328132) = box12112_28_gram1002_run0 :=
  box12112_28_gram1002_run0_eq

def box12112_28_gram1002 : Tree 12 := .close 12 0x814242814251842154969586428584656582518286328132
private theorem box12112_28_gram1002_checked : box12112_28_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram998_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1002_run (by decide +kernel)

def box12112_28_gram998 : Tree 12 := .split 0 0x0 2 8 (-85142843986939) box12112_28_gram999 box12112_28_gram1002
private theorem box12112_28_gram998_checked : box12112_28_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram997_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram998_run box12112_28_gram998_left_eq box12112_28_gram998_right_eq box12112_28_gram999_checked box12112_28_gram1002_checked

private def box12112_28_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram997_right.bind (run row12112Orientation.signs 3 0xb16361326032))).map Grid.toRows)
private def box12112_28_gram1003_run0 : Option (Grid 12) := box12112_28_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1003_run0_eq : (box12112_28_gram997_right.bind (run row12112Orientation.signs 3 0xb16361326032)) = box12112_28_gram1003_run0 := by decide +kernel

private theorem box12112_28_gram1003_run : box12112_28_gram997_right.bind (run row12112Orientation.signs 3 0xb16361326032) = box12112_28_gram1003_run0 :=
  box12112_28_gram1003_run0_eq

private def box12112_28_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1003_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram1003_left : Option (Grid 12) := box12112_28_gram1003_leftRows.map Grid.ofRows
private theorem box12112_28_gram1003_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1003_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram1003_left := by decide +kernel

private def box12112_28_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1003_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram1003_right : Option (Grid 12) := box12112_28_gram1003_rightRows.map Grid.ofRows
private theorem box12112_28_gram1003_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1003_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram1003_right := by decide +kernel

private def box12112_28_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1003_left.bind (run row12112Orientation.signs 14 0xb263b387b8639286b376768391828632813292718130862072838032))).map Grid.toRows)
private def box12112_28_gram1004_run0 : Option (Grid 12) := box12112_28_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1004_run0_eq : (box12112_28_gram1003_left.bind (run row12112Orientation.signs 14 0xb263b387b8639286b376768391828632813292718130862072838032)) = box12112_28_gram1004_run0 := by decide +kernel

private theorem box12112_28_gram1004_run : box12112_28_gram1003_left.bind (run row12112Orientation.signs 14 0xb263b387b8639286b376768391828632813292718130862072838032) = box12112_28_gram1004_run0 :=
  box12112_28_gram1004_run0_eq

private def box12112_28_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1004_run0 0 0 2 3 (84265780424182) false).map Grid.toRows)
private def box12112_28_gram1004_left : Option (Grid 12) := box12112_28_gram1004_leftRows.map Grid.ofRows
private theorem box12112_28_gram1004_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1004_run0 0 0 2 3 (84265780424182) false = box12112_28_gram1004_left := by decide +kernel

private def box12112_28_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1004_run0 0 0 2 3 (84265780424182) true).map Grid.toRows)
private def box12112_28_gram1004_right : Option (Grid 12) := box12112_28_gram1004_rightRows.map Grid.ofRows
private theorem box12112_28_gram1004_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1004_run0 0 0 2 3 (84265780424182) true = box12112_28_gram1004_right := by decide +kernel

private def box12112_28_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1004_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b5637263816365825382518291628632b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram1005_run0 : Option (Grid 12) := box12112_28_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1005_run0_eq : (box12112_28_gram1004_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b5637263816365825382518291628632b1328132613251322130)) = box12112_28_gram1005_run0 := by decide +kernel

private theorem box12112_28_gram1005_run : box12112_28_gram1004_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a19472837183b5637263816365825382518291628632b1328132613251322130) = box12112_28_gram1005_run0 :=
  box12112_28_gram1005_run0_eq

def box12112_28_gram1005 : Tree 12 := .close 18 0x21b7b1a5a19472837183b5637263816365825382518291628632b1328132613251322130
private theorem box12112_28_gram1005_checked : box12112_28_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1004_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1005_run (by decide +kernel)

private def box12112_28_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1004_right.bind (run row12112Orientation.signs 17 0x54324381428184615461425184314321431054969586658251828132613240212130))).map Grid.toRows)
private def box12112_28_gram1006_run0 : Option (Grid 12) := box12112_28_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1006_run0_eq : (box12112_28_gram1004_right.bind (run row12112Orientation.signs 17 0x54324381428184615461425184314321431054969586658251828132613240212130)) = box12112_28_gram1006_run0 := by decide +kernel

private theorem box12112_28_gram1006_run : box12112_28_gram1004_right.bind (run row12112Orientation.signs 17 0x54324381428184615461425184314321431054969586658251828132613240212130) = box12112_28_gram1006_run0 :=
  box12112_28_gram1006_run0_eq

def box12112_28_gram1006 : Tree 12 := .close 17 0x54324381428184615461425184314321431054969586658251828132613240212130
private theorem box12112_28_gram1006_checked : box12112_28_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1004_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1006_run (by decide +kernel)

def box12112_28_gram1004 : Tree 12 := .split 14 0xb263b387b8639286b376768391828632813292718130862072838032 2 3 (84265780424182) box12112_28_gram1005 box12112_28_gram1006
private theorem box12112_28_gram1004_checked : box12112_28_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1003_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1004_run box12112_28_gram1004_left_eq box12112_28_gram1004_right_eq box12112_28_gram1005_checked box12112_28_gram1006_checked

private def box12112_28_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1003_right.bind (run row12112Orientation.signs 14 0x82418421213042989286328642858465816365826182863281328620))).map Grid.toRows)
private def box12112_28_gram1007_run0 : Option (Grid 12) := box12112_28_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1007_run0_eq : (box12112_28_gram1003_right.bind (run row12112Orientation.signs 14 0x82418421213042989286328642858465816365826182863281328620)) = box12112_28_gram1007_run0 := by decide +kernel

private theorem box12112_28_gram1007_run : box12112_28_gram1003_right.bind (run row12112Orientation.signs 14 0x82418421213042989286328642858465816365826182863281328620) = box12112_28_gram1007_run0 :=
  box12112_28_gram1007_run0_eq

def box12112_28_gram1007 : Tree 12 := .close 14 0x82418421213042989286328642858465816365826182863281328620
private theorem box12112_28_gram1007_checked : box12112_28_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1003_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1007_run (by decide +kernel)

def box12112_28_gram1003 : Tree 12 := .split 3 0xb16361326032 2 8 (-85142843986939) box12112_28_gram1004 box12112_28_gram1007
private theorem box12112_28_gram1003_checked : box12112_28_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram997_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1003_run box12112_28_gram1003_left_eq box12112_28_gram1003_right_eq box12112_28_gram1004_checked box12112_28_gram1007_checked

def box12112_28_gram997 : Tree 12 := .split 3 0x421086522130 3 6 (32717475763326) box12112_28_gram998 box12112_28_gram1003
private theorem box12112_28_gram997_checked : box12112_28_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram995_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram997_run box12112_28_gram997_left_eq box12112_28_gram997_right_eq box12112_28_gram998_checked box12112_28_gram1003_checked

def box12112_28_gram995 : Tree 12 := .split 1 0x4285 2 3 (76339006400543) box12112_28_gram996 box12112_28_gram997
private theorem box12112_28_gram995_checked : box12112_28_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram961_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram995_run box12112_28_gram995_left_eq box12112_28_gram995_right_eq box12112_28_gram996_checked box12112_28_gram997_checked

def box12112_28_gram961 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96415740332584) box12112_28_gram962 box12112_28_gram995
theorem box12112_28_gram961_checked : box12112_28_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram960_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram961_run box12112_28_gram961_left_eq box12112_28_gram961_right_eq box12112_28_gram962_checked box12112_28_gram995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
