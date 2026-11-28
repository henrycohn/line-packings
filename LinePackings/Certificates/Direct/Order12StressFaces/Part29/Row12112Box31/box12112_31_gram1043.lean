module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram1043_run : box12112_31_gram1042_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1042_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1042_left

private def box12112_31_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1042_left 0 0 3 6 (45669403654382) false).map Grid.toRows)
private def box12112_31_gram1043_left : Option (Grid 12) := box12112_31_gram1043_leftRows.map Grid.ofRows
private theorem box12112_31_gram1043_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1042_left 0 0 3 6 (45669403654382) false = box12112_31_gram1043_left := by decide +kernel

private def box12112_31_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1042_left 0 0 3 6 (45669403654382) true).map Grid.toRows)
private def box12112_31_gram1043_right : Option (Grid 12) := box12112_31_gram1043_rightRows.map Grid.ofRows
private theorem box12112_31_gram1043_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1042_left 0 0 3 6 (45669403654382) true = box12112_31_gram1043_right := by decide +kernel

private def box12112_31_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1043_left.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_31_gram1044_run0 : Option (Grid 12) := box12112_31_gram1044_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1044_run0_eq : (box12112_31_gram1043_left.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_31_gram1044_run0 := by decide +kernel

private theorem box12112_31_gram1044_run : box12112_31_gram1043_left.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_31_gram1044_run0 :=
  box12112_31_gram1044_run0_eq

private def box12112_31_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1044_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1044_left : Option (Grid 12) := box12112_31_gram1044_leftRows.map Grid.ofRows
private theorem box12112_31_gram1044_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1044_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1044_left := by decide +kernel

private def box12112_31_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1044_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1044_right : Option (Grid 12) := box12112_31_gram1044_rightRows.map Grid.ofRows
private theorem box12112_31_gram1044_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1044_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1044_right := by decide +kernel

private theorem box12112_31_gram1045_run : box12112_31_gram1044_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1044_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1044_left

private def box12112_31_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1044_left 0 0 2 3 (46176897728570) false).map Grid.toRows)
private def box12112_31_gram1045_left : Option (Grid 12) := box12112_31_gram1045_leftRows.map Grid.ofRows
private theorem box12112_31_gram1045_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1044_left 0 0 2 3 (46176897728570) false = box12112_31_gram1045_left := by decide +kernel

private def box12112_31_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1044_left 0 0 2 3 (46176897728570) true).map Grid.toRows)
private def box12112_31_gram1045_right : Option (Grid 12) := box12112_31_gram1045_rightRows.map Grid.ofRows
private theorem box12112_31_gram1045_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1044_left 0 0 2 3 (46176897728570) true = box12112_31_gram1045_right := by decide +kernel

private def box12112_31_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1045_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_31_gram1046_run0 : Option (Grid 12) := box12112_31_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1046_run0_eq : (box12112_31_gram1045_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_31_gram1046_run0 := by decide +kernel

private theorem box12112_31_gram1046_run : box12112_31_gram1045_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_31_gram1046_run0 :=
  box12112_31_gram1046_run0_eq

def box12112_31_gram1046 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_31_gram1046_checked : box12112_31_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1045_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1046_run (by decide +kernel)

private def box12112_31_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1045_right.bind (run row12112Orientation.signs 32 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b38753868465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b263726381638063516286326532613260322130))).map Grid.toRows)
private def box12112_31_gram1047_run0 : Option (Grid 12) := box12112_31_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1047_run0_eq : (box12112_31_gram1045_right.bind (run row12112Orientation.signs 32 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b38753868465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b263726381638063516286326532613260322130)) = box12112_31_gram1047_run0 := by decide +kernel

private def box12112_31_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1047_run0.bind (run row12112Orientation.signs 29 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b3875386))).map Grid.toRows)
private def box12112_31_gram1047_run32 : Option (Grid 12) := box12112_31_gram1047_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1047_run32_eq : (box12112_31_gram1047_run0.bind (run row12112Orientation.signs 29 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b3875386)) = box12112_31_gram1047_run32 := by decide +kernel

private theorem box12112_31_gram1047_run : box12112_31_gram1045_right.bind (run row12112Orientation.signs 61 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b38753868465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b263726381638063516286326532613260322130) = box12112_31_gram1047_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b38753868465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b263726381638063516286326532613260322130 box12112_31_gram1047_run0_eq (box12112_31_gram1047_run32_eq)

def box12112_31_gram1047 : Tree 12 := .close 61 0xb273b342423143214296b26343b26451425154bab3874296b832b432513264816451425164804310b3875496b563b263b83240814031b38753868465b873b26343b2b372b832653251324251549695865386b263b372b263b372653281325132538692867283b263726381638063516286326532613260322130
private theorem box12112_31_gram1047_checked : box12112_31_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1045_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1047_run (by decide +kernel)

def box12112_31_gram1045 : Tree 12 := .split 0 0x0 2 3 (46176897728570) box12112_31_gram1046 box12112_31_gram1047
private theorem box12112_31_gram1045_checked : box12112_31_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1044_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1045_run box12112_31_gram1045_left_eq box12112_31_gram1045_right_eq box12112_31_gram1046_checked box12112_31_gram1047_checked

private def box12112_31_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1044_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_31_gram1048_run0 : Option (Grid 12) := box12112_31_gram1048_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1048_run0_eq : (box12112_31_gram1044_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_31_gram1048_run0 := by decide +kernel

private theorem box12112_31_gram1048_run : box12112_31_gram1044_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_31_gram1048_run0 :=
  box12112_31_gram1048_run0_eq

def box12112_31_gram1048 : Tree 12 := .close 1 0x8632
private theorem box12112_31_gram1048_checked : box12112_31_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1044_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1048_run (by decide +kernel)

def box12112_31_gram1044 : Tree 12 := .split 3 0x768386526532 2 8 (-97653386698534) box12112_31_gram1045 box12112_31_gram1048
private theorem box12112_31_gram1044_checked : box12112_31_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1043_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1044_run box12112_31_gram1044_left_eq box12112_31_gram1044_right_eq box12112_31_gram1045_checked box12112_31_gram1048_checked

private def box12112_31_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1043_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532))).map Grid.toRows)
private def box12112_31_gram1049_run0 : Option (Grid 12) := box12112_31_gram1049_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1049_run0_eq : (box12112_31_gram1043_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532)) = box12112_31_gram1049_run0 := by decide +kernel

private theorem box12112_31_gram1049_run : box12112_31_gram1043_right.bind (run row12112Orientation.signs 6 0x7285756372637683b2636532) = box12112_31_gram1049_run0 :=
  box12112_31_gram1049_run0_eq

private def box12112_31_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1049_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1049_left : Option (Grid 12) := box12112_31_gram1049_leftRows.map Grid.ofRows
private theorem box12112_31_gram1049_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1049_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1049_left := by decide +kernel

private def box12112_31_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1049_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1049_right : Option (Grid 12) := box12112_31_gram1049_rightRows.map Grid.ofRows
private theorem box12112_31_gram1049_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1049_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1049_right := by decide +kernel

private def box12112_31_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1049_left.bind (run row12112Orientation.signs 29 0xb1949183b9638163936291628632b13261322130b387b986938692863286b863b2636382863286b3b372b832b263b372b130b263b063b3727283))).map Grid.toRows)
private def box12112_31_gram1050_run0 : Option (Grid 12) := box12112_31_gram1050_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1050_run0_eq : (box12112_31_gram1049_left.bind (run row12112Orientation.signs 29 0xb1949183b9638163936291628632b13261322130b387b986938692863286b863b2636382863286b3b372b832b263b372b130b263b063b3727283)) = box12112_31_gram1050_run0 := by decide +kernel

private theorem box12112_31_gram1050_run : box12112_31_gram1049_left.bind (run row12112Orientation.signs 29 0xb1949183b9638163936291628632b13261322130b387b986938692863286b863b2636382863286b3b372b832b263b372b130b263b063b3727283) = box12112_31_gram1050_run0 :=
  box12112_31_gram1050_run0_eq

def box12112_31_gram1050 : Tree 12 := .close 29 0xb1949183b9638163936291628632b13261322130b387b986938692863286b863b2636382863286b3b372b832b263b372b130b263b063b3727283
private theorem box12112_31_gram1050_checked : box12112_31_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1049_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1050_run (by decide +kernel)

private def box12112_31_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1049_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_31_gram1051_run0 : Option (Grid 12) := box12112_31_gram1051_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1051_run0_eq : (box12112_31_gram1049_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_31_gram1051_run0 := by decide +kernel

private theorem box12112_31_gram1051_run : box12112_31_gram1049_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_31_gram1051_run0 :=
  box12112_31_gram1051_run0_eq

def box12112_31_gram1051 : Tree 12 := .close 2 0x86528632
private theorem box12112_31_gram1051_checked : box12112_31_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1049_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1051_run (by decide +kernel)

def box12112_31_gram1049 : Tree 12 := .split 6 0x7285756372637683b2636532 2 8 (-97653386698534) box12112_31_gram1050 box12112_31_gram1051
private theorem box12112_31_gram1049_checked : box12112_31_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1043_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1049_run box12112_31_gram1049_left_eq box12112_31_gram1049_right_eq box12112_31_gram1050_checked box12112_31_gram1051_checked

def box12112_31_gram1043 : Tree 12 := .split 0 0x0 3 6 (45669403654382) box12112_31_gram1044 box12112_31_gram1049
theorem box12112_31_gram1043_checked : box12112_31_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1042_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1043_run box12112_31_gram1043_left_eq box12112_31_gram1043_right_eq box12112_31_gram1044_checked box12112_31_gram1049_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
