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
private def box12112_31_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram747_left.bind (run row12112Orientation.signs 7 0x75637632b1657283516365322130))).map Grid.toRows)
private def box12112_31_gram748_run0 : Option (Grid 12) := box12112_31_gram748_run0Rows.map Grid.ofRows
private theorem box12112_31_gram748_run0_eq : (box12112_31_gram747_left.bind (run row12112Orientation.signs 7 0x75637632b1657283516365322130)) = box12112_31_gram748_run0 := by decide +kernel

private theorem box12112_31_gram748_run : box12112_31_gram747_left.bind (run row12112Orientation.signs 7 0x75637632b1657283516365322130) = box12112_31_gram748_run0 :=
  box12112_31_gram748_run0_eq

private def box12112_31_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram748_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram748_left : Option (Grid 12) := box12112_31_gram748_leftRows.map Grid.ofRows
private theorem box12112_31_gram748_left_eq : splitChild? row12112Orientation.signs box12112_31_gram748_run0 0 0 3 6 (33953014083306) false = box12112_31_gram748_left := by decide +kernel

private def box12112_31_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram748_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram748_right : Option (Grid 12) := box12112_31_gram748_rightRows.map Grid.ofRows
private theorem box12112_31_gram748_right_eq : splitChild? row12112Orientation.signs box12112_31_gram748_run0 0 0 3 6 (33953014083306) true = box12112_31_gram748_right := by decide +kernel

private theorem box12112_31_gram749_run : box12112_31_gram748_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram748_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram748_left

private def box12112_31_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram748_left 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram749_left : Option (Grid 12) := box12112_31_gram749_leftRows.map Grid.ofRows
private theorem box12112_31_gram749_left_eq : splitChild? row12112Orientation.signs box12112_31_gram748_left 0 0 2 8 (-153676122173987) false = box12112_31_gram749_left := by decide +kernel

private def box12112_31_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram748_left 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram749_right : Option (Grid 12) := box12112_31_gram749_rightRows.map Grid.ofRows
private theorem box12112_31_gram749_right_eq : splitChild? row12112Orientation.signs box12112_31_gram748_left 0 0 2 8 (-153676122173987) true = box12112_31_gram749_right := by decide +kernel

private def box12112_31_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram749_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372713272858673b263917276327532713272857532728572835082))).map Grid.toRows)
private def box12112_31_gram750_run0 : Option (Grid 12) := box12112_31_gram750_run0Rows.map Grid.ofRows
private theorem box12112_31_gram750_run0_eq : (box12112_31_gram749_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372713272858673b263917276327532713272857532728572835082)) = box12112_31_gram750_run0 := by decide +kernel

private theorem box12112_31_gram750_run : box12112_31_gram749_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372713272858673b263917276327532713272857532728572835082) = box12112_31_gram750_run0 :=
  box12112_31_gram750_run0_eq

private def box12112_31_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram750_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram750_left : Option (Grid 12) := box12112_31_gram750_leftRows.map Grid.ofRows
private theorem box12112_31_gram750_left_eq : splitChild? row12112Orientation.signs box12112_31_gram750_run0 0 0 2 3 (36331608302049) false = box12112_31_gram750_left := by decide +kernel

private def box12112_31_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram750_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram750_right : Option (Grid 12) := box12112_31_gram750_rightRows.map Grid.ofRows
private theorem box12112_31_gram750_right_eq : splitChild? row12112Orientation.signs box12112_31_gram750_run0 0 0 2 3 (36331608302049) true = box12112_31_gram750_right := by decide +kernel

private def box12112_31_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram750_left.bind (run row12112Orientation.signs 7 0xb37242107283b2635382b3722130))).map Grid.toRows)
private def box12112_31_gram751_run0 : Option (Grid 12) := box12112_31_gram751_run0Rows.map Grid.ofRows
private theorem box12112_31_gram751_run0_eq : (box12112_31_gram750_left.bind (run row12112Orientation.signs 7 0xb37242107283b2635382b3722130)) = box12112_31_gram751_run0 := by decide +kernel

private theorem box12112_31_gram751_run : box12112_31_gram750_left.bind (run row12112Orientation.signs 7 0xb37242107283b2635382b3722130) = box12112_31_gram751_run0 :=
  box12112_31_gram751_run0_eq

private def box12112_31_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram751_run0 0 0 3 6 (28094819297768) false).map Grid.toRows)
private def box12112_31_gram751_left : Option (Grid 12) := box12112_31_gram751_leftRows.map Grid.ofRows
private theorem box12112_31_gram751_left_eq : splitChild? row12112Orientation.signs box12112_31_gram751_run0 0 0 3 6 (28094819297768) false = box12112_31_gram751_left := by decide +kernel

private def box12112_31_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram751_run0 0 0 3 6 (28094819297768) true).map Grid.toRows)
private def box12112_31_gram751_right : Option (Grid 12) := box12112_31_gram751_rightRows.map Grid.ofRows
private theorem box12112_31_gram751_right_eq : splitChild? row12112Orientation.signs box12112_31_gram751_run0 0 0 3 6 (28094819297768) true = box12112_31_gram751_right := by decide +kernel

private def box12112_31_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram751_left.bind (run row12112Orientation.signs 32 0x8196619491749783918374b29362b43292714231431042969274917474b243b2b432743274316431423140314310b26343b2b3724251405154bab432713243104251405154ba928672858673b5637563b2638163516350628632763265326132))).map Grid.toRows)
private def box12112_31_gram752_run0 : Option (Grid 12) := box12112_31_gram752_run0Rows.map Grid.ofRows
private theorem box12112_31_gram752_run0_eq : (box12112_31_gram751_left.bind (run row12112Orientation.signs 32 0x8196619491749783918374b29362b43292714231431042969274917474b243b2b432743274316431423140314310b26343b2b3724251405154bab432713243104251405154ba928672858673b5637563b2638163516350628632763265326132)) = box12112_31_gram752_run0 := by decide +kernel

private def box12112_31_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram752_run0.bind (run row12112Orientation.signs 16 0x8196619491749783918374b29362b43292714231431042969274917474b243b2))).map Grid.toRows)
private def box12112_31_gram752_run32 : Option (Grid 12) := box12112_31_gram752_run32Rows.map Grid.ofRows
private theorem box12112_31_gram752_run32_eq : (box12112_31_gram752_run0.bind (run row12112Orientation.signs 16 0x8196619491749783918374b29362b43292714231431042969274917474b243b2)) = box12112_31_gram752_run32 := by decide +kernel

private theorem box12112_31_gram752_run : box12112_31_gram751_left.bind (run row12112Orientation.signs 48 0x8196619491749783918374b29362b43292714231431042969274917474b243b2b432743274316431423140314310b26343b2b3724251405154bab432713243104251405154ba928672858673b5637563b2638163516350628632763265326132) = box12112_31_gram752_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x8196619491749783918374b29362b43292714231431042969274917474b243b2b432743274316431423140314310b26343b2b3724251405154bab432713243104251405154ba928672858673b5637563b2638163516350628632763265326132 box12112_31_gram752_run0_eq (box12112_31_gram752_run32_eq)

def box12112_31_gram752 : Tree 12 := .close 48 0x8196619491749783918374b29362b43292714231431042969274917474b243b2b432743274316431423140314310b26343b2b3724251405154bab432713243104251405154ba928672858673b5637563b2638163516350628632763265326132
private theorem box12112_31_gram752_checked : box12112_31_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram751_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram752_run (by decide +kernel)

private def box12112_31_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram751_right.bind (run row12112Orientation.signs 32 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673b563b2637063b37291727632b432713242514051431054bab563b263b372405154ba928672858673b5637563b263816351638062506286327632653261326032))).map Grid.toRows)
private def box12112_31_gram753_run0 : Option (Grid 12) := box12112_31_gram753_run0Rows.map Grid.ofRows
private theorem box12112_31_gram753_run0_eq : (box12112_31_gram751_right.bind (run row12112Orientation.signs 32 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673b563b2637063b37291727632b432713242514051431054bab563b263b372405154ba928672858673b5637563b263816351638062506286327632653261326032)) = box12112_31_gram753_run0 := by decide +kernel

private def box12112_31_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram753_run0.bind (run row12112Orientation.signs 32 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673))).map Grid.toRows)
private def box12112_31_gram753_run32 : Option (Grid 12) := box12112_31_gram753_run32Rows.map Grid.ofRows
private theorem box12112_31_gram753_run32_eq : (box12112_31_gram753_run0.bind (run row12112Orientation.signs 32 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673)) = box12112_31_gram753_run32 := by decide +kernel

private def box12112_31_gram753_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram753_run32.bind (run row12112Orientation.signs 6 0x619881966194917497837483))).map Grid.toRows)
private def box12112_31_gram753_run64 : Option (Grid 12) := box12112_31_gram753_run64Rows.map Grid.ofRows
private theorem box12112_31_gram753_run64_eq : (box12112_31_gram753_run32.bind (run row12112Orientation.signs 6 0x619881966194917497837483)) = box12112_31_gram753_run64 := by decide +kernel

private theorem box12112_31_gram753_run : box12112_31_gram751_right.bind (run row12112Orientation.signs 70 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673b563b2637063b37291727632b432713242514051431054bab563b263b372405154ba928672858673b5637563b263816351638062506286327632653261326032) = box12112_31_gram753_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673b563b2637063b37291727632b432713242514051431054bab563b263b372405154ba928672858673b5637563b263816351638062506286327632653261326032 box12112_31_gram753_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673 box12112_31_gram753_run32_eq (box12112_31_gram753_run64_eq))

def box12112_31_gram753 : Tree 12 := .close 70 0x619881966194917497837483918374b243b29362b43292714231849043104296927491749074b26374b243b29062b43274327431643142314031431043b2b372b43242514051431054ba8673b563b2637063b37291727632b432713242514051431054bab563b263b372405154ba928672858673b5637563b263816351638062506286327632653261326032
private theorem box12112_31_gram753_checked : box12112_31_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram751_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram753_run (by decide +kernel)

def box12112_31_gram751 : Tree 12 := .split 7 0xb37242107283b2635382b3722130 3 6 (28094819297768) box12112_31_gram752 box12112_31_gram753
private theorem box12112_31_gram751_checked : box12112_31_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram750_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram751_run box12112_31_gram751_left_eq box12112_31_gram751_right_eq box12112_31_gram752_checked box12112_31_gram753_checked

private def box12112_31_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram750_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b372936280625062b832a6326532b132813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram754_run0 : Option (Grid 12) := box12112_31_gram754_run0Rows.map Grid.ofRows
private theorem box12112_31_gram754_run0_eq : (box12112_31_gram750_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b372936280625062b832a6326532b132813261325132603292712130)) = box12112_31_gram754_run0 := by decide +kernel

private theorem box12112_31_gram754_run : box12112_31_gram750_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b372936280625062b832a6326532b132813261325132603292712130) = box12112_31_gram754_run0 :=
  box12112_31_gram754_run0_eq

def box12112_31_gram754 : Tree 12 := .close 32 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b2635163b0635382b372936280625062b832a6326532b132813261325132603292712130
private theorem box12112_31_gram754_checked : box12112_31_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram750_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram754_run (by decide +kernel)

def box12112_31_gram750 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372713272858673b263917276327532713272857532728572835082 2 3 (36331608302049) box12112_31_gram751 box12112_31_gram754
private theorem box12112_31_gram750_checked : box12112_31_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram749_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram750_run box12112_31_gram750_left_eq box12112_31_gram750_right_eq box12112_31_gram751_checked box12112_31_gram754_checked

private def box12112_31_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram749_right.bind (run row12112Orientation.signs 14 0xb263b3727285b263b3727532b263b3727285b2637532728550828652))).map Grid.toRows)
private def box12112_31_gram755_run0 : Option (Grid 12) := box12112_31_gram755_run0Rows.map Grid.ofRows
private theorem box12112_31_gram755_run0_eq : (box12112_31_gram749_right.bind (run row12112Orientation.signs 14 0xb263b3727285b263b3727532b263b3727285b2637532728550828652)) = box12112_31_gram755_run0 := by decide +kernel

private theorem box12112_31_gram755_run : box12112_31_gram749_right.bind (run row12112Orientation.signs 14 0xb263b3727285b263b3727532b263b3727285b2637532728550828652) = box12112_31_gram755_run0 :=
  box12112_31_gram755_run0_eq

private def box12112_31_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram755_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram755_left : Option (Grid 12) := box12112_31_gram755_leftRows.map Grid.ofRows
private theorem box12112_31_gram755_left_eq : splitChild? row12112Orientation.signs box12112_31_gram755_run0 0 0 2 3 (36331608302049) false = box12112_31_gram755_left := by decide +kernel

private def box12112_31_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram755_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram755_right : Option (Grid 12) := box12112_31_gram755_rightRows.map Grid.ofRows
private theorem box12112_31_gram755_right_eq : splitChild? row12112Orientation.signs box12112_31_gram755_run0 0 0 2 3 (36331608302049) true = box12112_31_gram755_right := by decide +kernel

private def box12112_31_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram755_left.bind (run row12112Orientation.signs 32 0xb1a4a132b451a341431054baa186a8b5a3b5b56343b2b372b832a632b532b432b1324251405154bab2635163b372b5326532b43242104297a3b692867283b26381635382b372a632863261322130))).map Grid.toRows)
private def box12112_31_gram756_run0 : Option (Grid 12) := box12112_31_gram756_run0Rows.map Grid.ofRows
private theorem box12112_31_gram756_run0_eq : (box12112_31_gram755_left.bind (run row12112Orientation.signs 32 0xb1a4a132b451a341431054baa186a8b5a3b5b56343b2b372b832a632b532b432b1324251405154bab2635163b372b5326532b43242104297a3b692867283b26381635382b372a632863261322130)) = box12112_31_gram756_run0 := by decide +kernel

private def box12112_31_gram756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram756_run0.bind (run row12112Orientation.signs 7 0xb1a4a132b451a341431054baa186))).map Grid.toRows)
private def box12112_31_gram756_run32 : Option (Grid 12) := box12112_31_gram756_run32Rows.map Grid.ofRows
private theorem box12112_31_gram756_run32_eq : (box12112_31_gram756_run0.bind (run row12112Orientation.signs 7 0xb1a4a132b451a341431054baa186)) = box12112_31_gram756_run32 := by decide +kernel

private theorem box12112_31_gram756_run : box12112_31_gram755_left.bind (run row12112Orientation.signs 39 0xb1a4a132b451a341431054baa186a8b5a3b5b56343b2b372b832a632b532b432b1324251405154bab2635163b372b5326532b43242104297a3b692867283b26381635382b372a632863261322130) = box12112_31_gram756_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a132b451a341431054baa186a8b5a3b5b56343b2b372b832a632b532b432b1324251405154bab2635163b372b5326532b43242104297a3b692867283b26381635382b372a632863261322130 box12112_31_gram756_run0_eq (box12112_31_gram756_run32_eq)

def box12112_31_gram756 : Tree 12 := .close 39 0xb1a4a132b451a341431054baa186a8b5a3b5b56343b2b372b832a632b532b432b1324251405154bab2635163b372b5326532b43242104297a3b692867283b26381635382b372a632863261322130
private theorem box12112_31_gram756_checked : box12112_31_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram755_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram756_run (by decide +kernel)

private def box12112_31_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram755_right.bind (run row12112Orientation.signs 32 0xb832b032b372b263b372b263b372b263b37292719183b263b372936292719183b263b372936271329271a0b67283b06391728652a632653281327132513260322130))).map Grid.toRows)
private def box12112_31_gram757_run0 : Option (Grid 12) := box12112_31_gram757_run0Rows.map Grid.ofRows
private theorem box12112_31_gram757_run0_eq : (box12112_31_gram755_right.bind (run row12112Orientation.signs 32 0xb832b032b372b263b372b263b372b263b37292719183b263b372936292719183b263b372936271329271a0b67283b06391728652a632653281327132513260322130)) = box12112_31_gram757_run0 := by decide +kernel

private def box12112_31_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram757_run0.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_31_gram757_run32 : Option (Grid 12) := box12112_31_gram757_run32Rows.map Grid.ofRows
private theorem box12112_31_gram757_run32_eq : (box12112_31_gram757_run0.bind (run row12112Orientation.signs 1 0xb832)) = box12112_31_gram757_run32 := by decide +kernel

private theorem box12112_31_gram757_run : box12112_31_gram755_right.bind (run row12112Orientation.signs 33 0xb832b032b372b263b372b263b372b263b37292719183b263b372936292719183b263b372936271329271a0b67283b06391728652a632653281327132513260322130) = box12112_31_gram757_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb832b032b372b263b372b263b372b263b37292719183b263b372936292719183b263b372936271329271a0b67283b06391728652a632653281327132513260322130 box12112_31_gram757_run0_eq (box12112_31_gram757_run32_eq)

private def box12112_31_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram757_run32 0 0 3 6 (28094819297768) false).map Grid.toRows)
private def box12112_31_gram757_left : Option (Grid 12) := box12112_31_gram757_leftRows.map Grid.ofRows
private theorem box12112_31_gram757_left_eq : splitChild? row12112Orientation.signs box12112_31_gram757_run32 0 0 3 6 (28094819297768) false = box12112_31_gram757_left := by decide +kernel

private def box12112_31_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram757_run32 0 0 3 6 (28094819297768) true).map Grid.toRows)
private def box12112_31_gram757_right : Option (Grid 12) := box12112_31_gram757_rightRows.map Grid.ofRows
private theorem box12112_31_gram757_right_eq : splitChild? row12112Orientation.signs box12112_31_gram757_run32 0 0 3 6 (28094819297768) true = box12112_31_gram757_right := by decide +kernel

private def box12112_31_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram757_left.bind (run row12112Orientation.signs 32 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263b3729362a152b132a2b19271a150a0b8a8b5b1a5a19497839183b563b263b3729362b132b0329271a150a0b8a8b597839183b563b26393628062506265326032))).map Grid.toRows)
private def box12112_31_gram758_run0 : Option (Grid 12) := box12112_31_gram758_run0Rows.map Grid.ofRows
private theorem box12112_31_gram758_run0_eq : (box12112_31_gram757_left.bind (run row12112Orientation.signs 32 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263b3729362a152b132a2b19271a150a0b8a8b5b1a5a19497839183b563b263b3729362b132b0329271a150a0b8a8b597839183b563b26393628062506265326032)) = box12112_31_gram758_run0 := by decide +kernel

private def box12112_31_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram758_run0.bind (run row12112Orientation.signs 17 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263))).map Grid.toRows)
private def box12112_31_gram758_run32 : Option (Grid 12) := box12112_31_gram758_run32Rows.map Grid.ofRows
private theorem box12112_31_gram758_run32_eq : (box12112_31_gram758_run0.bind (run row12112Orientation.signs 17 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263)) = box12112_31_gram758_run32 := by decide +kernel

private theorem box12112_31_gram758_run : box12112_31_gram757_left.bind (run row12112Orientation.signs 49 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263b3729362a152b132a2b19271a150a0b8a8b5b1a5a19497839183b563b263b3729362b132b0329271a150a0b8a8b597839183b563b26393628062506265326032) = box12112_31_gram758_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263b3729362a152b132a2b19271a150a0b8a8b5b1a5a19497839183b563b263b3729362b132b0329271a150a0b8a8b597839183b563b26393628062506265326032 box12112_31_gram758_run0_eq (box12112_31_gram758_run32_eq)

def box12112_31_gram758 : Tree 12 := .close 49 0x5231532151bab1a5a19491839362a152b132a2b19271b1a5a19497839183b563b263b3729362a152b132a2b19271a150a0b8a8b5b1a5a19497839183b563b263b3729362b132b0329271a150a0b8a8b597839183b563b26393628062506265326032
private theorem box12112_31_gram758_checked : box12112_31_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram757_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram758_run (by decide +kernel)

private def box12112_31_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram757_right.bind (run row12112Orientation.signs 23 0x9362a632b1329271a150a0b8a3b6a28597839183b37293629271a8b59783b563b263816393628062506265326132))).map Grid.toRows)
private def box12112_31_gram759_run0 : Option (Grid 12) := box12112_31_gram759_run0Rows.map Grid.ofRows
private theorem box12112_31_gram759_run0_eq : (box12112_31_gram757_right.bind (run row12112Orientation.signs 23 0x9362a632b1329271a150a0b8a3b6a28597839183b37293629271a8b59783b563b263816393628062506265326132)) = box12112_31_gram759_run0 := by decide +kernel

private theorem box12112_31_gram759_run : box12112_31_gram757_right.bind (run row12112Orientation.signs 23 0x9362a632b1329271a150a0b8a3b6a28597839183b37293629271a8b59783b563b263816393628062506265326132) = box12112_31_gram759_run0 :=
  box12112_31_gram759_run0_eq

private def box12112_31_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram759_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram759_left : Option (Grid 12) := box12112_31_gram759_leftRows.map Grid.ofRows
private theorem box12112_31_gram759_left_eq : splitChild? row12112Orientation.signs box12112_31_gram759_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram759_left := by decide +kernel

private def box12112_31_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram759_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram759_right : Option (Grid 12) := box12112_31_gram759_rightRows.map Grid.ofRows
private theorem box12112_31_gram759_right_eq : splitChild? row12112Orientation.signs box12112_31_gram759_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram759_right := by decide +kernel

private def box12112_31_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram759_left.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183516353828132))).map Grid.toRows)
private def box12112_31_gram760_run0 : Option (Grid 12) := box12112_31_gram760_run0Rows.map Grid.ofRows
private theorem box12112_31_gram760_run0_eq : (box12112_31_gram759_left.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183516353828132)) = box12112_31_gram760_run0 := by decide +kernel

private theorem box12112_31_gram760_run : box12112_31_gram759_left.bind (run row12112Orientation.signs 7 0x51bab1a5a1949183516353828132) = box12112_31_gram760_run0 :=
  box12112_31_gram760_run0_eq

def box12112_31_gram760 : Tree 12 := .close 7 0x51bab1a5a1949183516353828132
private theorem box12112_31_gram760_checked : box12112_31_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram760_run (by decide +kernel)

private def box12112_31_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram759_right.bind (run row12112Orientation.signs 15 0x805151baa186a8b5b1a5a1949183b863b56351635382a182b87286328132))).map Grid.toRows)
private def box12112_31_gram761_run0 : Option (Grid 12) := box12112_31_gram761_run0Rows.map Grid.ofRows
private theorem box12112_31_gram761_run0_eq : (box12112_31_gram759_right.bind (run row12112Orientation.signs 15 0x805151baa186a8b5b1a5a1949183b863b56351635382a182b87286328132)) = box12112_31_gram761_run0 := by decide +kernel

private theorem box12112_31_gram761_run : box12112_31_gram759_right.bind (run row12112Orientation.signs 15 0x805151baa186a8b5b1a5a1949183b863b56351635382a182b87286328132) = box12112_31_gram761_run0 :=
  box12112_31_gram761_run0_eq

def box12112_31_gram761 : Tree 12 := .close 15 0x805151baa186a8b5b1a5a1949183b863b56351635382a182b87286328132
private theorem box12112_31_gram761_checked : box12112_31_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram761_run (by decide +kernel)

def box12112_31_gram759 : Tree 12 := .split 23 0x9362a632b1329271a150a0b8a3b6a28597839183b37293629271a8b59783b563b263816393628062506265326132 2 8 (-148073848626442) box12112_31_gram760 box12112_31_gram761
private theorem box12112_31_gram759_checked : box12112_31_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram757_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram759_run box12112_31_gram759_left_eq box12112_31_gram759_right_eq box12112_31_gram760_checked box12112_31_gram761_checked

def box12112_31_gram757 : Tree 12 := .split 33 0xb832b032b372b263b372b263b372b263b37292719183b263b372936292719183b263b372936271329271a0b67283b06391728652a632653281327132513260322130 3 6 (28094819297768) box12112_31_gram758 box12112_31_gram759
private theorem box12112_31_gram757_checked : box12112_31_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram755_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram757_run box12112_31_gram757_left_eq box12112_31_gram757_right_eq box12112_31_gram758_checked box12112_31_gram759_checked

def box12112_31_gram755 : Tree 12 := .split 14 0xb263b3727285b263b3727532b263b3727285b2637532728550828652 2 3 (36331608302049) box12112_31_gram756 box12112_31_gram757
private theorem box12112_31_gram755_checked : box12112_31_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram749_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram755_run box12112_31_gram755_left_eq box12112_31_gram755_right_eq box12112_31_gram756_checked box12112_31_gram757_checked

def box12112_31_gram749 : Tree 12 := .split 0 0x0 2 8 (-153676122173987) box12112_31_gram750 box12112_31_gram755
private theorem box12112_31_gram749_checked : box12112_31_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram748_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram749_run box12112_31_gram749_left_eq box12112_31_gram749_right_eq box12112_31_gram750_checked box12112_31_gram755_checked

private def box12112_31_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram748_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_31_gram762_run0 : Option (Grid 12) := box12112_31_gram762_run0Rows.map Grid.ofRows
private theorem box12112_31_gram762_run0_eq : (box12112_31_gram748_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_31_gram762_run0 := by decide +kernel

private theorem box12112_31_gram762_run : box12112_31_gram748_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_31_gram762_run0 :=
  box12112_31_gram762_run0_eq

private def box12112_31_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram762_run0 0 0 2 8 (-153676122173987) false).map Grid.toRows)
private def box12112_31_gram762_left : Option (Grid 12) := box12112_31_gram762_leftRows.map Grid.ofRows
private theorem box12112_31_gram762_left_eq : splitChild? row12112Orientation.signs box12112_31_gram762_run0 0 0 2 8 (-153676122173987) false = box12112_31_gram762_left := by decide +kernel

private def box12112_31_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram762_run0 0 0 2 8 (-153676122173987) true).map Grid.toRows)
private def box12112_31_gram762_right : Option (Grid 12) := box12112_31_gram762_rightRows.map Grid.ofRows
private theorem box12112_31_gram762_right_eq : splitChild? row12112Orientation.signs box12112_31_gram762_run0 0 0 2 8 (-153676122173987) true = box12112_31_gram762_right := by decide +kernel

private def box12112_31_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram762_left.bind (run row12112Orientation.signs 15 0xa8b5b263b372b832b563b263b372b263b3727285b2637532728572835082))).map Grid.toRows)
private def box12112_31_gram763_run0 : Option (Grid 12) := box12112_31_gram763_run0Rows.map Grid.ofRows
private theorem box12112_31_gram763_run0_eq : (box12112_31_gram762_left.bind (run row12112Orientation.signs 15 0xa8b5b263b372b832b563b263b372b263b3727285b2637532728572835082)) = box12112_31_gram763_run0 := by decide +kernel

private theorem box12112_31_gram763_run : box12112_31_gram762_left.bind (run row12112Orientation.signs 15 0xa8b5b263b372b832b563b263b372b263b3727285b2637532728572835082) = box12112_31_gram763_run0 :=
  box12112_31_gram763_run0_eq

private def box12112_31_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram763_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram763_left : Option (Grid 12) := box12112_31_gram763_leftRows.map Grid.ofRows
private theorem box12112_31_gram763_left_eq : splitChild? row12112Orientation.signs box12112_31_gram763_run0 0 0 2 3 (36331608302049) false = box12112_31_gram763_left := by decide +kernel

private def box12112_31_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram763_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram763_right : Option (Grid 12) := box12112_31_gram763_rightRows.map Grid.ofRows
private theorem box12112_31_gram763_right_eq : splitChild? row12112Orientation.signs box12112_31_gram763_run0 0 0 2 3 (36331608302049) true = box12112_31_gram763_right := by decide +kernel

private def box12112_31_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram763_left.bind (run row12112Orientation.signs 18 0xb3724310b263b37240514210549672857283b26351635382b37275326532613251322130))).map Grid.toRows)
private def box12112_31_gram764_run0 : Option (Grid 12) := box12112_31_gram764_run0Rows.map Grid.ofRows
private theorem box12112_31_gram764_run0_eq : (box12112_31_gram763_left.bind (run row12112Orientation.signs 18 0xb3724310b263b37240514210549672857283b26351635382b37275326532613251322130)) = box12112_31_gram764_run0 := by decide +kernel

private theorem box12112_31_gram764_run : box12112_31_gram763_left.bind (run row12112Orientation.signs 18 0xb3724310b263b37240514210549672857283b26351635382b37275326532613251322130) = box12112_31_gram764_run0 :=
  box12112_31_gram764_run0_eq

private def box12112_31_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram764_run0 0 0 3 6 (39811208868844) false).map Grid.toRows)
private def box12112_31_gram764_left : Option (Grid 12) := box12112_31_gram764_leftRows.map Grid.ofRows
private theorem box12112_31_gram764_left_eq : splitChild? row12112Orientation.signs box12112_31_gram764_run0 0 0 3 6 (39811208868844) false = box12112_31_gram764_left := by decide +kernel

private def box12112_31_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram764_run0 0 0 3 6 (39811208868844) true).map Grid.toRows)
private def box12112_31_gram764_right : Option (Grid 12) := box12112_31_gram764_rightRows.map Grid.ofRows
private theorem box12112_31_gram764_right_eq : splitChild? row12112Orientation.signs box12112_31_gram764_run0 0 0 3 6 (39811208868844) true = box12112_31_gram764_right := by decide +kernel

private def box12112_31_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram764_left.bind (run row12112Orientation.signs 25 0x51bab1a4a154b563b13254bab372b4324310b263b3724251405154ba7285b432425154bab5637563b2635163763265326132))).map Grid.toRows)
private def box12112_31_gram765_run0 : Option (Grid 12) := box12112_31_gram765_run0Rows.map Grid.ofRows
private theorem box12112_31_gram765_run0_eq : (box12112_31_gram764_left.bind (run row12112Orientation.signs 25 0x51bab1a4a154b563b13254bab372b4324310b263b3724251405154ba7285b432425154bab5637563b2635163763265326132)) = box12112_31_gram765_run0 := by decide +kernel

private theorem box12112_31_gram765_run : box12112_31_gram764_left.bind (run row12112Orientation.signs 25 0x51bab1a4a154b563b13254bab372b4324310b263b3724251405154ba7285b432425154bab5637563b2635163763265326132) = box12112_31_gram765_run0 :=
  box12112_31_gram765_run0_eq

def box12112_31_gram765 : Tree 12 := .close 25 0x51bab1a4a154b563b13254bab372b4324310b263b3724251405154ba7285b432425154bab5637563b2635163763265326132
private theorem box12112_31_gram765_checked : box12112_31_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram765_run (by decide +kernel)

private def box12112_31_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram764_right.bind (run row12112Orientation.signs 31 0x51bab1a4a154b432b132423154ba43b2b372b4324251431054bab563b263b372b4324251405154bab432425154ba7285b5637563b2635163763265326132))).map Grid.toRows)
private def box12112_31_gram766_run0 : Option (Grid 12) := box12112_31_gram766_run0Rows.map Grid.ofRows
private theorem box12112_31_gram766_run0_eq : (box12112_31_gram764_right.bind (run row12112Orientation.signs 31 0x51bab1a4a154b432b132423154ba43b2b372b4324251431054bab563b263b372b4324251405154bab432425154ba7285b5637563b2635163763265326132)) = box12112_31_gram766_run0 := by decide +kernel

private theorem box12112_31_gram766_run : box12112_31_gram764_right.bind (run row12112Orientation.signs 31 0x51bab1a4a154b432b132423154ba43b2b372b4324251431054bab563b263b372b4324251405154bab432425154ba7285b5637563b2635163763265326132) = box12112_31_gram766_run0 :=
  box12112_31_gram766_run0_eq

def box12112_31_gram766 : Tree 12 := .close 31 0x51bab1a4a154b432b132423154ba43b2b372b4324251431054bab563b263b372b4324251405154bab432425154ba7285b5637563b2635163763265326132
private theorem box12112_31_gram766_checked : box12112_31_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram766_run (by decide +kernel)

def box12112_31_gram764 : Tree 12 := .split 18 0xb3724310b263b37240514210549672857283b26351635382b37275326532613251322130 3 6 (39811208868844) box12112_31_gram765 box12112_31_gram766
private theorem box12112_31_gram764_checked : box12112_31_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram763_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram764_run box12112_31_gram764_left_eq box12112_31_gram764_right_eq box12112_31_gram765_checked box12112_31_gram766_checked

private def box12112_31_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram763_right.bind (run row12112Orientation.signs 29 0x51bab1a5a19491839362b1329271a1505120a0b8a8b57285a0857583b563b0635382b37291725062b8326532813271325132b032803260322130))).map Grid.toRows)
private def box12112_31_gram767_run0 : Option (Grid 12) := box12112_31_gram767_run0Rows.map Grid.ofRows
private theorem box12112_31_gram767_run0_eq : (box12112_31_gram763_right.bind (run row12112Orientation.signs 29 0x51bab1a5a19491839362b1329271a1505120a0b8a8b57285a0857583b563b0635382b37291725062b8326532813271325132b032803260322130)) = box12112_31_gram767_run0 := by decide +kernel

private theorem box12112_31_gram767_run : box12112_31_gram763_right.bind (run row12112Orientation.signs 29 0x51bab1a5a19491839362b1329271a1505120a0b8a8b57285a0857583b563b0635382b37291725062b8326532813271325132b032803260322130) = box12112_31_gram767_run0 :=
  box12112_31_gram767_run0_eq

def box12112_31_gram767 : Tree 12 := .close 29 0x51bab1a5a19491839362b1329271a1505120a0b8a8b57285a0857583b563b0635382b37291725062b8326532813271325132b032803260322130
private theorem box12112_31_gram767_checked : box12112_31_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram763_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram767_run (by decide +kernel)

def box12112_31_gram763 : Tree 12 := .split 15 0xa8b5b263b372b832b563b263b372b263b3727285b2637532728572835082 2 3 (36331608302049) box12112_31_gram764 box12112_31_gram767
private theorem box12112_31_gram763_checked : box12112_31_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram762_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram763_run box12112_31_gram763_left_eq box12112_31_gram763_right_eq box12112_31_gram764_checked box12112_31_gram767_checked

private def box12112_31_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram762_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b37275327285b2637532728550828652))).map Grid.toRows)
private def box12112_31_gram768_run0 : Option (Grid 12) := box12112_31_gram768_run0Rows.map Grid.ofRows
private theorem box12112_31_gram768_run0_eq : (box12112_31_gram762_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b37275327285b2637532728550828652)) = box12112_31_gram768_run0 := by decide +kernel

private theorem box12112_31_gram768_run : box12112_31_gram762_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b37275327285b2637532728550828652) = box12112_31_gram768_run0 :=
  box12112_31_gram768_run0_eq

private def box12112_31_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram768_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram768_left : Option (Grid 12) := box12112_31_gram768_leftRows.map Grid.ofRows
private theorem box12112_31_gram768_left_eq : splitChild? row12112Orientation.signs box12112_31_gram768_run0 0 0 2 3 (36331608302049) false = box12112_31_gram768_left := by decide +kernel

private def box12112_31_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram768_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram768_right : Option (Grid 12) := box12112_31_gram768_rightRows.map Grid.ofRows
private theorem box12112_31_gram768_right_eq : splitChild? row12112Orientation.signs box12112_31_gram768_run0 0 0 2 3 (36331608302049) true = box12112_31_gram768_right := by decide +kernel

private def box12112_31_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram768_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b1324251431054baa2b8a186a8b5b873b563b263b372b832a6326532b43281325132405142104297a3b65496958692867283b263816351635382b37286326532613250322130))).map Grid.toRows)
private def box12112_31_gram769_run0 : Option (Grid 12) := box12112_31_gram769_run0Rows.map Grid.ofRows
private theorem box12112_31_gram769_run0_eq : (box12112_31_gram768_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b1324251431054baa2b8a186a8b5b873b563b263b372b832a6326532b43281325132405142104297a3b65496958692867283b263816351635382b37286326532613250322130)) = box12112_31_gram769_run0 := by decide +kernel

private def box12112_31_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram769_run0.bind (run row12112Orientation.signs 12 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b13242514310))).map Grid.toRows)
private def box12112_31_gram769_run32 : Option (Grid 12) := box12112_31_gram769_run32Rows.map Grid.ofRows
private theorem box12112_31_gram769_run32_eq : (box12112_31_gram769_run0.bind (run row12112Orientation.signs 12 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b13242514310)) = box12112_31_gram769_run32 := by decide +kernel

private theorem box12112_31_gram769_run : box12112_31_gram768_left.bind (run row12112Orientation.signs 44 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b1324251431054baa2b8a186a8b5b873b563b263b372b832a6326532b43281325132405142104297a3b65496958692867283b263816351635382b37286326532613250322130) = box12112_31_gram769_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b1324251431054baa2b8a186a8b5b873b563b263b372b832a6326532b43281325132405142104297a3b65496958692867283b263816351635382b37286326532613250322130 box12112_31_gram769_run0_eq (box12112_31_gram769_run32_eq)

def box12112_31_gram769 : Tree 12 := .close 44 0x51baa1b8a186a8b5b1a4a6b2b832b532b432b1324251431054baa2b8a186a8b5b873b563b263b372b832a6326532b43281325132405142104297a3b65496958692867283b263816351635382b37286326532613250322130
private theorem box12112_31_gram769_checked : box12112_31_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram768_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram769_run (by decide +kernel)

private def box12112_31_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram768_right.bind (run row12112Orientation.signs 9 0xb3727132a0b67283b063a632513260322130))).map Grid.toRows)
private def box12112_31_gram770_run0 : Option (Grid 12) := box12112_31_gram770_run0Rows.map Grid.ofRows
private theorem box12112_31_gram770_run0_eq : (box12112_31_gram768_right.bind (run row12112Orientation.signs 9 0xb3727132a0b67283b063a632513260322130)) = box12112_31_gram770_run0 := by decide +kernel

private theorem box12112_31_gram770_run : box12112_31_gram768_right.bind (run row12112Orientation.signs 9 0xb3727132a0b67283b063a632513260322130) = box12112_31_gram770_run0 :=
  box12112_31_gram770_run0_eq

private def box12112_31_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram770_run0 0 0 3 6 (39811208868844) false).map Grid.toRows)
private def box12112_31_gram770_left : Option (Grid 12) := box12112_31_gram770_leftRows.map Grid.ofRows
private theorem box12112_31_gram770_left_eq : splitChild? row12112Orientation.signs box12112_31_gram770_run0 0 0 3 6 (39811208868844) false = box12112_31_gram770_left := by decide +kernel

private def box12112_31_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram770_run0 0 0 3 6 (39811208868844) true).map Grid.toRows)
private def box12112_31_gram770_right : Option (Grid 12) := box12112_31_gram770_rightRows.map Grid.ofRows
private theorem box12112_31_gram770_right_eq : splitChild? row12112Orientation.signs box12112_31_gram770_run0 0 0 3 6 (39811208868844) true = box12112_31_gram770_right := by decide +kernel

private def box12112_31_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram770_left.bind (run row12112Orientation.signs 32 0x9362927197839183936292719783918393629271a150a0b8a8b597839362b832b132b03292719183b563b37293629271b263b372b263b372b26381638062506286528632653261326032))).map Grid.toRows)
private def box12112_31_gram771_run0 : Option (Grid 12) := box12112_31_gram771_run0Rows.map Grid.ofRows
private theorem box12112_31_gram771_run0_eq : (box12112_31_gram770_left.bind (run row12112Orientation.signs 32 0x9362927197839183936292719783918393629271a150a0b8a8b597839362b832b132b03292719183b563b37293629271b263b372b263b372b26381638062506286528632653261326032)) = box12112_31_gram771_run0 := by decide +kernel

private def box12112_31_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram771_run0.bind (run row12112Orientation.signs 5 0x93629271978391839362))).map Grid.toRows)
private def box12112_31_gram771_run32 : Option (Grid 12) := box12112_31_gram771_run32Rows.map Grid.ofRows
private theorem box12112_31_gram771_run32_eq : (box12112_31_gram771_run0.bind (run row12112Orientation.signs 5 0x93629271978391839362)) = box12112_31_gram771_run32 := by decide +kernel

private theorem box12112_31_gram771_run : box12112_31_gram770_left.bind (run row12112Orientation.signs 37 0x9362927197839183936292719783918393629271a150a0b8a8b597839362b832b132b03292719183b563b37293629271b263b372b263b372b26381638062506286528632653261326032) = box12112_31_gram771_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x9362927197839183936292719783918393629271a150a0b8a8b597839362b832b132b03292719183b563b37293629271b263b372b263b372b26381638062506286528632653261326032 box12112_31_gram771_run0_eq (box12112_31_gram771_run32_eq)

private def box12112_31_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram771_run32 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram771_left : Option (Grid 12) := box12112_31_gram771_leftRows.map Grid.ofRows
private theorem box12112_31_gram771_left_eq : splitChild? row12112Orientation.signs box12112_31_gram771_run32 0 0 2 8 (-148073848626442) false = box12112_31_gram771_left := by decide +kernel

private def box12112_31_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram771_run32 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram771_right : Option (Grid 12) := box12112_31_gram771_rightRows.map Grid.ofRows
private theorem box12112_31_gram771_right_eq : splitChild? row12112Orientation.signs box12112_31_gram771_run32 0 0 2 8 (-148073848626442) true = box12112_31_gram771_right := by decide +kernel

private def box12112_31_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram771_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b563516353828132))).map Grid.toRows)
private def box12112_31_gram772_run0 : Option (Grid 12) := box12112_31_gram772_run0Rows.map Grid.ofRows
private theorem box12112_31_gram772_run0_eq : (box12112_31_gram771_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b563516353828132)) = box12112_31_gram772_run0 := by decide +kernel

private theorem box12112_31_gram772_run : box12112_31_gram771_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b563516353828132) = box12112_31_gram772_run0 :=
  box12112_31_gram772_run0_eq

def box12112_31_gram772 : Tree 12 := .close 9 0x805151bab1a5a1949183b563516353828132
private theorem box12112_31_gram772_checked : box12112_31_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram771_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram772_run (by decide +kernel)

private def box12112_31_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram771_right.bind (run row12112Orientation.signs 12 0xb1a5b563b372b172653271325132a1507283516350635382))).map Grid.toRows)
private def box12112_31_gram773_run0 : Option (Grid 12) := box12112_31_gram773_run0Rows.map Grid.ofRows
private theorem box12112_31_gram773_run0_eq : (box12112_31_gram771_right.bind (run row12112Orientation.signs 12 0xb1a5b563b372b172653271325132a1507283516350635382)) = box12112_31_gram773_run0 := by decide +kernel

private theorem box12112_31_gram773_run : box12112_31_gram771_right.bind (run row12112Orientation.signs 12 0xb1a5b563b372b172653271325132a1507283516350635382) = box12112_31_gram773_run0 :=
  box12112_31_gram773_run0_eq

def box12112_31_gram773 : Tree 12 := .close 12 0xb1a5b563b372b172653271325132a1507283516350635382
private theorem box12112_31_gram773_checked : box12112_31_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram771_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram773_run (by decide +kernel)

def box12112_31_gram771 : Tree 12 := .split 37 0x9362927197839183936292719783918393629271a150a0b8a8b597839362b832b132b03292719183b563b37293629271b263b372b263b372b26381638062506286528632653261326032 2 8 (-148073848626442) box12112_31_gram772 box12112_31_gram773
private theorem box12112_31_gram771_checked : box12112_31_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram770_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram771_run box12112_31_gram771_left_eq box12112_31_gram771_right_eq box12112_31_gram772_checked box12112_31_gram773_checked

private def box12112_31_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram770_right.bind (run row12112Orientation.signs 21 0xb132a132a150a0b8a8b5a3b5b563b372b832a3b6b263b372a632b032a3b6a365b2638062506265326132))).map Grid.toRows)
private def box12112_31_gram774_run0 : Option (Grid 12) := box12112_31_gram774_run0Rows.map Grid.ofRows
private theorem box12112_31_gram774_run0_eq : (box12112_31_gram770_right.bind (run row12112Orientation.signs 21 0xb132a132a150a0b8a8b5a3b5b563b372b832a3b6b263b372a632b032a3b6a365b2638062506265326132)) = box12112_31_gram774_run0 := by decide +kernel

private theorem box12112_31_gram774_run : box12112_31_gram770_right.bind (run row12112Orientation.signs 21 0xb132a132a150a0b8a8b5a3b5b563b372b832a3b6b263b372a632b032a3b6a365b2638062506265326132) = box12112_31_gram774_run0 :=
  box12112_31_gram774_run0_eq

private def box12112_31_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram774_run0 0 0 2 8 (-148073848626442) false).map Grid.toRows)
private def box12112_31_gram774_left : Option (Grid 12) := box12112_31_gram774_leftRows.map Grid.ofRows
private theorem box12112_31_gram774_left_eq : splitChild? row12112Orientation.signs box12112_31_gram774_run0 0 0 2 8 (-148073848626442) false = box12112_31_gram774_left := by decide +kernel

private def box12112_31_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram774_run0 0 0 2 8 (-148073848626442) true).map Grid.toRows)
private def box12112_31_gram774_right : Option (Grid 12) := box12112_31_gram774_rightRows.map Grid.ofRows
private theorem box12112_31_gram774_right_eq : splitChild? row12112Orientation.signs box12112_31_gram774_run0 0 0 2 8 (-148073848626442) true = box12112_31_gram774_right := by decide +kernel

private def box12112_31_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram774_left.bind (run row12112Orientation.signs 29 0xb1a4a194918393628152b432a132a2b19271a2514251431054ba51baa3b5b1a5a3659183b563b2639362653292714051512054ba538250828132))).map Grid.toRows)
private def box12112_31_gram775_run0 : Option (Grid 12) := box12112_31_gram775_run0Rows.map Grid.ofRows
private theorem box12112_31_gram775_run0_eq : (box12112_31_gram774_left.bind (run row12112Orientation.signs 29 0xb1a4a194918393628152b432a132a2b19271a2514251431054ba51baa3b5b1a5a3659183b563b2639362653292714051512054ba538250828132)) = box12112_31_gram775_run0 := by decide +kernel

private theorem box12112_31_gram775_run : box12112_31_gram774_left.bind (run row12112Orientation.signs 29 0xb1a4a194918393628152b432a132a2b19271a2514251431054ba51baa3b5b1a5a3659183b563b2639362653292714051512054ba538250828132) = box12112_31_gram775_run0 :=
  box12112_31_gram775_run0_eq

def box12112_31_gram775 : Tree 12 := .close 29 0xb1a4a194918393628152b432a132a2b19271a2514251431054ba51baa3b5b1a5a3659183b563b2639362653292714051512054ba538250828132
private theorem box12112_31_gram775_checked : box12112_31_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram774_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram775_run (by decide +kernel)

private def box12112_31_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram774_right.bind (run row12112Orientation.signs 5 0x51bab1a5b56351635382))).map Grid.toRows)
private def box12112_31_gram776_run0 : Option (Grid 12) := box12112_31_gram776_run0Rows.map Grid.ofRows
private theorem box12112_31_gram776_run0_eq : (box12112_31_gram774_right.bind (run row12112Orientation.signs 5 0x51bab1a5b56351635382)) = box12112_31_gram776_run0 := by decide +kernel

private theorem box12112_31_gram776_run : box12112_31_gram774_right.bind (run row12112Orientation.signs 5 0x51bab1a5b56351635382) = box12112_31_gram776_run0 :=
  box12112_31_gram776_run0_eq

def box12112_31_gram776 : Tree 12 := .close 5 0x51bab1a5b56351635382
private theorem box12112_31_gram776_checked : box12112_31_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram776_run (by decide +kernel)

def box12112_31_gram774 : Tree 12 := .split 21 0xb132a132a150a0b8a8b5a3b5b563b372b832a3b6b263b372a632b032a3b6a365b2638062506265326132 2 8 (-148073848626442) box12112_31_gram775 box12112_31_gram776
private theorem box12112_31_gram774_checked : box12112_31_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram770_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram774_run box12112_31_gram774_left_eq box12112_31_gram774_right_eq box12112_31_gram775_checked box12112_31_gram776_checked

def box12112_31_gram770 : Tree 12 := .split 9 0xb3727132a0b67283b063a632513260322130 3 6 (39811208868844) box12112_31_gram771 box12112_31_gram774
private theorem box12112_31_gram770_checked : box12112_31_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram768_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram770_run box12112_31_gram770_left_eq box12112_31_gram770_right_eq box12112_31_gram771_checked box12112_31_gram774_checked

def box12112_31_gram768 : Tree 12 := .split 12 0xb263b3727285b263b37275327285b2637532728550828652 2 3 (36331608302049) box12112_31_gram769 box12112_31_gram770
private theorem box12112_31_gram768_checked : box12112_31_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram762_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram768_run box12112_31_gram768_left_eq box12112_31_gram768_right_eq box12112_31_gram769_checked box12112_31_gram770_checked

def box12112_31_gram762 : Tree 12 := .split 1 0x6532 2 8 (-153676122173987) box12112_31_gram763 box12112_31_gram768
private theorem box12112_31_gram762_checked : box12112_31_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram748_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram762_run box12112_31_gram762_left_eq box12112_31_gram762_right_eq box12112_31_gram763_checked box12112_31_gram768_checked

def box12112_31_gram748 : Tree 12 := .split 7 0x75637632b1657283516365322130 3 6 (33953014083306) box12112_31_gram749 box12112_31_gram762
theorem box12112_31_gram748_checked : box12112_31_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram747_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram748_run box12112_31_gram748_left_eq box12112_31_gram748_right_eq box12112_31_gram749_checked box12112_31_gram762_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
