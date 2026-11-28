module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram43_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_14_gram65_run0 : Option (Grid 12) := box12898_14_gram65_run0Rows.map Grid.ofRows
private theorem box12898_14_gram65_run0_eq : (box12898_14_gram43_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_14_gram65_run0 := by decide +kernel

private theorem box12898_14_gram65_run : box12898_14_gram43_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_14_gram65_run0 :=
  box12898_14_gram65_run0_eq

private def box12898_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram65_run0 0 0 7 8 (138382848598305) false).map Grid.toRows)
private def box12898_14_gram65_left : Option (Grid 12) := box12898_14_gram65_leftRows.map Grid.ofRows
private theorem box12898_14_gram65_left_eq : splitChild? row12898Orientation.signs box12898_14_gram65_run0 0 0 7 8 (138382848598305) false = box12898_14_gram65_left := by decide +kernel

private def box12898_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram65_run0 0 0 7 8 (138382848598305) true).map Grid.toRows)
private def box12898_14_gram65_right : Option (Grid 12) := box12898_14_gram65_rightRows.map Grid.ofRows
private theorem box12898_14_gram65_right_eq : splitChild? row12898Orientation.signs box12898_14_gram65_run0 0 0 7 8 (138382848598305) true = box12898_14_gram65_right := by decide +kernel

private def box12898_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram65_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_14_gram66_run0 : Option (Grid 12) := box12898_14_gram66_run0Rows.map Grid.ofRows
private theorem box12898_14_gram66_run0_eq : (box12898_14_gram65_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_14_gram66_run0 := by decide +kernel

private theorem box12898_14_gram66_run : box12898_14_gram65_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_14_gram66_run0 :=
  box12898_14_gram66_run0_eq

private def box12898_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram66_run0 0 0 6 7 (62631685911921) false).map Grid.toRows)
private def box12898_14_gram66_left : Option (Grid 12) := box12898_14_gram66_leftRows.map Grid.ofRows
private theorem box12898_14_gram66_left_eq : splitChild? row12898Orientation.signs box12898_14_gram66_run0 0 0 6 7 (62631685911921) false = box12898_14_gram66_left := by decide +kernel

private def box12898_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram66_run0 0 0 6 7 (62631685911921) true).map Grid.toRows)
private def box12898_14_gram66_right : Option (Grid 12) := box12898_14_gram66_rightRows.map Grid.ofRows
private theorem box12898_14_gram66_right_eq : splitChild? row12898Orientation.signs box12898_14_gram66_run0 0 0 6 7 (62631685911921) true = box12898_14_gram66_right := by decide +kernel

private theorem box12898_14_gram67_run : box12898_14_gram66_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram66_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram66_left

private def box12898_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram66_left 0 0 7 8 (127816315621542) false).map Grid.toRows)
private def box12898_14_gram67_left : Option (Grid 12) := box12898_14_gram67_leftRows.map Grid.ofRows
private theorem box12898_14_gram67_left_eq : splitChild? row12898Orientation.signs box12898_14_gram66_left 0 0 7 8 (127816315621542) false = box12898_14_gram67_left := by decide +kernel

private def box12898_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram66_left 0 0 7 8 (127816315621542) true).map Grid.toRows)
private def box12898_14_gram67_right : Option (Grid 12) := box12898_14_gram67_rightRows.map Grid.ofRows
private theorem box12898_14_gram67_right_eq : splitChild? row12898Orientation.signs box12898_14_gram66_left 0 0 7 8 (127816315621542) true = box12898_14_gram67_right := by decide +kernel

private def box12898_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram67_left.bind (run row12898Orientation.signs 32 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a98372632130321093762176729575b9619797a69176a983619893b797a6a9769376917681a36183b9869786a37681a397837263613063b8b68793b6a376b673b687b38763878173))).map Grid.toRows)
private def box12898_14_gram68_run0 : Option (Grid 12) := box12898_14_gram68_run0Rows.map Grid.ofRows
private theorem box12898_14_gram68_run0_eq : (box12898_14_gram67_left.bind (run row12898Orientation.signs 32 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a98372632130321093762176729575b9619797a69176a983619893b797a6a9769376917681a36183b9869786a37681a397837263613063b8b68793b6a376b673b687b38763878173)) = box12898_14_gram68_run0 := by decide +kernel

private def box12898_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram68_run0.bind (run row12898Orientation.signs 22 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a983726321303210))).map Grid.toRows)
private def box12898_14_gram68_run32 : Option (Grid 12) := box12898_14_gram68_run32Rows.map Grid.ofRows
private theorem box12898_14_gram68_run32_eq : (box12898_14_gram68_run0.bind (run row12898Orientation.signs 22 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a983726321303210)) = box12898_14_gram68_run32 := by decide +kernel

private theorem box12898_14_gram68_run : box12898_14_gram67_left.bind (run row12898Orientation.signs 54 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a98372632130321093762176729575b9619797a69176a983619893b797a6a9769376917681a36183b9869786a37681a397837263613063b8b68793b6a376b673b687b38763878173) = box12898_14_gram68_run32 :=
  run_from_eq row12898Orientation.signs 32 22 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a98372632130321093762176729575b9619797a69176a983619893b797a6a9769376917681a36183b9869786a37681a397837263613063b8b68793b6a376b673b687b38763878173 box12898_14_gram68_run0_eq (box12898_14_gram68_run32_eq)

def box12898_14_gram68 : Tree 12 := .close 54 0x9231932121303210219793769276917672957263716361322130321075b997a692762176a98372632130321093762176729575b9619797a69176a983619893b797a6a9769376917681a36183b9869786a37681a397837263613063b8b68793b6a376b673b687b38763878173
private theorem box12898_14_gram68_checked : box12898_14_gram68.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram68_run (by decide +kernel)

private def box12898_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram67_right.bind (run row12898Orientation.signs 4 0x978393b7b3879786))).map Grid.toRows)
private def box12898_14_gram69_run0 : Option (Grid 12) := box12898_14_gram69_run0Rows.map Grid.ofRows
private theorem box12898_14_gram69_run0_eq : (box12898_14_gram67_right.bind (run row12898Orientation.signs 4 0x978393b7b3879786)) = box12898_14_gram69_run0 := by decide +kernel

private theorem box12898_14_gram69_run : box12898_14_gram67_right.bind (run row12898Orientation.signs 4 0x978393b7b3879786) = box12898_14_gram69_run0 :=
  box12898_14_gram69_run0_eq

private def box12898_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram69_run0 0 0 6 7 (56989465303052) false).map Grid.toRows)
private def box12898_14_gram69_left : Option (Grid 12) := box12898_14_gram69_leftRows.map Grid.ofRows
private theorem box12898_14_gram69_left_eq : splitChild? row12898Orientation.signs box12898_14_gram69_run0 0 0 6 7 (56989465303052) false = box12898_14_gram69_left := by decide +kernel

private def box12898_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram69_run0 0 0 6 7 (56989465303052) true).map Grid.toRows)
private def box12898_14_gram69_right : Option (Grid 12) := box12898_14_gram69_rightRows.map Grid.ofRows
private theorem box12898_14_gram69_right_eq : splitChild? row12898Orientation.signs box12898_14_gram69_run0 0 0 6 7 (56989465303052) true = box12898_14_gram69_right := by decide +kernel

private def box12898_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram69_left.bind (run row12898Orientation.signs 26 0x6198917681a361a36198a376917661a36398619881a39183a37693766398937663989376729575b963b893b7b697b68763879786))).map Grid.toRows)
private def box12898_14_gram70_run0 : Option (Grid 12) := box12898_14_gram70_run0Rows.map Grid.ofRows
private theorem box12898_14_gram70_run0_eq : (box12898_14_gram69_left.bind (run row12898Orientation.signs 26 0x6198917681a361a36198a376917661a36398619881a39183a37693766398937663989376729575b963b893b7b697b68763879786)) = box12898_14_gram70_run0 := by decide +kernel

private theorem box12898_14_gram70_run : box12898_14_gram69_left.bind (run row12898Orientation.signs 26 0x6198917681a361a36198a376917661a36398619881a39183a37693766398937663989376729575b963b893b7b697b68763879786) = box12898_14_gram70_run0 :=
  box12898_14_gram70_run0_eq

private def box12898_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram70_run0 0 0 7 8 (133099582109923) false).map Grid.toRows)
private def box12898_14_gram70_left : Option (Grid 12) := box12898_14_gram70_leftRows.map Grid.ofRows
private theorem box12898_14_gram70_left_eq : splitChild? row12898Orientation.signs box12898_14_gram70_run0 0 0 7 8 (133099582109923) false = box12898_14_gram70_left := by decide +kernel

private def box12898_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram70_run0 0 0 7 8 (133099582109923) true).map Grid.toRows)
private def box12898_14_gram70_right : Option (Grid 12) := box12898_14_gram70_rightRows.map Grid.ofRows
private theorem box12898_14_gram70_right_eq : splitChild? row12898Orientation.signs box12898_14_gram70_run0 0 0 7 8 (133099582109923) true = box12898_14_gram70_right := by decide +kernel

private def box12898_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram70_left.bind (run row12898Orientation.signs 11 0x312032b62176b295726363b86197b987b687b3879786))).map Grid.toRows)
private def box12898_14_gram71_run0 : Option (Grid 12) := box12898_14_gram71_run0Rows.map Grid.ofRows
private theorem box12898_14_gram71_run0_eq : (box12898_14_gram70_left.bind (run row12898Orientation.signs 11 0x312032b62176b295726363b86197b987b687b3879786)) = box12898_14_gram71_run0 := by decide +kernel

private theorem box12898_14_gram71_run : box12898_14_gram70_left.bind (run row12898Orientation.signs 11 0x312032b62176b295726363b86197b987b687b3879786) = box12898_14_gram71_run0 :=
  box12898_14_gram71_run0_eq

def box12898_14_gram71 : Tree 12 := .close 11 0x312032b62176b295726363b86197b987b687b3879786
private theorem box12898_14_gram71_checked : box12898_14_gram71.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram71_run (by decide +kernel)

private def box12898_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram70_right.bind (run row12898Orientation.signs 22 0x726161302130321072b9b98692762176b2957295726360322130321075b963b861972197b987b687b3879786))).map Grid.toRows)
private def box12898_14_gram72_run0 : Option (Grid 12) := box12898_14_gram72_run0Rows.map Grid.ofRows
private theorem box12898_14_gram72_run0_eq : (box12898_14_gram70_right.bind (run row12898Orientation.signs 22 0x726161302130321072b9b98692762176b2957295726360322130321075b963b861972197b987b687b3879786)) = box12898_14_gram72_run0 := by decide +kernel

private theorem box12898_14_gram72_run : box12898_14_gram70_right.bind (run row12898Orientation.signs 22 0x726161302130321072b9b98692762176b2957295726360322130321075b963b861972197b987b687b3879786) = box12898_14_gram72_run0 :=
  box12898_14_gram72_run0_eq

def box12898_14_gram72 : Tree 12 := .close 22 0x726161302130321072b9b98692762176b2957295726360322130321075b963b861972197b987b687b3879786
private theorem box12898_14_gram72_checked : box12898_14_gram72.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram72_run (by decide +kernel)

def box12898_14_gram70 : Tree 12 := .split 26 0x6198917681a361a36198a376917661a36398619881a39183a37693766398937663989376729575b963b893b7b697b68763879786 7 8 (133099582109923) box12898_14_gram71 box12898_14_gram72
private theorem box12898_14_gram70_checked : box12898_14_gram70.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram70_run box12898_14_gram70_left_eq box12898_14_gram70_right_eq box12898_14_gram71_checked box12898_14_gram72_checked

private def box12898_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram69_right.bind (run row12898Orientation.signs 21 0x619891766198917661989176619891766198213081a397839183a3769376729572b963b8b68797866173))).map Grid.toRows)
private def box12898_14_gram73_run0 : Option (Grid 12) := box12898_14_gram73_run0Rows.map Grid.ofRows
private theorem box12898_14_gram73_run0_eq : (box12898_14_gram69_right.bind (run row12898Orientation.signs 21 0x619891766198917661989176619891766198213081a397839183a3769376729572b963b8b68797866173)) = box12898_14_gram73_run0 := by decide +kernel

private theorem box12898_14_gram73_run : box12898_14_gram69_right.bind (run row12898Orientation.signs 21 0x619891766198917661989176619891766198213081a397839183a3769376729572b963b8b68797866173) = box12898_14_gram73_run0 :=
  box12898_14_gram73_run0_eq

private def box12898_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram73_run0 0 0 7 8 (133099582109923) false).map Grid.toRows)
private def box12898_14_gram73_left : Option (Grid 12) := box12898_14_gram73_leftRows.map Grid.ofRows
private theorem box12898_14_gram73_left_eq : splitChild? row12898Orientation.signs box12898_14_gram73_run0 0 0 7 8 (133099582109923) false = box12898_14_gram73_left := by decide +kernel

private def box12898_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram73_run0 0 0 7 8 (133099582109923) true).map Grid.toRows)
private def box12898_14_gram73_right : Option (Grid 12) := box12898_14_gram73_rightRows.map Grid.ofRows
private theorem box12898_14_gram73_right_eq : splitChild? row12898Orientation.signs box12898_14_gram73_run0 0 0 7 8 (133099582109923) true = box12898_14_gram73_right := by decide +kernel

private def box12898_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram73_left.bind (run row12898Orientation.signs 25 0xb65353626532321053b953b76597b6872176b67372632130321075b972b9639893b761972197b987b3879387978691769783))).map Grid.toRows)
private def box12898_14_gram74_run0 : Option (Grid 12) := box12898_14_gram74_run0Rows.map Grid.ofRows
private theorem box12898_14_gram74_run0_eq : (box12898_14_gram73_left.bind (run row12898Orientation.signs 25 0xb65353626532321053b953b76597b6872176b67372632130321075b972b9639893b761972197b987b3879387978691769783)) = box12898_14_gram74_run0 := by decide +kernel

private theorem box12898_14_gram74_run : box12898_14_gram73_left.bind (run row12898Orientation.signs 25 0xb65353626532321053b953b76597b6872176b67372632130321075b972b9639893b761972197b987b3879387978691769783) = box12898_14_gram74_run0 :=
  box12898_14_gram74_run0_eq

def box12898_14_gram74 : Tree 12 := .close 25 0xb65353626532321053b953b76597b6872176b67372632130321075b972b9639893b761972197b987b3879387978691769783
private theorem box12898_14_gram74_checked : box12898_14_gram74.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram74_run (by decide +kernel)

private def box12898_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram73_right.bind (run row12898Orientation.signs 28 0x97527291726197212130321072b9928691762176827372632130321021767263213032102176729575b972b9619791876187978691769783))).map Grid.toRows)
private def box12898_14_gram75_run0 : Option (Grid 12) := box12898_14_gram75_run0Rows.map Grid.ofRows
private theorem box12898_14_gram75_run0_eq : (box12898_14_gram73_right.bind (run row12898Orientation.signs 28 0x97527291726197212130321072b9928691762176827372632130321021767263213032102176729575b972b9619791876187978691769783)) = box12898_14_gram75_run0 := by decide +kernel

private theorem box12898_14_gram75_run : box12898_14_gram73_right.bind (run row12898Orientation.signs 28 0x97527291726197212130321072b9928691762176827372632130321021767263213032102176729575b972b9619791876187978691769783) = box12898_14_gram75_run0 :=
  box12898_14_gram75_run0_eq

def box12898_14_gram75 : Tree 12 := .close 28 0x97527291726197212130321072b9928691762176827372632130321021767263213032102176729575b972b9619791876187978691769783
private theorem box12898_14_gram75_checked : box12898_14_gram75.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram75_run (by decide +kernel)

def box12898_14_gram73 : Tree 12 := .split 21 0x619891766198917661989176619891766198213081a397839183a3769376729572b963b8b68797866173 7 8 (133099582109923) box12898_14_gram74 box12898_14_gram75
private theorem box12898_14_gram73_checked : box12898_14_gram73.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram73_run box12898_14_gram73_left_eq box12898_14_gram73_right_eq box12898_14_gram74_checked box12898_14_gram75_checked

def box12898_14_gram69 : Tree 12 := .split 4 0x978393b7b3879786 6 7 (56989465303052) box12898_14_gram70 box12898_14_gram73
private theorem box12898_14_gram69_checked : box12898_14_gram69.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram69_run box12898_14_gram69_left_eq box12898_14_gram69_right_eq box12898_14_gram70_checked box12898_14_gram73_checked

def box12898_14_gram67 : Tree 12 := .split 0 0x0 7 8 (127816315621542) box12898_14_gram68 box12898_14_gram69
private theorem box12898_14_gram67_checked : box12898_14_gram67.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram67_run box12898_14_gram67_left_eq box12898_14_gram67_right_eq box12898_14_gram68_checked box12898_14_gram69_checked

private def box12898_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram66_right.bind (run row12898Orientation.signs 3 0x81a3a3766173))).map Grid.toRows)
private def box12898_14_gram76_run0 : Option (Grid 12) := box12898_14_gram76_run0Rows.map Grid.ofRows
private theorem box12898_14_gram76_run0_eq : (box12898_14_gram66_right.bind (run row12898Orientation.signs 3 0x81a3a3766173)) = box12898_14_gram76_run0 := by decide +kernel

private theorem box12898_14_gram76_run : box12898_14_gram66_right.bind (run row12898Orientation.signs 3 0x81a3a3766173) = box12898_14_gram76_run0 :=
  box12898_14_gram76_run0_eq

private def box12898_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram76_run0 0 0 7 8 (127816315621542) false).map Grid.toRows)
private def box12898_14_gram76_left : Option (Grid 12) := box12898_14_gram76_leftRows.map Grid.ofRows
private theorem box12898_14_gram76_left_eq : splitChild? row12898Orientation.signs box12898_14_gram76_run0 0 0 7 8 (127816315621542) false = box12898_14_gram76_left := by decide +kernel

private def box12898_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram76_run0 0 0 7 8 (127816315621542) true).map Grid.toRows)
private def box12898_14_gram76_right : Option (Grid 12) := box12898_14_gram76_rightRows.map Grid.ofRows
private theorem box12898_14_gram76_right_eq : splitChild? row12898Orientation.signs box12898_14_gram76_run0 0 0 7 8 (127816315621542) true = box12898_14_gram76_right := by decide +kernel

private def box12898_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram76_left.bind (run row12898Orientation.signs 5 0x978393b6b687b3878173))).map Grid.toRows)
private def box12898_14_gram77_run0 : Option (Grid 12) := box12898_14_gram77_run0Rows.map Grid.ofRows
private theorem box12898_14_gram77_run0_eq : (box12898_14_gram76_left.bind (run row12898Orientation.signs 5 0x978393b6b687b3878173)) = box12898_14_gram77_run0 := by decide +kernel

private theorem box12898_14_gram77_run : box12898_14_gram76_left.bind (run row12898Orientation.signs 5 0x978393b6b687b3878173) = box12898_14_gram77_run0 :=
  box12898_14_gram77_run0_eq

private def box12898_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram77_run0 0 0 6 7 (68273906520790) false).map Grid.toRows)
private def box12898_14_gram77_left : Option (Grid 12) := box12898_14_gram77_leftRows.map Grid.ofRows
private theorem box12898_14_gram77_left_eq : splitChild? row12898Orientation.signs box12898_14_gram77_run0 0 0 6 7 (68273906520790) false = box12898_14_gram77_left := by decide +kernel

private def box12898_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram77_run0 0 0 6 7 (68273906520790) true).map Grid.toRows)
private def box12898_14_gram77_right : Option (Grid 12) := box12898_14_gram77_rightRows.map Grid.ofRows
private theorem box12898_14_gram77_right_eq : splitChild? row12898Orientation.signs box12898_14_gram77_run0 0 0 6 7 (68273906520790) true = box12898_14_gram77_right := by decide +kernel

private def box12898_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram77_left.bind (run row12898Orientation.signs 32 0x9321213032102197937692769176729572636172213032109276217672633210619721979176729575b997a6a983619893b7a3769376917681a3618363879786a376))).map Grid.toRows)
private def box12898_14_gram78_run0 : Option (Grid 12) := box12898_14_gram78_run0Rows.map Grid.ofRows
private theorem box12898_14_gram78_run0_eq : (box12898_14_gram77_left.bind (run row12898Orientation.signs 32 0x9321213032102197937692769176729572636172213032109276217672633210619721979176729575b997a6a983619893b7a3769376917681a3618363879786a376)) = box12898_14_gram78_run0 := by decide +kernel

private def box12898_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram78_run0.bind (run row12898Orientation.signs 1 0x9321))).map Grid.toRows)
private def box12898_14_gram78_run32 : Option (Grid 12) := box12898_14_gram78_run32Rows.map Grid.ofRows
private theorem box12898_14_gram78_run32_eq : (box12898_14_gram78_run0.bind (run row12898Orientation.signs 1 0x9321)) = box12898_14_gram78_run32 := by decide +kernel

private theorem box12898_14_gram78_run : box12898_14_gram77_left.bind (run row12898Orientation.signs 33 0x9321213032102197937692769176729572636172213032109276217672633210619721979176729575b997a6a983619893b7a3769376917681a3618363879786a376) = box12898_14_gram78_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x9321213032102197937692769176729572636172213032109276217672633210619721979176729575b997a6a983619893b7a3769376917681a3618363879786a376 box12898_14_gram78_run0_eq (box12898_14_gram78_run32_eq)

def box12898_14_gram78 : Tree 12 := .close 33 0x9321213032102197937692769176729572636172213032109276217672633210619721979176729575b997a6a983619893b7a3769376917681a3618363879786a376
private theorem box12898_14_gram78_checked : box12898_14_gram78.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram78_run (by decide +kernel)

private def box12898_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram77_right.bind (run row12898Orientation.signs 8 0x61989176619881a3918393b79786a376))).map Grid.toRows)
private def box12898_14_gram79_run0 : Option (Grid 12) := box12898_14_gram79_run0Rows.map Grid.ofRows
private theorem box12898_14_gram79_run0_eq : (box12898_14_gram77_right.bind (run row12898Orientation.signs 8 0x61989176619881a3918393b79786a376)) = box12898_14_gram79_run0 := by decide +kernel

private theorem box12898_14_gram79_run : box12898_14_gram77_right.bind (run row12898Orientation.signs 8 0x61989176619881a3918393b79786a376) = box12898_14_gram79_run0 :=
  box12898_14_gram79_run0_eq

private def box12898_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram79_run0 0 0 7 8 (122533049133160) false).map Grid.toRows)
private def box12898_14_gram79_left : Option (Grid 12) := box12898_14_gram79_leftRows.map Grid.ofRows
private theorem box12898_14_gram79_left_eq : splitChild? row12898Orientation.signs box12898_14_gram79_run0 0 0 7 8 (122533049133160) false = box12898_14_gram79_left := by decide +kernel

private def box12898_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram79_run0 0 0 7 8 (122533049133160) true).map Grid.toRows)
private def box12898_14_gram79_right : Option (Grid 12) := box12898_14_gram79_rightRows.map Grid.ofRows
private theorem box12898_14_gram79_right_eq : splitChild? row12898Orientation.signs box12898_14_gram79_run0 0 0 7 8 (122533049133160) true = box12898_14_gram79_right := by decide +kernel

private def box12898_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram79_left.bind (run row12898Orientation.signs 29 0x63212130612032106197217672957183726360312130321075b963b861972197b987b68797a6a9767295a98375b993b7b697b987b38793879786))).map Grid.toRows)
private def box12898_14_gram80_run0 : Option (Grid 12) := box12898_14_gram80_run0Rows.map Grid.ofRows
private theorem box12898_14_gram80_run0_eq : (box12898_14_gram79_left.bind (run row12898Orientation.signs 29 0x63212130612032106197217672957183726360312130321075b963b861972197b987b68797a6a9767295a98375b993b7b697b987b38793879786)) = box12898_14_gram80_run0 := by decide +kernel

private theorem box12898_14_gram80_run : box12898_14_gram79_left.bind (run row12898Orientation.signs 29 0x63212130612032106197217672957183726360312130321075b963b861972197b987b68797a6a9767295a98375b993b7b697b987b38793879786) = box12898_14_gram80_run0 :=
  box12898_14_gram80_run0_eq

def box12898_14_gram80 : Tree 12 := .close 29 0x63212130612032106197217672957183726360312130321075b963b861972197b987b68797a6a9767295a98375b993b7b697b987b38793879786
private theorem box12898_14_gram80_checked : box12898_14_gram80.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram79_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram80_run (by decide +kernel)

private def box12898_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram79_right.bind (run row12898Orientation.signs 32 0x719297627132927172612130321072a621767263a2312130321061a721767183726321303210217681a3726321303210a37621303210217672959783726363b861a7b687b38797867183))).map Grid.toRows)
private def box12898_14_gram81_run0 : Option (Grid 12) := box12898_14_gram81_run0Rows.map Grid.ofRows
private theorem box12898_14_gram81_run0_eq : (box12898_14_gram79_right.bind (run row12898Orientation.signs 32 0x719297627132927172612130321072a621767263a2312130321061a721767183726321303210217681a3726321303210a37621303210217672959783726363b861a7b687b38797867183)) = box12898_14_gram81_run0 := by decide +kernel

private def box12898_14_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram81_run0.bind (run row12898Orientation.signs 5 0x71929762713292717261))).map Grid.toRows)
private def box12898_14_gram81_run32 : Option (Grid 12) := box12898_14_gram81_run32Rows.map Grid.ofRows
private theorem box12898_14_gram81_run32_eq : (box12898_14_gram81_run0.bind (run row12898Orientation.signs 5 0x71929762713292717261)) = box12898_14_gram81_run32 := by decide +kernel

private theorem box12898_14_gram81_run : box12898_14_gram79_right.bind (run row12898Orientation.signs 37 0x719297627132927172612130321072a621767263a2312130321061a721767183726321303210217681a3726321303210a37621303210217672959783726363b861a7b687b38797867183) = box12898_14_gram81_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x719297627132927172612130321072a621767263a2312130321061a721767183726321303210217681a3726321303210a37621303210217672959783726363b861a7b687b38797867183 box12898_14_gram81_run0_eq (box12898_14_gram81_run32_eq)

def box12898_14_gram81 : Tree 12 := .close 37 0x719297627132927172612130321072a621767263a2312130321061a721767183726321303210217681a3726321303210a37621303210217672959783726363b861a7b687b38797867183
private theorem box12898_14_gram81_checked : box12898_14_gram81.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram79_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram81_run (by decide +kernel)

def box12898_14_gram79 : Tree 12 := .split 8 0x61989176619881a3918393b79786a376 7 8 (122533049133160) box12898_14_gram80 box12898_14_gram81
private theorem box12898_14_gram79_checked : box12898_14_gram79.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram79_run box12898_14_gram79_left_eq box12898_14_gram79_right_eq box12898_14_gram80_checked box12898_14_gram81_checked

def box12898_14_gram77 : Tree 12 := .split 5 0x978393b6b687b3878173 6 7 (68273906520790) box12898_14_gram78 box12898_14_gram79
private theorem box12898_14_gram77_checked : box12898_14_gram77.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram77_run box12898_14_gram77_left_eq box12898_14_gram77_right_eq box12898_14_gram78_checked box12898_14_gram79_checked

private def box12898_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram76_right.bind (run row12898Orientation.signs 11 0x619881a391839387a376978363b893b7b687b3879786))).map Grid.toRows)
private def box12898_14_gram82_run0 : Option (Grid 12) := box12898_14_gram82_run0Rows.map Grid.ofRows
private theorem box12898_14_gram82_run0_eq : (box12898_14_gram76_right.bind (run row12898Orientation.signs 11 0x619881a391839387a376978363b893b7b687b3879786)) = box12898_14_gram82_run0 := by decide +kernel

private theorem box12898_14_gram82_run : box12898_14_gram76_right.bind (run row12898Orientation.signs 11 0x619881a391839387a376978363b893b7b687b3879786) = box12898_14_gram82_run0 :=
  box12898_14_gram82_run0_eq

private def box12898_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram82_run0 0 0 6 7 (68273906520790) false).map Grid.toRows)
private def box12898_14_gram82_left : Option (Grid 12) := box12898_14_gram82_leftRows.map Grid.ofRows
private theorem box12898_14_gram82_left_eq : splitChild? row12898Orientation.signs box12898_14_gram82_run0 0 0 6 7 (68273906520790) false = box12898_14_gram82_left := by decide +kernel

private def box12898_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram82_run0 0 0 6 7 (68273906520790) true).map Grid.toRows)
private def box12898_14_gram82_right : Option (Grid 12) := box12898_14_gram82_rightRows.map Grid.ofRows
private theorem box12898_14_gram82_right_eq : splitChild? row12898Orientation.signs box12898_14_gram82_run0 0 0 6 7 (68273906520790) true = box12898_14_gram82_right := by decide +kernel

private def box12898_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram82_left.bind (run row12898Orientation.signs 3 0x72959786a876))).map Grid.toRows)
private def box12898_14_gram83_run0 : Option (Grid 12) := box12898_14_gram83_run0Rows.map Grid.ofRows
private theorem box12898_14_gram83_run0_eq : (box12898_14_gram82_left.bind (run row12898Orientation.signs 3 0x72959786a876)) = box12898_14_gram83_run0 := by decide +kernel

private theorem box12898_14_gram83_run : box12898_14_gram82_left.bind (run row12898Orientation.signs 3 0x72959786a876) = box12898_14_gram83_run0 :=
  box12898_14_gram83_run0_eq

private def box12898_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram83_run0 0 0 7 8 (133099582109923) false).map Grid.toRows)
private def box12898_14_gram83_left : Option (Grid 12) := box12898_14_gram83_leftRows.map Grid.ofRows
private theorem box12898_14_gram83_left_eq : splitChild? row12898Orientation.signs box12898_14_gram83_run0 0 0 7 8 (133099582109923) false = box12898_14_gram83_left := by decide +kernel

private def box12898_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram83_run0 0 0 7 8 (133099582109923) true).map Grid.toRows)
private def box12898_14_gram83_right : Option (Grid 12) := box12898_14_gram83_rightRows.map Grid.ofRows
private theorem box12898_14_gram83_right_eq : splitChild? row12898Orientation.signs box12898_14_gram83_run0 0 0 7 8 (133099582109923) true = box12898_14_gram83_right := by decide +kernel

private def box12898_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram83_left.bind (run row12898Orientation.signs 14 0x21303210217661977183918781a3a37672b963b8b687b38797838173))).map Grid.toRows)
private def box12898_14_gram84_run0 : Option (Grid 12) := box12898_14_gram84_run0Rows.map Grid.ofRows
private theorem box12898_14_gram84_run0_eq : (box12898_14_gram83_left.bind (run row12898Orientation.signs 14 0x21303210217661977183918781a3a37672b963b8b687b38797838173)) = box12898_14_gram84_run0 := by decide +kernel

private theorem box12898_14_gram84_run : box12898_14_gram83_left.bind (run row12898Orientation.signs 14 0x21303210217661977183918781a3a37672b963b8b687b38797838173) = box12898_14_gram84_run0 :=
  box12898_14_gram84_run0_eq

private def box12898_14_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram84_run0 0 0 6 7 (65452796216355) false).map Grid.toRows)
private def box12898_14_gram84_left : Option (Grid 12) := box12898_14_gram84_leftRows.map Grid.ofRows
private theorem box12898_14_gram84_left_eq : splitChild? row12898Orientation.signs box12898_14_gram84_run0 0 0 6 7 (65452796216355) false = box12898_14_gram84_left := by decide +kernel

private def box12898_14_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram84_run0 0 0 6 7 (65452796216355) true).map Grid.toRows)
private def box12898_14_gram84_right : Option (Grid 12) := box12898_14_gram84_rightRows.map Grid.ofRows
private theorem box12898_14_gram84_right_eq : splitChild? row12898Orientation.signs box12898_14_gram84_run0 0 0 6 7 (65452796216355) true = box12898_14_gram84_right := by decide +kernel

private def box12898_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram84_left.bind (run row12898Orientation.signs 17 0x632121306120321021767263603260312130321072b9639893b76197219761879786))).map Grid.toRows)
private def box12898_14_gram85_run0 : Option (Grid 12) := box12898_14_gram85_run0Rows.map Grid.ofRows
private theorem box12898_14_gram85_run0_eq : (box12898_14_gram84_left.bind (run row12898Orientation.signs 17 0x632121306120321021767263603260312130321072b9639893b76197219761879786)) = box12898_14_gram85_run0 := by decide +kernel

private theorem box12898_14_gram85_run : box12898_14_gram84_left.bind (run row12898Orientation.signs 17 0x632121306120321021767263603260312130321072b9639893b76197219761879786) = box12898_14_gram85_run0 :=
  box12898_14_gram85_run0_eq

def box12898_14_gram85 : Tree 12 := .close 17 0x632121306120321021767263603260312130321072b9639893b76197219761879786
private theorem box12898_14_gram85_checked : box12898_14_gram85.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram84_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram85_run (by decide +kernel)

private def box12898_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram84_right.bind (run row12898Orientation.signs 32 0xa162a132a261a23121306120321061a7a2762176a194726360326031213032106197a976a3762176a983718372632130321063b881976197b68791876187a9869786a87621767263))).map Grid.toRows)
private def box12898_14_gram86_run0 : Option (Grid 12) := box12898_14_gram86_run0Rows.map Grid.ofRows
private theorem box12898_14_gram86_run0_eq : (box12898_14_gram84_right.bind (run row12898Orientation.signs 32 0xa162a132a261a23121306120321061a7a2762176a194726360326031213032106197a976a3762176a983718372632130321063b881976197b68791876187a9869786a87621767263)) = box12898_14_gram86_run0 := by decide +kernel

private def box12898_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram86_run0.bind (run row12898Orientation.signs 4 0xa162a132a261a231))).map Grid.toRows)
private def box12898_14_gram86_run32 : Option (Grid 12) := box12898_14_gram86_run32Rows.map Grid.ofRows
private theorem box12898_14_gram86_run32_eq : (box12898_14_gram86_run0.bind (run row12898Orientation.signs 4 0xa162a132a261a231)) = box12898_14_gram86_run32 := by decide +kernel

private theorem box12898_14_gram86_run : box12898_14_gram84_right.bind (run row12898Orientation.signs 36 0xa162a132a261a23121306120321061a7a2762176a194726360326031213032106197a976a3762176a983718372632130321063b881976197b68791876187a9869786a87621767263) = box12898_14_gram86_run32 :=
  run_from_eq row12898Orientation.signs 32 4 0xa162a132a261a23121306120321061a7a2762176a194726360326031213032106197a976a3762176a983718372632130321063b881976197b68791876187a9869786a87621767263 box12898_14_gram86_run0_eq (box12898_14_gram86_run32_eq)

def box12898_14_gram86 : Tree 12 := .close 36 0xa162a132a261a23121306120321061a7a2762176a194726360326031213032106197a976a3762176a983718372632130321063b881976197b68791876187a9869786a87621767263
private theorem box12898_14_gram86_checked : box12898_14_gram86.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram84_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram86_run (by decide +kernel)

def box12898_14_gram84 : Tree 12 := .split 14 0x21303210217661977183918781a3a37672b963b8b687b38797838173 6 7 (65452796216355) box12898_14_gram85 box12898_14_gram86
private theorem box12898_14_gram84_checked : box12898_14_gram84.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram83_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram84_run box12898_14_gram84_left_eq box12898_14_gram84_right_eq box12898_14_gram85_checked box12898_14_gram86_checked

private def box12898_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram83_right.bind (run row12898Orientation.signs 23 0x632121306120321021767263603260312130321072b92176b295729572b963b86197b987b6879187618797869783))).map Grid.toRows)
private def box12898_14_gram87_run0 : Option (Grid 12) := box12898_14_gram87_run0Rows.map Grid.ofRows
private theorem box12898_14_gram87_run0_eq : (box12898_14_gram83_right.bind (run row12898Orientation.signs 23 0x632121306120321021767263603260312130321072b92176b295729572b963b86197b987b6879187618797869783)) = box12898_14_gram87_run0 := by decide +kernel

private theorem box12898_14_gram87_run : box12898_14_gram83_right.bind (run row12898Orientation.signs 23 0x632121306120321021767263603260312130321072b92176b295729572b963b86197b987b6879187618797869783) = box12898_14_gram87_run0 :=
  box12898_14_gram87_run0_eq

def box12898_14_gram87 : Tree 12 := .close 23 0x632121306120321021767263603260312130321072b92176b295729572b963b86197b987b6879187618797869783
private theorem box12898_14_gram87_checked : box12898_14_gram87.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram87_run (by decide +kernel)

def box12898_14_gram83 : Tree 12 := .split 3 0x72959786a876 7 8 (133099582109923) box12898_14_gram84 box12898_14_gram87
private theorem box12898_14_gram83_checked : box12898_14_gram83.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram83_run box12898_14_gram83_left_eq box12898_14_gram83_right_eq box12898_14_gram84_checked box12898_14_gram87_checked

private def box12898_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram82_right.bind (run row12898Orientation.signs 32 0x21a6a276a176613272a132a1a261a23121306120321061a7a2762176a19471837263213032108197a976a3762176729581a3a98372636032603163b86197b68791876187a9869786a876a376))).map Grid.toRows)
private def box12898_14_gram88_run0 : Option (Grid 12) := box12898_14_gram88_run0Rows.map Grid.ofRows
private theorem box12898_14_gram88_run0_eq : (box12898_14_gram82_right.bind (run row12898Orientation.signs 32 0x21a6a276a176613272a132a1a261a23121306120321061a7a2762176a19471837263213032108197a976a3762176729581a3a98372636032603163b86197b68791876187a9869786a876a376)) = box12898_14_gram88_run0 := by decide +kernel

private def box12898_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram88_run0.bind (run row12898Orientation.signs 6 0x21a6a276a176613272a132a1))).map Grid.toRows)
private def box12898_14_gram88_run32 : Option (Grid 12) := box12898_14_gram88_run32Rows.map Grid.ofRows
private theorem box12898_14_gram88_run32_eq : (box12898_14_gram88_run0.bind (run row12898Orientation.signs 6 0x21a6a276a176613272a132a1)) = box12898_14_gram88_run32 := by decide +kernel

private theorem box12898_14_gram88_run : box12898_14_gram82_right.bind (run row12898Orientation.signs 38 0x21a6a276a176613272a132a1a261a23121306120321061a7a2762176a19471837263213032108197a976a3762176729581a3a98372636032603163b86197b68791876187a9869786a876a376) = box12898_14_gram88_run32 :=
  run_from_eq row12898Orientation.signs 32 6 0x21a6a276a176613272a132a1a261a23121306120321061a7a2762176a19471837263213032108197a976a3762176729581a3a98372636032603163b86197b68791876187a9869786a876a376 box12898_14_gram88_run0_eq (box12898_14_gram88_run32_eq)

def box12898_14_gram88 : Tree 12 := .close 38 0x21a6a276a176613272a132a1a261a23121306120321061a7a2762176a19471837263213032108197a976a3762176729581a3a98372636032603163b86197b68791876187a9869786a876a376
private theorem box12898_14_gram88_checked : box12898_14_gram88.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram88_run (by decide +kernel)

def box12898_14_gram82 : Tree 12 := .split 11 0x619881a391839387a376978363b893b7b687b3879786 6 7 (68273906520790) box12898_14_gram83 box12898_14_gram88
private theorem box12898_14_gram82_checked : box12898_14_gram82.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram82_run box12898_14_gram82_left_eq box12898_14_gram82_right_eq box12898_14_gram83_checked box12898_14_gram88_checked

def box12898_14_gram76 : Tree 12 := .split 3 0x81a3a3766173 7 8 (127816315621542) box12898_14_gram77 box12898_14_gram82
private theorem box12898_14_gram76_checked : box12898_14_gram76.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram76_run box12898_14_gram76_left_eq box12898_14_gram76_right_eq box12898_14_gram77_checked box12898_14_gram82_checked

def box12898_14_gram66 : Tree 12 := .split 1 0x8173 6 7 (62631685911921) box12898_14_gram67 box12898_14_gram76
private theorem box12898_14_gram66_checked : box12898_14_gram66.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram66_run box12898_14_gram66_left_eq box12898_14_gram66_right_eq box12898_14_gram67_checked box12898_14_gram76_checked

private def box12898_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram65_right.bind (run row12898Orientation.signs 3 0x93b6b687b387))).map Grid.toRows)
private def box12898_14_gram89_run0 : Option (Grid 12) := box12898_14_gram89_run0Rows.map Grid.ofRows
private theorem box12898_14_gram89_run0_eq : (box12898_14_gram65_right.bind (run row12898Orientation.signs 3 0x93b6b687b387)) = box12898_14_gram89_run0 := by decide +kernel

private theorem box12898_14_gram89_run : box12898_14_gram65_right.bind (run row12898Orientation.signs 3 0x93b6b687b387) = box12898_14_gram89_run0 :=
  box12898_14_gram89_run0_eq

private def box12898_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram89_run0 0 0 6 7 (62631685911921) false).map Grid.toRows)
private def box12898_14_gram89_left : Option (Grid 12) := box12898_14_gram89_leftRows.map Grid.ofRows
private theorem box12898_14_gram89_left_eq : splitChild? row12898Orientation.signs box12898_14_gram89_run0 0 0 6 7 (62631685911921) false = box12898_14_gram89_left := by decide +kernel

private def box12898_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram89_run0 0 0 6 7 (62631685911921) true).map Grid.toRows)
private def box12898_14_gram89_right : Option (Grid 12) := box12898_14_gram89_rightRows.map Grid.ofRows
private theorem box12898_14_gram89_right_eq : splitChild? row12898Orientation.signs box12898_14_gram89_run0 0 0 6 7 (62631685911921) true = box12898_14_gram89_right := by decide +kernel

private def box12898_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram89_left.bind (run row12898Orientation.signs 3 0x937697839786))).map Grid.toRows)
private def box12898_14_gram90_run0 : Option (Grid 12) := box12898_14_gram90_run0Rows.map Grid.ofRows
private theorem box12898_14_gram90_run0_eq : (box12898_14_gram89_left.bind (run row12898Orientation.signs 3 0x937697839786)) = box12898_14_gram90_run0 := by decide +kernel

private theorem box12898_14_gram90_run : box12898_14_gram89_left.bind (run row12898Orientation.signs 3 0x937697839786) = box12898_14_gram90_run0 :=
  box12898_14_gram90_run0_eq

private def box12898_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram90_run0 0 0 7 8 (148949381575068) false).map Grid.toRows)
private def box12898_14_gram90_left : Option (Grid 12) := box12898_14_gram90_leftRows.map Grid.ofRows
private theorem box12898_14_gram90_left_eq : splitChild? row12898Orientation.signs box12898_14_gram90_run0 0 0 7 8 (148949381575068) false = box12898_14_gram90_left := by decide +kernel

private def box12898_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram90_run0 0 0 7 8 (148949381575068) true).map Grid.toRows)
private def box12898_14_gram90_right : Option (Grid 12) := box12898_14_gram90_rightRows.map Grid.ofRows
private theorem box12898_14_gram90_right_eq : splitChild? row12898Orientation.signs box12898_14_gram90_run0 0 0 7 8 (148949381575068) true = box12898_14_gram90_right := by decide +kernel

private def box12898_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram90_left.bind (run row12898Orientation.signs 8 0x91832130938663b8b687b38797838173))).map Grid.toRows)
private def box12898_14_gram91_run0 : Option (Grid 12) := box12898_14_gram91_run0Rows.map Grid.ofRows
private theorem box12898_14_gram91_run0_eq : (box12898_14_gram90_left.bind (run row12898Orientation.signs 8 0x91832130938663b8b687b38797838173)) = box12898_14_gram91_run0 := by decide +kernel

private theorem box12898_14_gram91_run : box12898_14_gram90_left.bind (run row12898Orientation.signs 8 0x91832130938663b8b687b38797838173) = box12898_14_gram91_run0 :=
  box12898_14_gram91_run0_eq

private def box12898_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram91_run0 0 0 6 7 (56989465303052) false).map Grid.toRows)
private def box12898_14_gram91_left : Option (Grid 12) := box12898_14_gram91_leftRows.map Grid.ofRows
private theorem box12898_14_gram91_left_eq : splitChild? row12898Orientation.signs box12898_14_gram91_run0 0 0 6 7 (56989465303052) false = box12898_14_gram91_left := by decide +kernel

private def box12898_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram91_run0 0 0 6 7 (56989465303052) true).map Grid.toRows)
private def box12898_14_gram91_right : Option (Grid 12) := box12898_14_gram91_rightRows.map Grid.ofRows
private theorem box12898_14_gram91_right_eq : splitChild? row12898Orientation.signs box12898_14_gram91_run0 0 0 6 7 (56989465303052) true = box12898_14_gram91_right := by decide +kernel

private def box12898_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram91_left.bind (run row12898Orientation.signs 26 0x6321213032102197928682737263613221303210217672636172213032102176619791766198729581a3617372b99786a876a376))).map Grid.toRows)
private def box12898_14_gram92_run0 : Option (Grid 12) := box12898_14_gram92_run0Rows.map Grid.ofRows
private theorem box12898_14_gram92_run0_eq : (box12898_14_gram91_left.bind (run row12898Orientation.signs 26 0x6321213032102197928682737263613221303210217672636172213032102176619791766198729581a3617372b99786a876a376)) = box12898_14_gram92_run0 := by decide +kernel

private theorem box12898_14_gram92_run : box12898_14_gram91_left.bind (run row12898Orientation.signs 26 0x6321213032102197928682737263613221303210217672636172213032102176619791766198729581a3617372b99786a876a376) = box12898_14_gram92_run0 :=
  box12898_14_gram92_run0_eq

def box12898_14_gram92 : Tree 12 := .close 26 0x6321213032102197928682737263613221303210217672636172213032102176619791766198729581a3617372b99786a876a376
private theorem box12898_14_gram92_checked : box12898_14_gram92.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram92_run (by decide +kernel)

private def box12898_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram91_right.bind (run row12898Orientation.signs 32 0x21a6a276a176a162613272a1a23121303210a2762176a194726321303210619721979187a976a3767295619481a3a983918375b963b864a8b68793876187a9869786a876a376))).map Grid.toRows)
private def box12898_14_gram93_run0 : Option (Grid 12) := box12898_14_gram93_run0Rows.map Grid.ofRows
private theorem box12898_14_gram93_run0_eq : (box12898_14_gram91_right.bind (run row12898Orientation.signs 32 0x21a6a276a176a162613272a1a23121303210a2762176a194726321303210619721979187a976a3767295619481a3a983918375b963b864a8b68793876187a9869786a876a376)) = box12898_14_gram93_run0 := by decide +kernel

private def box12898_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram93_run0.bind (run row12898Orientation.signs 3 0x21a6a276a176))).map Grid.toRows)
private def box12898_14_gram93_run32 : Option (Grid 12) := box12898_14_gram93_run32Rows.map Grid.ofRows
private theorem box12898_14_gram93_run32_eq : (box12898_14_gram93_run0.bind (run row12898Orientation.signs 3 0x21a6a276a176)) = box12898_14_gram93_run32 := by decide +kernel

private theorem box12898_14_gram93_run : box12898_14_gram91_right.bind (run row12898Orientation.signs 35 0x21a6a276a176a162613272a1a23121303210a2762176a194726321303210619721979187a976a3767295619481a3a983918375b963b864a8b68793876187a9869786a876a376) = box12898_14_gram93_run32 :=
  run_from_eq row12898Orientation.signs 32 3 0x21a6a276a176a162613272a1a23121303210a2762176a194726321303210619721979187a976a3767295619481a3a983918375b963b864a8b68793876187a9869786a876a376 box12898_14_gram93_run0_eq (box12898_14_gram93_run32_eq)

def box12898_14_gram93 : Tree 12 := .close 35 0x21a6a276a176a162613272a1a23121303210a2762176a194726321303210619721979187a976a3767295619481a3a983918375b963b864a8b68793876187a9869786a876a376
private theorem box12898_14_gram93_checked : box12898_14_gram93.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram91_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram93_run (by decide +kernel)

def box12898_14_gram91 : Tree 12 := .split 8 0x91832130938663b8b687b38797838173 6 7 (56989465303052) box12898_14_gram92 box12898_14_gram93
private theorem box12898_14_gram91_checked : box12898_14_gram91.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram91_run box12898_14_gram91_left_eq box12898_14_gram91_right_eq box12898_14_gram92_checked box12898_14_gram93_checked

private def box12898_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram90_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram94_run0 : Option (Grid 12) := box12898_14_gram94_run0Rows.map Grid.ofRows
private theorem box12898_14_gram94_run0_eq : (box12898_14_gram90_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram94_run0 := by decide +kernel

private theorem box12898_14_gram94_run : box12898_14_gram90_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram94_run0 :=
  box12898_14_gram94_run0_eq

def box12898_14_gram94 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram94_checked : box12898_14_gram94.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram94_run (by decide +kernel)

def box12898_14_gram90 : Tree 12 := .split 3 0x937697839786 7 8 (148949381575068) box12898_14_gram91 box12898_14_gram94
private theorem box12898_14_gram90_checked : box12898_14_gram90.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram90_run box12898_14_gram90_left_eq box12898_14_gram90_right_eq box12898_14_gram91_checked box12898_14_gram94_checked

private def box12898_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram89_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram95_run0 : Option (Grid 12) := box12898_14_gram95_run0Rows.map Grid.ofRows
private theorem box12898_14_gram95_run0_eq : (box12898_14_gram89_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram95_run0 := by decide +kernel

private theorem box12898_14_gram95_run : box12898_14_gram89_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram95_run0 :=
  box12898_14_gram95_run0_eq

def box12898_14_gram95 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram95_checked : box12898_14_gram95.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram95_run (by decide +kernel)

def box12898_14_gram89 : Tree 12 := .split 3 0x93b6b687b387 6 7 (62631685911921) box12898_14_gram90 box12898_14_gram95
private theorem box12898_14_gram89_checked : box12898_14_gram89.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram89_run box12898_14_gram89_left_eq box12898_14_gram89_right_eq box12898_14_gram90_checked box12898_14_gram95_checked

def box12898_14_gram65 : Tree 12 := .split 1 0x7263 7 8 (138382848598305) box12898_14_gram66 box12898_14_gram89
theorem box12898_14_gram65_checked : box12898_14_gram65.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram65_run box12898_14_gram65_left_eq box12898_14_gram65_right_eq box12898_14_gram66_checked box12898_14_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
