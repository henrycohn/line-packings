module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_13_gram104_run : box30328_13_gram103_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram103_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram103_left

private def box30328_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram103_left 0 0 5 7 (-162498837854569) false).map Grid.toRows)
private def box30328_13_gram104_left : Option (Grid 12) := box30328_13_gram104_leftRows.map Grid.ofRows
private theorem box30328_13_gram104_left_eq : splitChild? row30328Orientation.signs box30328_13_gram103_left 0 0 5 7 (-162498837854569) false = box30328_13_gram104_left := by decide +kernel

private def box30328_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram103_left 0 0 5 7 (-162498837854569) true).map Grid.toRows)
private def box30328_13_gram104_right : Option (Grid 12) := box30328_13_gram104_rightRows.map Grid.ofRows
private theorem box30328_13_gram104_right_eq : splitChild? row30328Orientation.signs box30328_13_gram103_left 0 0 5 7 (-162498837854569) true = box30328_13_gram104_right := by decide +kernel

private def box30328_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram104_left.bind (run row30328Orientation.signs 32 0x72b5a1b5b2a5ba70b052a051a1b5b2a5ba706072b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a07272a0b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram105_run0 : Option (Grid 12) := box30328_13_gram105_run0Rows.map Grid.ofRows
private theorem box30328_13_gram105_run0_eq : (box30328_13_gram104_left.bind (run row30328Orientation.signs 32 0x72b5a1b5b2a5ba70b052a051a1b5b2a5ba706072b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a07272a0b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_13_gram105_run0 := by decide +kernel

private def box30328_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram105_run0.bind (run row30328Orientation.signs 3 0x72b5a1b5b2a5))).map Grid.toRows)
private def box30328_13_gram105_run32 : Option (Grid 12) := box30328_13_gram105_run32Rows.map Grid.ofRows
private theorem box30328_13_gram105_run32_eq : (box30328_13_gram105_run0.bind (run row30328Orientation.signs 3 0x72b5a1b5b2a5)) = box30328_13_gram105_run32 := by decide +kernel

private theorem box30328_13_gram105_run : box30328_13_gram104_left.bind (run row30328Orientation.signs 35 0x72b5a1b5b2a5ba70b052a051a1b5b2a5ba706072b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a07272a0b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_13_gram105_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x72b5a1b5b2a5ba70b052a051a1b5b2a5ba706072b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a07272a0b0a5a072b052a05172b5a1b5b2a5ba75 box30328_13_gram105_run0_eq (box30328_13_gram105_run32_eq)

private def box30328_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram105_run32 0 0 0 5 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram105_left : Option (Grid 12) := box30328_13_gram105_leftRows.map Grid.ofRows
private theorem box30328_13_gram105_left_eq : splitChild? row30328Orientation.signs box30328_13_gram105_run32 0 0 0 5 (136710626180799) false = box30328_13_gram105_left := by decide +kernel

private def box30328_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram105_run32 0 0 0 5 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram105_right : Option (Grid 12) := box30328_13_gram105_rightRows.map Grid.ofRows
private theorem box30328_13_gram105_right_eq : splitChild? row30328Orientation.signs box30328_13_gram105_run32 0 0 0 5 (136710626180799) true = box30328_13_gram105_right := by decide +kernel

private def box30328_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram105_left.bind (run row30328Orientation.signs 32 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a570a565a290a2a672a0726072b052b271a051a1b0ba70a670a27092a672b571a5b0a5b052b271a05172a0ba70a120712071a5a672a0726072b052a05172a02150))).map Grid.toRows)
private def box30328_13_gram106_run0 : Option (Grid 12) := box30328_13_gram106_run0Rows.map Grid.ofRows
private theorem box30328_13_gram106_run0_eq : (box30328_13_gram105_left.bind (run row30328Orientation.signs 32 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a570a565a290a2a672a0726072b052b271a051a1b0ba70a670a27092a672b571a5b0a5b052b271a05172a0ba70a120712071a5a672a0726072b052a05172a02150)) = box30328_13_gram106_run0 := by decide +kernel

private def box30328_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram106_run0.bind (run row30328Orientation.signs 32 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a5))).map Grid.toRows)
private def box30328_13_gram106_run32 : Option (Grid 12) := box30328_13_gram106_run32Rows.map Grid.ofRows
private theorem box30328_13_gram106_run32_eq : (box30328_13_gram106_run0.bind (run row30328Orientation.signs 32 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a5)) = box30328_13_gram106_run32 := by decide +kernel

private def box30328_13_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram106_run32.bind (run row30328Orientation.signs 25 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b7))).map Grid.toRows)
private def box30328_13_gram106_run64 : Option (Grid 12) := box30328_13_gram106_run64Rows.map Grid.ofRows
private theorem box30328_13_gram106_run64_eq : (box30328_13_gram106_run32.bind (run row30328Orientation.signs 25 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b7)) = box30328_13_gram106_run64 := by decide +kernel

private theorem box30328_13_gram106_run : box30328_13_gram105_left.bind (run row30328Orientation.signs 89 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a570a565a290a2a672a0726072b052b271a051a1b0ba70a670a27092a672b571a5b0a5b052b271a05172a0ba70a120712071a5a672a0726072b052a05172a02150) = box30328_13_gram106_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a570a565a290a2a672a0726072b052b271a051a1b0ba70a670a27092a672b571a5b0a5b052b271a05172a0ba70a120712071a5a672a0726072b052a05172a02150 box30328_13_gram106_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a5 box30328_13_gram106_run32_eq (box30328_13_gram106_run64_eq))

def box30328_13_gram106 : Tree 12 := .close 89 0x9184985393a2a3729372537291729762927176b071b097a095a093a072a032a0a370a270b17091702170215075ba53b781b795a790a750a79276907672b571a570a5ba75876597a2b3a290a26572a3729172a0726072b07165b071b097a075a072a0ba70a2703270217092a672b571a5b0a570a565a290a2a672a0726072b052b271a051a1b0ba70a670a27092a672b571a5b0a5b052b271a05172a0ba70a120712071a5a672a0726072b052a05172a02150
private theorem box30328_13_gram106_checked : box30328_13_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram105_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram106_run (by decide +kernel)

private def box30328_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram105_right.bind (run row30328Orientation.signs 32 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670712072b5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712071a5b0a5a072b052a051405172a021506120))).map Grid.toRows)
private def box30328_13_gram107_run0 : Option (Grid 12) := box30328_13_gram107_run0Rows.map Grid.ofRows
private theorem box30328_13_gram107_run0_eq : (box30328_13_gram105_right.bind (run row30328Orientation.signs 32 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670712072b5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712071a5b0a5a072b052a051405172a021506120)) = box30328_13_gram107_run0 := by decide +kernel

private def box30328_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram107_run0.bind (run row30328Orientation.signs 32 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670))).map Grid.toRows)
private def box30328_13_gram107_run32 : Option (Grid 12) := box30328_13_gram107_run32Rows.map Grid.ofRows
private theorem box30328_13_gram107_run32_eq : (box30328_13_gram107_run0.bind (run row30328Orientation.signs 32 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670)) = box30328_13_gram107_run32 := by decide +kernel

private def box30328_13_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram107_run32.bind (run row30328Orientation.signs 32 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170))).map Grid.toRows)
private def box30328_13_gram107_run64 : Option (Grid 12) := box30328_13_gram107_run64Rows.map Grid.ofRows
private theorem box30328_13_gram107_run64_eq : (box30328_13_gram107_run32.bind (run row30328Orientation.signs 32 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170)) = box30328_13_gram107_run64 := by decide +kernel

private def box30328_13_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram107_run64.bind (run row30328Orientation.signs 6 0x409690766472607290716071))).map Grid.toRows)
private def box30328_13_gram107_run96 : Option (Grid 12) := box30328_13_gram107_run96Rows.map Grid.ofRows
private theorem box30328_13_gram107_run96_eq : (box30328_13_gram107_run64.bind (run row30328Orientation.signs 6 0x409690766472607290716071)) = box30328_13_gram107_run96 := by decide +kernel

private theorem box30328_13_gram107_run : box30328_13_gram105_right.bind (run row30328Orientation.signs 102 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670712072b5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712071a5b0a5a072b052a051405172a021506120) = box30328_13_gram107_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670712072b5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712071a5b0a5a072b052a051405172a021506120 box30328_13_gram107_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670 box30328_13_gram107_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170 box30328_13_gram107_run64_eq (box30328_13_gram107_run96_eq)))

def box30328_13_gram107 : Tree 12 := .close 102 0x4096907664726072907160714061904174b097a0421021ba64a942a961a940a990a790a69276907672b571a590a270a2a67291726172a451a051a6b076b0a1b071b097a072a0ba70a270b170741075ba90a270a2a0726072b052b271b071a051a1b071b072a0ba70a270b170ba5090a792a672b571a5b0a5a672a072b052b271a051a1b071b072a0ba70a670712072b5b0a5a0726072b052b271a051a1b072a0ba70712072b571a5b0a5a072b052b271a051a1b072a0ba70712071a5b0a5a072b052a051405172a021506120
private theorem box30328_13_gram107_checked : box30328_13_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram107_run (by decide +kernel)

def box30328_13_gram105 : Tree 12 := .split 35 0x72b5a1b5b2a5ba70b052a051a1b5b2a5ba706072b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70b052a051a1b5b2a5ba70a07272a0b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (136710626180799) box30328_13_gram106 box30328_13_gram107
private theorem box30328_13_gram105_checked : box30328_13_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram105_run box30328_13_gram105_left_eq box30328_13_gram105_right_eq box30328_13_gram106_checked box30328_13_gram107_checked

private def box30328_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram104_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_13_gram108_run0 : Option (Grid 12) := box30328_13_gram108_run0Rows.map Grid.ofRows
private theorem box30328_13_gram108_run0_eq : (box30328_13_gram104_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_13_gram108_run0 := by decide +kernel

private theorem box30328_13_gram108_run : box30328_13_gram104_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_13_gram108_run0 :=
  box30328_13_gram108_run0_eq

private def box30328_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram108_run0 0 0 0 5 (136710626180799) false).map Grid.toRows)
private def box30328_13_gram108_left : Option (Grid 12) := box30328_13_gram108_leftRows.map Grid.ofRows
private theorem box30328_13_gram108_left_eq : splitChild? row30328Orientation.signs box30328_13_gram108_run0 0 0 0 5 (136710626180799) false = box30328_13_gram108_left := by decide +kernel

private def box30328_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram108_run0 0 0 0 5 (136710626180799) true).map Grid.toRows)
private def box30328_13_gram108_right : Option (Grid 12) := box30328_13_gram108_rightRows.map Grid.ofRows
private theorem box30328_13_gram108_right_eq : splitChild? row30328Orientation.signs box30328_13_gram108_run0 0 0 0 5 (136710626180799) true = box30328_13_gram108_right := by decide +kernel

private def box30328_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram108_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_13_gram109_run0 : Option (Grid 12) := box30328_13_gram109_run0Rows.map Grid.ofRows
private theorem box30328_13_gram109_run0_eq : (box30328_13_gram108_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_13_gram109_run0 := by decide +kernel

private theorem box30328_13_gram109_run : box30328_13_gram108_left.bind (run row30328Orientation.signs 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_13_gram109_run0 :=
  box30328_13_gram109_run0_eq

def box30328_13_gram109 : Tree 12 := .close 11 0xa051a120a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_13_gram109_checked : box30328_13_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram108_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram109_run (by decide +kernel)

private def box30328_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram108_right.bind (run row30328Orientation.signs 9 0x72a0a0b5a05172b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_13_gram110_run0 : Option (Grid 12) := box30328_13_gram110_run0Rows.map Grid.ofRows
private theorem box30328_13_gram110_run0_eq : (box30328_13_gram108_right.bind (run row30328Orientation.signs 9 0x72a0a0b5a05172b571a5a152b052b2512150)) = box30328_13_gram110_run0 := by decide +kernel

private theorem box30328_13_gram110_run : box30328_13_gram108_right.bind (run row30328Orientation.signs 9 0x72a0a0b5a05172b571a5a152b052b2512150) = box30328_13_gram110_run0 :=
  box30328_13_gram110_run0_eq

private def box30328_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram110_run0 0 0 0 7 (43826215105809) false).map Grid.toRows)
private def box30328_13_gram110_left : Option (Grid 12) := box30328_13_gram110_leftRows.map Grid.ofRows
private theorem box30328_13_gram110_left_eq : splitChild? row30328Orientation.signs box30328_13_gram110_run0 0 0 0 7 (43826215105809) false = box30328_13_gram110_left := by decide +kernel

private def box30328_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram110_run0 0 0 0 7 (43826215105809) true).map Grid.toRows)
private def box30328_13_gram110_right : Option (Grid 12) := box30328_13_gram110_rightRows.map Grid.ofRows
private theorem box30328_13_gram110_right_eq : splitChild? row30328Orientation.signs box30328_13_gram110_run0 0 0 0 7 (43826215105809) true = box30328_13_gram110_right := by decide +kernel

private def box30328_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram110_left.bind (run row30328Orientation.signs 11 0x20a772b5a075a051a120b2107210a0b7b0a7a0727120))).map Grid.toRows)
private def box30328_13_gram111_run0 : Option (Grid 12) := box30328_13_gram111_run0Rows.map Grid.ofRows
private theorem box30328_13_gram111_run0_eq : (box30328_13_gram110_left.bind (run row30328Orientation.signs 11 0x20a772b5a075a051a120b2107210a0b7b0a7a0727120)) = box30328_13_gram111_run0 := by decide +kernel

private theorem box30328_13_gram111_run : box30328_13_gram110_left.bind (run row30328Orientation.signs 11 0x20a772b5a075a051a120b2107210a0b7b0a7a0727120) = box30328_13_gram111_run0 :=
  box30328_13_gram111_run0_eq

def box30328_13_gram111 : Tree 12 := .close 11 0x20a772b5a075a051a120b2107210a0b7b0a7a0727120
private theorem box30328_13_gram111_checked : box30328_13_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram111_run (by decide +kernel)

private theorem box30328_13_gram112_run : box30328_13_gram110_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram110_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram110_right

private def box30328_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram110_right 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram112_left : Option (Grid 12) := box30328_13_gram112_leftRows.map Grid.ofRows
private theorem box30328_13_gram112_left_eq : splitChild? row30328Orientation.signs box30328_13_gram110_right 0 0 5 7 (-140561289538332) false = box30328_13_gram112_left := by decide +kernel

private def box30328_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram110_right 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram112_right : Option (Grid 12) := box30328_13_gram112_rightRows.map Grid.ofRows
private theorem box30328_13_gram112_right_eq : splitChild? row30328Orientation.signs box30328_13_gram110_right 0 0 5 7 (-140561289538332) true = box30328_13_gram112_right := by decide +kernel

private def box30328_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram112_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram113_run0 : Option (Grid 12) := box30328_13_gram113_run0Rows.map Grid.ofRows
private theorem box30328_13_gram113_run0_eq : (box30328_13_gram112_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_13_gram113_run0 := by decide +kernel

private theorem box30328_13_gram113_run : box30328_13_gram112_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_13_gram113_run0 :=
  box30328_13_gram113_run0_eq

def box30328_13_gram113 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_13_gram113_checked : box30328_13_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram113_run (by decide +kernel)

private def box30328_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram112_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram114_run0 : Option (Grid 12) := box30328_13_gram114_run0Rows.map Grid.ofRows
private theorem box30328_13_gram114_run0_eq : (box30328_13_gram112_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_13_gram114_run0 := by decide +kernel

private theorem box30328_13_gram114_run : box30328_13_gram112_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_13_gram114_run0 :=
  box30328_13_gram114_run0_eq

def box30328_13_gram114 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_13_gram114_checked : box30328_13_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram114_run (by decide +kernel)

def box30328_13_gram112 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram113 box30328_13_gram114
private theorem box30328_13_gram112_checked : box30328_13_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram112_run box30328_13_gram112_left_eq box30328_13_gram112_right_eq box30328_13_gram113_checked box30328_13_gram114_checked

def box30328_13_gram110 : Tree 12 := .split 9 0x72a0a0b5a05172b571a5a152b052b2512150 0 7 (43826215105809) box30328_13_gram111 box30328_13_gram112
private theorem box30328_13_gram110_checked : box30328_13_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram110_run box30328_13_gram110_left_eq box30328_13_gram110_right_eq box30328_13_gram111_checked box30328_13_gram112_checked

def box30328_13_gram108 : Tree 12 := .split 2 0xa1b5ba75 0 5 (136710626180799) box30328_13_gram109 box30328_13_gram110
private theorem box30328_13_gram108_checked : box30328_13_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram108_run box30328_13_gram108_left_eq box30328_13_gram108_right_eq box30328_13_gram109_checked box30328_13_gram110_checked

def box30328_13_gram104 : Tree 12 := .split 0 0x0 5 7 (-162498837854569) box30328_13_gram105 box30328_13_gram108
theorem box30328_13_gram104_checked : box30328_13_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram104_run box30328_13_gram104_left_eq box30328_13_gram104_right_eq box30328_13_gram105_checked box30328_13_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
