module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram282_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram316_run0 : Option (Grid 12) := box30328_29_gram316_run0Rows.map Grid.ofRows
private theorem box30328_29_gram316_run0_eq : (box30328_29_gram282_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_29_gram316_run0 := by decide +kernel

private theorem box30328_29_gram316_run : box30328_29_gram282_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_29_gram316_run0 :=
  box30328_29_gram316_run0_eq

private def box30328_29_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram316_run0 0 0 0 5 (130578416770589) false).map Grid.toRows)
private def box30328_29_gram316_left : Option (Grid 12) := box30328_29_gram316_leftRows.map Grid.ofRows
private theorem box30328_29_gram316_left_eq : splitChild? row30328Orientation.signs box30328_29_gram316_run0 0 0 0 5 (130578416770589) false = box30328_29_gram316_left := by decide +kernel

private def box30328_29_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram316_run0 0 0 0 5 (130578416770589) true).map Grid.toRows)
private def box30328_29_gram316_right : Option (Grid 12) := box30328_29_gram316_rightRows.map Grid.ofRows
private theorem box30328_29_gram316_right_eq : splitChild? row30328Orientation.signs box30328_29_gram316_run0 0 0 0 5 (130578416770589) true = box30328_29_gram316_right := by decide +kernel

private def box30328_29_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram316_left.bind (run row30328Orientation.signs 23 0x31b7b3a0a372b071a05132707120721072b571a5a172a072b052b271b0a772b571a5a172b27171207210a0512150))).map Grid.toRows)
private def box30328_29_gram317_run0 : Option (Grid 12) := box30328_29_gram317_run0Rows.map Grid.ofRows
private theorem box30328_29_gram317_run0_eq : (box30328_29_gram316_left.bind (run row30328Orientation.signs 23 0x31b7b3a0a372b071a05132707120721072b571a5a172a072b052b271b0a772b571a5a172b27171207210a0512150)) = box30328_29_gram317_run0 := by decide +kernel

private theorem box30328_29_gram317_run : box30328_29_gram316_left.bind (run row30328Orientation.signs 23 0x31b7b3a0a372b071a05132707120721072b571a5a172a072b052b271b0a772b571a5a172b27171207210a0512150) = box30328_29_gram317_run0 :=
  box30328_29_gram317_run0_eq

private def box30328_29_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram317_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram317_left : Option (Grid 12) := box30328_29_gram317_leftRows.map Grid.ofRows
private theorem box30328_29_gram317_left_eq : splitChild? row30328Orientation.signs box30328_29_gram317_run0 0 0 0 7 (85577842500922) false = box30328_29_gram317_left := by decide +kernel

private def box30328_29_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram317_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram317_right : Option (Grid 12) := box30328_29_gram317_rightRows.map Grid.ofRows
private theorem box30328_29_gram317_right_eq : splitChild? row30328Orientation.signs box30328_29_gram317_run0 0 0 0 7 (85577842500922) true = box30328_29_gram317_right := by decide +kernel

private def box30328_29_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram317_left.bind (run row30328Orientation.signs 3 0x517071507120))).map Grid.toRows)
private def box30328_29_gram318_run0 : Option (Grid 12) := box30328_29_gram318_run0Rows.map Grid.ofRows
private theorem box30328_29_gram318_run0_eq : (box30328_29_gram317_left.bind (run row30328Orientation.signs 3 0x517071507120)) = box30328_29_gram318_run0 := by decide +kernel

private theorem box30328_29_gram318_run : box30328_29_gram317_left.bind (run row30328Orientation.signs 3 0x517071507120) = box30328_29_gram318_run0 :=
  box30328_29_gram318_run0_eq

def box30328_29_gram318 : Tree 12 := .close 3 0x517071507120
private theorem box30328_29_gram318_checked : box30328_29_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram318_run (by decide +kernel)

private def box30328_29_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram317_right.bind (run row30328Orientation.signs 4 0x321053b7b3703170))).map Grid.toRows)
private def box30328_29_gram319_run0 : Option (Grid 12) := box30328_29_gram319_run0Rows.map Grid.ofRows
private theorem box30328_29_gram319_run0_eq : (box30328_29_gram317_right.bind (run row30328Orientation.signs 4 0x321053b7b3703170)) = box30328_29_gram319_run0 := by decide +kernel

private theorem box30328_29_gram319_run : box30328_29_gram317_right.bind (run row30328Orientation.signs 4 0x321053b7b3703170) = box30328_29_gram319_run0 :=
  box30328_29_gram319_run0_eq

private def box30328_29_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram319_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram319_left : Option (Grid 12) := box30328_29_gram319_leftRows.map Grid.ofRows
private theorem box30328_29_gram319_left_eq : splitChild? row30328Orientation.signs box30328_29_gram319_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram319_left := by decide +kernel

private def box30328_29_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram319_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram319_right : Option (Grid 12) := box30328_29_gram319_rightRows.map Grid.ofRows
private theorem box30328_29_gram319_right_eq : splitChild? row30328Orientation.signs box30328_29_gram319_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram319_right := by decide +kernel

private def box30328_29_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram319_left.bind (run row30328Orientation.signs 32 0x807380528576827676858765658382535382867287328532653263b882b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5b275a17582738753))).map Grid.toRows)
private def box30328_29_gram320_run0 : Option (Grid 12) := box30328_29_gram320_run0Rows.map Grid.ofRows
private theorem box30328_29_gram320_run0_eq : (box30328_29_gram319_left.bind (run row30328Orientation.signs 32 0x807380528576827676858765658382535382867287328532653263b882b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5b275a17582738753)) = box30328_29_gram320_run0 := by decide +kernel

private def box30328_29_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram320_run0.bind (run row30328Orientation.signs 5 0x80738052857682767685))).map Grid.toRows)
private def box30328_29_gram320_run32 : Option (Grid 12) := box30328_29_gram320_run32Rows.map Grid.ofRows
private theorem box30328_29_gram320_run32_eq : (box30328_29_gram320_run0.bind (run row30328Orientation.signs 5 0x80738052857682767685)) = box30328_29_gram320_run32 := by decide +kernel

private theorem box30328_29_gram320_run : box30328_29_gram319_left.bind (run row30328Orientation.signs 37 0x807380528576827676858765658382535382867287328532653263b882b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5b275a17582738753) = box30328_29_gram320_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x807380528576827676858765658382535382867287328532653263b882b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5b275a17582738753 box30328_29_gram320_run0_eq (box30328_29_gram320_run32_eq)

def box30328_29_gram320 : Tree 12 := .close 37 0x807380528576827676858765658382535382867287328532653263b882b686538253637265b05320321063b88673875363726072b07131707120721053b772b571a5b275a17582738753
private theorem box30328_29_gram320_checked : box30328_29_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram319_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram320_run (by decide +kernel)

private def box30328_29_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram319_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075))).map Grid.toRows)
private def box30328_29_gram321_run0 : Option (Grid 12) := box30328_29_gram321_run0Rows.map Grid.ofRows
private theorem box30328_29_gram321_run0_eq : (box30328_29_gram319_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075)) = box30328_29_gram321_run0 := by decide +kernel

private theorem box30328_29_gram321_run : box30328_29_gram319_right.bind (run row30328Orientation.signs 4 0xb0a5ba75b075a075) = box30328_29_gram321_run0 :=
  box30328_29_gram321_run0_eq

def box30328_29_gram321 : Tree 12 := .close 4 0xb0a5ba75b075a075
private theorem box30328_29_gram321_checked : box30328_29_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram319_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram321_run (by decide +kernel)

def box30328_29_gram319 : Tree 12 := .split 4 0x321053b7b3703170 5 7 (-179373169228637) box30328_29_gram320 box30328_29_gram321
private theorem box30328_29_gram319_checked : box30328_29_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram317_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram319_run box30328_29_gram319_left_eq box30328_29_gram319_right_eq box30328_29_gram320_checked box30328_29_gram321_checked

def box30328_29_gram317 : Tree 12 := .split 23 0x31b7b3a0a372b071a05132707120721072b571a5a172a072b052b271b0a772b571a5a172b27171207210a0512150 0 7 (85577842500922) box30328_29_gram318 box30328_29_gram319
private theorem box30328_29_gram317_checked : box30328_29_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram317_run box30328_29_gram317_left_eq box30328_29_gram317_right_eq box30328_29_gram318_checked box30328_29_gram319_checked

private def box30328_29_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram316_right.bind (run row30328Orientation.signs 32 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052b271b071a05171b03270721072b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b5b0a5b0524251a0512150))).map Grid.toRows)
private def box30328_29_gram322_run0 : Option (Grid 12) := box30328_29_gram322_run0Rows.map Grid.ofRows
private theorem box30328_29_gram322_run0_eq : (box30328_29_gram316_right.bind (run row30328Orientation.signs 32 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052b271b071a05171b03270721072b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b5b0a5b0524251a0512150)) = box30328_29_gram322_run0 := by decide +kernel

private def box30328_29_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram322_run0.bind (run row30328Orientation.signs 13 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052))).map Grid.toRows)
private def box30328_29_gram322_run32 : Option (Grid 12) := box30328_29_gram322_run32Rows.map Grid.ofRows
private theorem box30328_29_gram322_run32_eq : (box30328_29_gram322_run0.bind (run row30328Orientation.signs 13 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052)) = box30328_29_gram322_run32 := by decide +kernel

private theorem box30328_29_gram322_run : box30328_29_gram316_right.bind (run row30328Orientation.signs 45 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052b271b071a05171b03270721072b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b5b0a5b0524251a0512150) = box30328_29_gram322_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052b271b071a05171b03270721072b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b5b0a5b0524251a0512150 box30328_29_gram322_run0_eq (box30328_29_gram322_run32_eq)

private def box30328_29_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram322_run32 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram322_left : Option (Grid 12) := box30328_29_gram322_leftRows.map Grid.ofRows
private theorem box30328_29_gram322_left_eq : splitChild? row30328Orientation.signs box30328_29_gram322_run32 0 0 0 7 (85577842500922) false = box30328_29_gram322_left := by decide +kernel

private def box30328_29_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram322_run32 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram322_right : Option (Grid 12) := box30328_29_gram322_rightRows.map Grid.ofRows
private theorem box30328_29_gram322_right_eq : splitChild? row30328Orientation.signs box30328_29_gram322_run32 0 0 0 7 (85577842500922) true = box30328_29_gram322_right := by decide +kernel

private def box30328_29_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram322_left.bind (run row30328Orientation.signs 32 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0531043b831b7867382738753a253a3726372a07260726052b07176b065b071b072a0b370b41053103210a8b5a072607274b1b071ba70a270b170317071207210))).map Grid.toRows)
private def box30328_29_gram323_run0 : Option (Grid 12) := box30328_29_gram323_run0Rows.map Grid.ofRows
private theorem box30328_29_gram323_run0_eq : (box30328_29_gram322_left.bind (run row30328Orientation.signs 32 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0531043b831b7867382738753a253a3726372a07260726052b07176b065b071b072a0b370b41053103210a8b5a072607274b1b071ba70a270b170317071207210)) = box30328_29_gram323_run0 := by decide +kernel

private def box30328_29_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram323_run0.bind (run row30328Orientation.signs 32 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0))).map Grid.toRows)
private def box30328_29_gram323_run32 : Option (Grid 12) := box30328_29_gram323_run32Rows.map Grid.ofRows
private theorem box30328_29_gram323_run32_eq : (box30328_29_gram323_run0.bind (run row30328Orientation.signs 32 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0)) = box30328_29_gram323_run32 := by decide +kernel

private def box30328_29_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram323_run32.bind (run row30328Orientation.signs 31 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b86587))).map Grid.toRows)
private def box30328_29_gram323_run64 : Option (Grid 12) := box30328_29_gram323_run64Rows.map Grid.ofRows
private theorem box30328_29_gram323_run64_eq : (box30328_29_gram323_run32.bind (run row30328Orientation.signs 31 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b86587)) = box30328_29_gram323_run64 := by decide +kernel

private theorem box30328_29_gram323_run : box30328_29_gram322_left.bind (run row30328Orientation.signs 95 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0531043b831b7867382738753a253a3726372a07260726052b07176b065b071b072a0b370b41053103210a8b5a072607274b1b071ba70a270b170317071207210) = box30328_29_gram323_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0531043b831b7867382738753a253a3726372a07260726052b07176b065b071b072a0b370b41053103210a8b5a072607274b1b071ba70a270b170317071207210 box30328_29_gram323_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0 box30328_29_gram323_run32_eq (box30328_29_gram323_run64_eq))

def box30328_29_gram323 : Tree 12 := .close 95 0x6431316064a961a9638591848653a48253829872a67263729172617281526052a8328732853265324271a6b076b071b097a072a074808130a12063b8658782768765658374838073a853a253825390a253828672a372a0726072805260528732653263b882b692a687658653a2538253a672a37263724031a6b076b065b0531043b831b7867382738753a253a3726372a07260726052b07176b065b071b072a0b370b41053103210a8b5a072607274b1b071ba70a270b170317071207210
private theorem box30328_29_gram323_checked : box30328_29_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram322_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram323_run (by decide +kernel)

private def box30328_29_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram322_right.bind (run row30328Orientation.signs 5 0x53103210317031b7b370))).map Grid.toRows)
private def box30328_29_gram324_run0 : Option (Grid 12) := box30328_29_gram324_run0Rows.map Grid.ofRows
private theorem box30328_29_gram324_run0_eq : (box30328_29_gram322_right.bind (run row30328Orientation.signs 5 0x53103210317031b7b370)) = box30328_29_gram324_run0 := by decide +kernel

private theorem box30328_29_gram324_run : box30328_29_gram322_right.bind (run row30328Orientation.signs 5 0x53103210317031b7b370) = box30328_29_gram324_run0 :=
  box30328_29_gram324_run0_eq

private def box30328_29_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram324_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram324_left : Option (Grid 12) := box30328_29_gram324_leftRows.map Grid.ofRows
private theorem box30328_29_gram324_left_eq : splitChild? row30328Orientation.signs box30328_29_gram324_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram324_left := by decide +kernel

private def box30328_29_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram324_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram324_right : Option (Grid 12) := box30328_29_gram324_rightRows.map Grid.ofRows
private theorem box30328_29_gram324_right_eq : splitChild? row30328Orientation.signs box30328_29_gram324_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram324_right := by decide +kernel

private def box30328_29_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram324_left.bind (run row30328Orientation.signs 32 0x8752873272868276768572858653825353826372873276328532653263b8658782768672873282b68653825363b853b765b086a065a072a0b37053103210a853a253a672a3726372a0726072b0713170a8b753b772b571a5827380738753))).map Grid.toRows)
private def box30328_29_gram325_run0 : Option (Grid 12) := box30328_29_gram325_run0Rows.map Grid.ofRows
private theorem box30328_29_gram325_run0_eq : (box30328_29_gram324_left.bind (run row30328Orientation.signs 32 0x8752873272868276768572858653825353826372873276328532653263b8658782768672873282b68653825363b853b765b086a065a072a0b37053103210a853a253a672a3726372a0726072b0713170a8b753b772b571a5827380738753)) = box30328_29_gram325_run0 := by decide +kernel

private def box30328_29_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram325_run0.bind (run row30328Orientation.signs 15 0x8752873272868276768572858653825353826372873276328532653263b8))).map Grid.toRows)
private def box30328_29_gram325_run32 : Option (Grid 12) := box30328_29_gram325_run32Rows.map Grid.ofRows
private theorem box30328_29_gram325_run32_eq : (box30328_29_gram325_run0.bind (run row30328Orientation.signs 15 0x8752873272868276768572858653825353826372873276328532653263b8)) = box30328_29_gram325_run32 := by decide +kernel

private theorem box30328_29_gram325_run : box30328_29_gram324_left.bind (run row30328Orientation.signs 47 0x8752873272868276768572858653825353826372873276328532653263b8658782768672873282b68653825363b853b765b086a065a072a0b37053103210a853a253a672a3726372a0726072b0713170a8b753b772b571a5827380738753) = box30328_29_gram325_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8752873272868276768572858653825353826372873276328532653263b8658782768672873282b68653825363b853b765b086a065a072a0b37053103210a853a253a672a3726372a0726072b0713170a8b753b772b571a5827380738753 box30328_29_gram325_run0_eq (box30328_29_gram325_run32_eq)

def box30328_29_gram325 : Tree 12 := .close 47 0x8752873272868276768572858653825353826372873276328532653263b8658782768672873282b68653825363b853b765b086a065a072a0b37053103210a853a253a672a3726372a0726072b0713170a8b753b772b571a5827380738753
private theorem box30328_29_gram325_checked : box30328_29_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram324_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram325_run (by decide +kernel)

private def box30328_29_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram324_right.bind (run row30328Orientation.signs 32 0x807676856085867587656583807385638653538263728762605287327632653263b882b66583865382536572637265b05310321063b886738273875363a263726072b07131707120721053b7a2b572b5b1a571a5ba75b275a175))).map Grid.toRows)
private def box30328_29_gram326_run0 : Option (Grid 12) := box30328_29_gram326_run0Rows.map Grid.ofRows
private theorem box30328_29_gram326_run0_eq : (box30328_29_gram324_right.bind (run row30328Orientation.signs 32 0x807676856085867587656583807385638653538263728762605287327632653263b882b66583865382536572637265b05310321063b886738273875363a263726072b07131707120721053b7a2b572b5b1a571a5ba75b275a175)) = box30328_29_gram326_run0 := by decide +kernel

private def box30328_29_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram326_run0.bind (run row30328Orientation.signs 13 0x8076768560858675876565838073856386535382637287626052))).map Grid.toRows)
private def box30328_29_gram326_run32 : Option (Grid 12) := box30328_29_gram326_run32Rows.map Grid.ofRows
private theorem box30328_29_gram326_run32_eq : (box30328_29_gram326_run0.bind (run row30328Orientation.signs 13 0x8076768560858675876565838073856386535382637287626052)) = box30328_29_gram326_run32 := by decide +kernel

private theorem box30328_29_gram326_run : box30328_29_gram324_right.bind (run row30328Orientation.signs 45 0x807676856085867587656583807385638653538263728762605287327632653263b882b66583865382536572637265b05310321063b886738273875363a263726072b07131707120721053b7a2b572b5b1a571a5ba75b275a175) = box30328_29_gram326_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x807676856085867587656583807385638653538263728762605287327632653263b882b66583865382536572637265b05310321063b886738273875363a263726072b07131707120721053b7a2b572b5b1a571a5ba75b275a175 box30328_29_gram326_run0_eq (box30328_29_gram326_run32_eq)

def box30328_29_gram326 : Tree 12 := .close 45 0x807676856085867587656583807385638653538263728762605287327632653263b882b66583865382536572637265b05310321063b886738273875363a263726072b07131707120721053b7a2b572b5b1a571a5ba75b275a175
private theorem box30328_29_gram326_checked : box30328_29_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram324_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram326_run (by decide +kernel)

def box30328_29_gram324 : Tree 12 := .split 5 0x53103210317031b7b370 5 7 (-179373169228637) box30328_29_gram325 box30328_29_gram326
private theorem box30328_29_gram324_checked : box30328_29_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram322_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram324_run box30328_29_gram324_left_eq box30328_29_gram324_right_eq box30328_29_gram325_checked box30328_29_gram326_checked

def box30328_29_gram322 : Tree 12 := .split 45 0xb3a031b7a372b3a032a0a37271b072a032a072b5a372a072b052b271b071a05171b03270721072b571a5a172b052b27171b072a072b5a0b571a5b0a5a172b052b271a051a1b071b072a071203120a0b5b0a5b0524251a0512150 0 7 (85577842500922) box30328_29_gram323 box30328_29_gram324
private theorem box30328_29_gram322_checked : box30328_29_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram316_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram322_run box30328_29_gram322_left_eq box30328_29_gram322_right_eq box30328_29_gram323_checked box30328_29_gram324_checked

def box30328_29_gram316 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (130578416770589) box30328_29_gram317 box30328_29_gram322
theorem box30328_29_gram316_checked : box30328_29_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram282_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram316_run box30328_29_gram316_left_eq box30328_29_gram316_right_eq box30328_29_gram317_checked box30328_29_gram322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
