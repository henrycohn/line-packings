module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram56_right.bind (run row27785Orientation.signs 3 0xa28775a4a184))).map Grid.toRows)
private def box27785_14_gram66_run0 : Option (Grid 12) := box27785_14_gram66_run0Rows.map Grid.ofRows
private theorem box27785_14_gram66_run0_eq : (box27785_14_gram56_right.bind (run row27785Orientation.signs 3 0xa28775a4a184)) = box27785_14_gram66_run0 := by decide +kernel

private theorem box27785_14_gram66_run : box27785_14_gram56_right.bind (run row27785Orientation.signs 3 0xa28775a4a184) = box27785_14_gram66_run0 :=
  box27785_14_gram66_run0_eq

private def box27785_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram66_run0 0 0 3 4 (115971963703127) false).map Grid.toRows)
private def box27785_14_gram66_left : Option (Grid 12) := box27785_14_gram66_leftRows.map Grid.ofRows
private theorem box27785_14_gram66_left_eq : splitChild? row27785Orientation.signs box27785_14_gram66_run0 0 0 3 4 (115971963703127) false = box27785_14_gram66_left := by decide +kernel

private def box27785_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram66_run0 0 0 3 4 (115971963703127) true).map Grid.toRows)
private def box27785_14_gram66_right : Option (Grid 12) := box27785_14_gram66_rightRows.map Grid.ofRows
private theorem box27785_14_gram66_right_eq : splitChild? row27785Orientation.signs box27785_14_gram66_run0 0 0 3 4 (115971963703127) true = box27785_14_gram66_right := by decide +kernel

private def box27785_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram66_left.bind (run row27785Orientation.signs 28 0x75a39541a3b864b7ba84607254a16481ba90b490ba40a9409840974070a47384a184b084a084b193b08391438143a04390438043a0414031))).map Grid.toRows)
private def box27785_14_gram67_run0 : Option (Grid 12) := box27785_14_gram67_run0Rows.map Grid.ofRows
private theorem box27785_14_gram67_run0_eq : (box27785_14_gram66_left.bind (run row27785Orientation.signs 28 0x75a39541a3b864b7ba84607254a16481ba90b490ba40a9409840974070a47384a184b084a084b193b08391438143a04390438043a0414031)) = box27785_14_gram67_run0 := by decide +kernel

private theorem box27785_14_gram67_run : box27785_14_gram66_left.bind (run row27785Orientation.signs 28 0x75a39541a3b864b7ba84607254a16481ba90b490ba40a9409840974070a47384a184b084a084b193b08391438143a04390438043a0414031) = box27785_14_gram67_run0 :=
  box27785_14_gram67_run0_eq

private def box27785_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram67_run0 0 0 4 8 (-74130685040679) false).map Grid.toRows)
private def box27785_14_gram67_left : Option (Grid 12) := box27785_14_gram67_leftRows.map Grid.ofRows
private theorem box27785_14_gram67_left_eq : splitChild? row27785Orientation.signs box27785_14_gram67_run0 0 0 4 8 (-74130685040679) false = box27785_14_gram67_left := by decide +kernel

private def box27785_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram67_run0 0 0 4 8 (-74130685040679) true).map Grid.toRows)
private def box27785_14_gram67_right : Option (Grid 12) := box27785_14_gram67_rightRows.map Grid.ofRows
private theorem box27785_14_gram67_right_eq : splitChild? row27785Orientation.signs box27785_14_gram67_run0 0 0 4 8 (-74130685040679) true = box27785_14_gram67_right := by decide +kernel

private def box27785_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram67_left.bind (run row27785Orientation.signs 25 0xb7a8ba84a27332a0b490ba40b08454a3a27332a0a27332a0b490a94073a4a784b384a3847384b084a084b083a273804332a0))).map Grid.toRows)
private def box27785_14_gram68_run0 : Option (Grid 12) := box27785_14_gram68_run0Rows.map Grid.ofRows
private theorem box27785_14_gram68_run0_eq : (box27785_14_gram67_left.bind (run row27785Orientation.signs 25 0xb7a8ba84a27332a0b490ba40b08454a3a27332a0a27332a0b490a94073a4a784b384a3847384b084a084b083a273804332a0)) = box27785_14_gram68_run0 := by decide +kernel

private theorem box27785_14_gram68_run : box27785_14_gram67_left.bind (run row27785Orientation.signs 25 0xb7a8ba84a27332a0b490ba40b08454a3a27332a0a27332a0b490a94073a4a784b384a3847384b084a084b083a273804332a0) = box27785_14_gram68_run0 :=
  box27785_14_gram68_run0_eq

private def box27785_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram68_run0 0 0 3 4 (111359111152945) false).map Grid.toRows)
private def box27785_14_gram68_left : Option (Grid 12) := box27785_14_gram68_leftRows.map Grid.ofRows
private theorem box27785_14_gram68_left_eq : splitChild? row27785Orientation.signs box27785_14_gram68_run0 0 0 3 4 (111359111152945) false = box27785_14_gram68_left := by decide +kernel

private def box27785_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram68_run0 0 0 3 4 (111359111152945) true).map Grid.toRows)
private def box27785_14_gram68_right : Option (Grid 12) := box27785_14_gram68_rightRows.map Grid.ofRows
private theorem box27785_14_gram68_right_eq : splitChild? row27785Orientation.signs box27785_14_gram68_run0 0 0 3 4 (111359111152945) true = box27785_14_gram68_right := by decide +kernel

private def box27785_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram68_left.bind (run row27785Orientation.signs 25 0x52b652a3a273b571b271534132a021808270b19871a4a3847384a18475a354a3b193a193819398439143a043804353414031))).map Grid.toRows)
private def box27785_14_gram69_run0 : Option (Grid 12) := box27785_14_gram69_run0Rows.map Grid.ofRows
private theorem box27785_14_gram69_run0_eq : (box27785_14_gram68_left.bind (run row27785Orientation.signs 25 0x52b652a3a273b571b271534132a021808270b19871a4a3847384a18475a354a3b193a193819398439143a043804353414031)) = box27785_14_gram69_run0 := by decide +kernel

private theorem box27785_14_gram69_run : box27785_14_gram68_left.bind (run row27785Orientation.signs 25 0x52b652a3a273b571b271534132a021808270b19871a4a3847384a18475a354a3b193a193819398439143a043804353414031) = box27785_14_gram69_run0 :=
  box27785_14_gram69_run0_eq

def box27785_14_gram69 : Tree 12 := .close 25 0x52b652a3a273b571b271534132a021808270b19871a4a3847384a18475a354a3b193a193819398439143a043804353414031
private theorem box27785_14_gram69_checked : box27785_14_gram69.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram69_run (by decide +kernel)

private def box27785_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram68_right.bind (run row27785Orientation.signs 22 0xa152a25152b652a3b273a2732173b57132a0b39871a4b384a3847384a18475a3b193a193819398439143a043))).map Grid.toRows)
private def box27785_14_gram70_run0 : Option (Grid 12) := box27785_14_gram70_run0Rows.map Grid.ofRows
private theorem box27785_14_gram70_run0_eq : (box27785_14_gram68_right.bind (run row27785Orientation.signs 22 0xa152a25152b652a3b273a2732173b57132a0b39871a4b384a3847384a18475a3b193a193819398439143a043)) = box27785_14_gram70_run0 := by decide +kernel

private theorem box27785_14_gram70_run : box27785_14_gram68_right.bind (run row27785Orientation.signs 22 0xa152a25152b652a3b273a2732173b57132a0b39871a4b384a3847384a18475a3b193a193819398439143a043) = box27785_14_gram70_run0 :=
  box27785_14_gram70_run0_eq

def box27785_14_gram70 : Tree 12 := .close 22 0xa152a25152b652a3b273a2732173b57132a0b39871a4b384a3847384a18475a3b193a193819398439143a043
private theorem box27785_14_gram70_checked : box27785_14_gram70.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram70_run (by decide +kernel)

def box27785_14_gram68 : Tree 12 := .split 25 0xb7a8ba84a27332a0b490ba40b08454a3a27332a0a27332a0b490a94073a4a784b384a3847384b084a084b083a273804332a0 3 4 (111359111152945) box27785_14_gram69 box27785_14_gram70
private theorem box27785_14_gram68_checked : box27785_14_gram68.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram68_run box27785_14_gram68_left_eq box27785_14_gram68_right_eq box27785_14_gram69_checked box27785_14_gram70_checked

private def box27785_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram67_right.bind (run row27785Orientation.signs 32 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a27398438043607254a16481b571b2718271b490218082703270762075a9b7a8b398b19884a760b473a471a470a4ba84a7849784a3847384a184b084a084819398438043))).map Grid.toRows)
private def box27785_14_gram71_run0 : Option (Grid 12) := box27785_14_gram71_run0Rows.map Grid.ofRows
private theorem box27785_14_gram71_run0_eq : (box27785_14_gram67_right.bind (run row27785Orientation.signs 32 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a27398438043607254a16481b571b2718271b490218082703270762075a9b7a8b398b19884a760b473a471a470a4ba84a7849784a3847384a184b084a084819398438043)) = box27785_14_gram71_run0 := by decide +kernel

private def box27785_14_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram71_run0.bind (run row27785Orientation.signs 32 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a2739843))).map Grid.toRows)
private def box27785_14_gram71_run32 : Option (Grid 12) := box27785_14_gram71_run32Rows.map Grid.ofRows
private theorem box27785_14_gram71_run32_eq : (box27785_14_gram71_run0.bind (run row27785Orientation.signs 32 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a2739843)) = box27785_14_gram71_run32 := by decide +kernel

private def box27785_14_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram71_run32.bind (run row27785Orientation.signs 12 0x7251752121b752b621b66175b26571a4a784a18475a352a3))).map Grid.toRows)
private def box27785_14_gram71_run64 : Option (Grid 12) := box27785_14_gram71_run64Rows.map Grid.ofRows
private theorem box27785_14_gram71_run64_eq : (box27785_14_gram71_run32.bind (run row27785Orientation.signs 12 0x7251752121b752b621b66175b26571a4a784a18475a352a3)) = box27785_14_gram71_run64 := by decide +kernel

private theorem box27785_14_gram71_run : box27785_14_gram67_right.bind (run row27785Orientation.signs 76 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a27398438043607254a16481b571b2718271b490218082703270762075a9b7a8b398b19884a760b473a471a470a4ba84a7849784a3847384a184b084a084819398438043) = box27785_14_gram71_run64 :=
  run_from_eq row27785Orientation.signs 32 44 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a27398438043607254a16481b571b2718271b490218082703270762075a9b7a8b398b19884a760b473a471a470a4ba84a7849784a3847384a184b084a084819398438043 box27785_14_gram71_run0_eq (run_from_eq row27785Orientation.signs 32 12 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a2739843 box27785_14_gram71_run32_eq (box27785_14_gram71_run64_eq))

def box27785_14_gram71 : Tree 12 := .close 76 0x7251752121b752b621b66175b26571a4a784a18475a352a3b193a273b56261527532b571b271534132a021807620b7a8b39884a752b6b27660b471a470a4ba84a784b384a3847384a184b084a08475a352a3b193a27398438043607254a16481b571b2718271b490218082703270762075a9b7a8b398b19884a760b473a471a470a4ba84a7849784a3847384a184b084a084819398438043
private theorem box27785_14_gram71_checked : box27785_14_gram71.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram71_run (by decide +kernel)

def box27785_14_gram67 : Tree 12 := .split 28 0x75a39541a3b864b7ba84607254a16481ba90b490ba40a9409840974070a47384a184b084a084b193b08391438143a04390438043a0414031 4 8 (-74130685040679) box27785_14_gram68 box27785_14_gram71
private theorem box27785_14_gram67_checked : box27785_14_gram67.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27785_14_gram67_run box27785_14_gram67_left_eq box27785_14_gram67_right_eq box27785_14_gram68_checked box27785_14_gram71_checked

private def box27785_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram66_right.bind (run row27785Orientation.signs 32 0xb394a27332a0b490a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84a273b043b490b0835341903132a0ba90b3847384a08454a3b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_14_gram72_run0 : Option (Grid 12) := box27785_14_gram72_run0Rows.map Grid.ofRows
private theorem box27785_14_gram72_run0_eq : (box27785_14_gram66_right.bind (run row27785Orientation.signs 32 0xb394a27332a0b490a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84a273b043b490b0835341903132a0ba90b3847384a08454a3b0839143a04390438043a0414031)) = box27785_14_gram72_run0 := by decide +kernel

private def box27785_14_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram72_run0.bind (run row27785Orientation.signs 3 0xb394a27332a0))).map Grid.toRows)
private def box27785_14_gram72_run32 : Option (Grid 12) := box27785_14_gram72_run32Rows.map Grid.ofRows
private theorem box27785_14_gram72_run32_eq : (box27785_14_gram72_run0.bind (run row27785Orientation.signs 3 0xb394a27332a0)) = box27785_14_gram72_run32 := by decide +kernel

private theorem box27785_14_gram72_run : box27785_14_gram66_right.bind (run row27785Orientation.signs 35 0xb394a27332a0b490a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84a273b043b490b0835341903132a0ba90b3847384a08454a3b0839143a04390438043a0414031) = box27785_14_gram72_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0xb394a27332a0b490a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84a273b043b490b0835341903132a0ba90b3847384a08454a3b0839143a04390438043a0414031 box27785_14_gram72_run0_eq (box27785_14_gram72_run32_eq)

private def box27785_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram72_run32 0 0 4 8 (-74130685040679) false).map Grid.toRows)
private def box27785_14_gram72_left : Option (Grid 12) := box27785_14_gram72_leftRows.map Grid.ofRows
private theorem box27785_14_gram72_left_eq : splitChild? row27785Orientation.signs box27785_14_gram72_run32 0 0 4 8 (-74130685040679) false = box27785_14_gram72_left := by decide +kernel

private def box27785_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_14_gram72_run32 0 0 4 8 (-74130685040679) true).map Grid.toRows)
private def box27785_14_gram72_right : Option (Grid 12) := box27785_14_gram72_rightRows.map Grid.ofRows
private theorem box27785_14_gram72_right_eq : splitChild? row27785Orientation.signs box27785_14_gram72_run32 0 0 4 8 (-74130685040679) true = box27785_14_gram72_right := by decide +kernel

private def box27785_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram72_left.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a273b043804332a0))).map Grid.toRows)
private def box27785_14_gram73_run0 : Option (Grid 12) := box27785_14_gram73_run0Rows.map Grid.ofRows
private theorem box27785_14_gram73_run0_eq : (box27785_14_gram72_left.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a273b043804332a0)) = box27785_14_gram73_run0 := by decide +kernel

private def box27785_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram73_run0.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273))).map Grid.toRows)
private def box27785_14_gram73_run32 : Option (Grid 12) := box27785_14_gram73_run32Rows.map Grid.ofRows
private theorem box27785_14_gram73_run32_eq : (box27785_14_gram73_run0.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273)) = box27785_14_gram73_run32 := by decide +kernel

private def box27785_14_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram73_run32.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a8))).map Grid.toRows)
private def box27785_14_gram73_run64 : Option (Grid 12) := box27785_14_gram73_run64Rows.map Grid.ofRows
private theorem box27785_14_gram73_run64_eq : (box27785_14_gram73_run32.bind (run row27785Orientation.signs 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a8)) = box27785_14_gram73_run64 := by decide +kernel

private theorem box27785_14_gram73_run : box27785_14_gram72_left.bind (run row27785Orientation.signs 96 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a273b043804332a0) = box27785_14_gram73_run64 :=
  run_from_eq row27785Orientation.signs 32 64 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a273b043804332a0 box27785_14_gram73_run0_eq (run_from_eq row27785Orientation.signs 32 32 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273 box27785_14_gram73_run32_eq (box27785_14_gram73_run64_eq))

def box27785_14_gram73 : Tree 12 := .close 96 0xb42042b7b26552a3a273a25353a2b562b57132a0b490b24073a842b752b6b26552a342a3b193b273a273a253b043a043b5627532b57132a0b490a3b8b7a873a852b6b26571a4b394ba84a18475a352a3b193a193b273a273b043a0437532b57132a0b490a940a3b8b7a873a852b681b471a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a273b043804332a0
private theorem box27785_14_gram73_checked : box27785_14_gram73.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box27785_14_gram73_run (by decide +kernel)

private def box27785_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram72_right.bind (run row27785Orientation.signs 32 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193b083b273a273a0438043b57132a0b490a940a3b8b7a873a884a771a4ba84a784b384a3847384a184b08475a3b193a273b043a043804332a0a3b884a7ba84a784))).map Grid.toRows)
private def box27785_14_gram74_run0 : Option (Grid 12) := box27785_14_gram74_run0Rows.map Grid.ofRows
private theorem box27785_14_gram74_run0_eq : (box27785_14_gram72_right.bind (run row27785Orientation.signs 32 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193b083b273a273a0438043b57132a0b490a940a3b8b7a873a884a771a4ba84a784b384a3847384a184b08475a3b193a273b043a043804332a0a3b884a7ba84a784)) = box27785_14_gram74_run0 := by decide +kernel

private def box27785_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram74_run0.bind (run row27785Orientation.signs 32 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193))).map Grid.toRows)
private def box27785_14_gram74_run32 : Option (Grid 12) := box27785_14_gram74_run32Rows.map Grid.ofRows
private theorem box27785_14_gram74_run32_eq : (box27785_14_gram74_run0.bind (run row27785Orientation.signs 32 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193)) = box27785_14_gram74_run32 := by decide +kernel

private def box27785_14_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram74_run32.bind (run row27785Orientation.signs 19 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394))).map Grid.toRows)
private def box27785_14_gram74_run64 : Option (Grid 12) := box27785_14_gram74_run64Rows.map Grid.ofRows
private theorem box27785_14_gram74_run64_eq : (box27785_14_gram74_run32.bind (run row27785Orientation.signs 19 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394)) = box27785_14_gram74_run64 := by decide +kernel

private theorem box27785_14_gram74_run : box27785_14_gram72_right.bind (run row27785Orientation.signs 83 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193b083b273a273a0438043b57132a0b490a940a3b8b7a873a884a771a4ba84a784b384a3847384a184b08475a3b193a273b043a043804332a0a3b884a7ba84a784) = box27785_14_gram74_run64 :=
  run_from_eq row27785Orientation.signs 32 51 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193b083b273a273a0438043b57132a0b490a940a3b8b7a873a884a771a4ba84a784b384a3847384a184b08475a3b193a273b043a043804332a0a3b884a7ba84a784 box27785_14_gram74_run0_eq (run_from_eq row27785Orientation.signs 32 19 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193 box27785_14_gram74_run32_eq (box27785_14_gram74_run64_eq))

def box27785_14_gram74 : Tree 12 := .close 83 0x21b721a5b26571a4a18452a3a273217353a2b562b57132a0a3b8b7a873a884a752b6b265b394ba84a7847384a08475a352a3b193b273a273a04380437532b57132a0b490a3b8b7a873a884a752b671a4b394ba84a784b384a3847384a18475a352a3b193a193b083b273a273a0438043b57132a0b490a940a3b8b7a873a884a771a4ba84a784b384a3847384a184b08475a3b193a273b043a043804332a0a3b884a7ba84a784
private theorem box27785_14_gram74_checked : box27785_14_gram74.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram74_run (by decide +kernel)

def box27785_14_gram72 : Tree 12 := .split 35 0xb394a27332a0b490a273b043a04332a0a3b8b394ba84a27332a0b490a3b8ba84a273b043b490b0835341903132a0ba90b3847384a08454a3b0839143a04390438043a0414031 4 8 (-74130685040679) box27785_14_gram73 box27785_14_gram74
private theorem box27785_14_gram72_checked : box27785_14_gram72.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram72_run box27785_14_gram72_left_eq box27785_14_gram72_right_eq box27785_14_gram73_checked box27785_14_gram74_checked

def box27785_14_gram66 : Tree 12 := .split 3 0xa28775a4a184 3 4 (115971963703127) box27785_14_gram67 box27785_14_gram72
theorem box27785_14_gram66_checked : box27785_14_gram66.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27785_14_gram66_run box27785_14_gram66_left_eq box27785_14_gram66_right_eq box27785_14_gram67_checked box27785_14_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
