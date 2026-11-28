module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1281_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_17_gram1319_run0 : Option (Grid 12) := box27686_17_gram1319_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1319_run0_eq : (box27686_17_gram1281_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_17_gram1319_run0 := by decide +kernel

private theorem box27686_17_gram1319_run : box27686_17_gram1281_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_17_gram1319_run0 :=
  box27686_17_gram1319_run0_eq

private def box27686_17_gram1319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1319_run0 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram1319_left : Option (Grid 12) := box27686_17_gram1319_leftRows.map Grid.ofRows
private theorem box27686_17_gram1319_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1319_run0 0 0 1 7 (-91901038730147) false = box27686_17_gram1319_left := by decide +kernel

private def box27686_17_gram1319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1319_run0 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram1319_right : Option (Grid 12) := box27686_17_gram1319_rightRows.map Grid.ofRows
private theorem box27686_17_gram1319_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1319_run0 0 0 1 7 (-91901038730147) true = box27686_17_gram1319_right := by decide +kernel

private def box27686_17_gram1320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1319_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_17_gram1320_run0 : Option (Grid 12) := box27686_17_gram1320_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1320_run0_eq : (box27686_17_gram1319_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_17_gram1320_run0 := by decide +kernel

private theorem box27686_17_gram1320_run : box27686_17_gram1319_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_17_gram1320_run0 :=
  box27686_17_gram1320_run0_eq

def box27686_17_gram1320 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_17_gram1320_checked : box27686_17_gram1320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1319_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1320_run (by decide +kernel)

private def box27686_17_gram1321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1319_right.bind (run row27686Orientation.signs 4 0x507375a187317031))).map Grid.toRows)
private def box27686_17_gram1321_run0 : Option (Grid 12) := box27686_17_gram1321_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1321_run0_eq : (box27686_17_gram1319_right.bind (run row27686Orientation.signs 4 0x507375a187317031)) = box27686_17_gram1321_run0 := by decide +kernel

private theorem box27686_17_gram1321_run : box27686_17_gram1319_right.bind (run row27686Orientation.signs 4 0x507375a187317031) = box27686_17_gram1321_run0 :=
  box27686_17_gram1321_run0_eq

private def box27686_17_gram1321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1321_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram1321_left : Option (Grid 12) := box27686_17_gram1321_leftRows.map Grid.ofRows
private theorem box27686_17_gram1321_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1321_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1321_left := by decide +kernel

private def box27686_17_gram1321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1321_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram1321_right : Option (Grid 12) := box27686_17_gram1321_rightRows.map Grid.ofRows
private theorem box27686_17_gram1321_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1321_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1321_right := by decide +kernel

private def box27686_17_gram1322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1321_left.bind (run row27686Orientation.signs 5 0x705184a775a1a471a051))).map Grid.toRows)
private def box27686_17_gram1322_run0 : Option (Grid 12) := box27686_17_gram1322_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1322_run0_eq : (box27686_17_gram1321_left.bind (run row27686Orientation.signs 5 0x705184a775a1a471a051)) = box27686_17_gram1322_run0 := by decide +kernel

private theorem box27686_17_gram1322_run : box27686_17_gram1321_left.bind (run row27686Orientation.signs 5 0x705184a775a1a471a051) = box27686_17_gram1322_run0 :=
  box27686_17_gram1322_run0_eq

private def box27686_17_gram1322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1322_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram1322_left : Option (Grid 12) := box27686_17_gram1322_leftRows.map Grid.ofRows
private theorem box27686_17_gram1322_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1322_run0 0 0 3 7 (99804057662636) false = box27686_17_gram1322_left := by decide +kernel

private def box27686_17_gram1322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1322_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram1322_right : Option (Grid 12) := box27686_17_gram1322_rightRows.map Grid.ofRows
private theorem box27686_17_gram1322_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1322_run0 0 0 3 7 (99804057662636) true = box27686_17_gram1322_right := by decide +kernel

private theorem box27686_17_gram1323_run : box27686_17_gram1322_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1322_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1322_left

private def box27686_17_gram1323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1322_left 0 0 1 7 (-80379861973071) false).map Grid.toRows)
private def box27686_17_gram1323_left : Option (Grid 12) := box27686_17_gram1323_leftRows.map Grid.ofRows
private theorem box27686_17_gram1323_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1322_left 0 0 1 7 (-80379861973071) false = box27686_17_gram1323_left := by decide +kernel

private def box27686_17_gram1323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1322_left 0 0 1 7 (-80379861973071) true).map Grid.toRows)
private def box27686_17_gram1323_right : Option (Grid 12) := box27686_17_gram1323_rightRows.map Grid.ofRows
private theorem box27686_17_gram1323_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1322_left 0 0 1 7 (-80379861973071) true = box27686_17_gram1323_right := by decide +kernel

private def box27686_17_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1323_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_17_gram1324_run0 : Option (Grid 12) := box27686_17_gram1324_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1324_run0_eq : (box27686_17_gram1323_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_17_gram1324_run0 := by decide +kernel

private theorem box27686_17_gram1324_run : box27686_17_gram1323_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_17_gram1324_run0 :=
  box27686_17_gram1324_run0_eq

def box27686_17_gram1324 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_17_gram1324_checked : box27686_17_gram1324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1323_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1324_run (by decide +kernel)

private def box27686_17_gram1325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1323_right.bind (run row27686Orientation.signs 26 0x84938193807391436372435187a032709840807376536372547153717051403187a084a03270a073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1325_run0 : Option (Grid 12) := box27686_17_gram1325_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1325_run0_eq : (box27686_17_gram1323_right.bind (run row27686Orientation.signs 26 0x84938193807391436372435187a032709840807376536372547153717051403187a084a03270a073807375a1a471a37143717031)) = box27686_17_gram1325_run0 := by decide +kernel

private theorem box27686_17_gram1325_run : box27686_17_gram1323_right.bind (run row27686Orientation.signs 26 0x84938193807391436372435187a032709840807376536372547153717051403187a084a03270a073807375a1a471a37143717031) = box27686_17_gram1325_run0 :=
  box27686_17_gram1325_run0_eq

private def box27686_17_gram1325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1325_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1325_left : Option (Grid 12) := box27686_17_gram1325_leftRows.map Grid.ofRows
private theorem box27686_17_gram1325_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1325_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1325_left := by decide +kernel

private def box27686_17_gram1325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1325_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1325_right : Option (Grid 12) := box27686_17_gram1325_rightRows.map Grid.ofRows
private theorem box27686_17_gram1325_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1325_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1325_right := by decide +kernel

private def box27686_17_gram1326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1325_left.bind (run row27686Orientation.signs 17 0x9174917397a191a0a980984084a780a4a08491749783807387a1a471a051874184a0))).map Grid.toRows)
private def box27686_17_gram1326_run0 : Option (Grid 12) := box27686_17_gram1326_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1326_run0_eq : (box27686_17_gram1325_left.bind (run row27686Orientation.signs 17 0x9174917397a191a0a980984084a780a4a08491749783807387a1a471a051874184a0)) = box27686_17_gram1326_run0 := by decide +kernel

private theorem box27686_17_gram1326_run : box27686_17_gram1325_left.bind (run row27686Orientation.signs 17 0x9174917397a191a0a980984084a780a4a08491749783807387a1a471a051874184a0) = box27686_17_gram1326_run0 :=
  box27686_17_gram1326_run0_eq

def box27686_17_gram1326 : Tree 12 := .close 17 0x9174917397a191a0a980984084a780a4a08491749783807387a1a471a051874184a0
private theorem box27686_17_gram1326_checked : box27686_17_gram1326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1325_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1326_run (by decide +kernel)

private def box27686_17_gram1327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1325_right.bind (run row27686Orientation.signs 32 0x98b6967598a395a3a983978395439571a35143518621762182a0a9409740213061a5a37587a381939783a273a0738073a65376539143635254715371435187a0a375527375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram1327_run0 : Option (Grid 12) := box27686_17_gram1327_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1327_run0_eq : (box27686_17_gram1325_right.bind (run row27686Orientation.signs 32 0x98b6967598a395a3a983978395439571a35143518621762182a0a9409740213061a5a37587a381939783a273a0738073a65376539143635254715371435187a0a375527375a154a1a471a371)) = box27686_17_gram1327_run0 := by decide +kernel

private def box27686_17_gram1327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1327_run0.bind (run row27686Orientation.signs 6 0x98b6967598a395a3a9839783))).map Grid.toRows)
private def box27686_17_gram1327_run32 : Option (Grid 12) := box27686_17_gram1327_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1327_run32_eq : (box27686_17_gram1327_run0.bind (run row27686Orientation.signs 6 0x98b6967598a395a3a9839783)) = box27686_17_gram1327_run32 := by decide +kernel

private theorem box27686_17_gram1327_run : box27686_17_gram1325_right.bind (run row27686Orientation.signs 38 0x98b6967598a395a3a983978395439571a35143518621762182a0a9409740213061a5a37587a381939783a273a0738073a65376539143635254715371435187a0a375527375a154a1a471a371) = box27686_17_gram1327_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967598a395a3a983978395439571a35143518621762182a0a9409740213061a5a37587a381939783a273a0738073a65376539143635254715371435187a0a375527375a154a1a471a371 box27686_17_gram1327_run0_eq (box27686_17_gram1327_run32_eq)

def box27686_17_gram1327 : Tree 12 := .close 38 0x98b6967598a395a3a983978395439571a35143518621762182a0a9409740213061a5a37587a381939783a273a0738073a65376539143635254715371435187a0a375527375a154a1a471a371
private theorem box27686_17_gram1327_checked : box27686_17_gram1327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1325_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1327_run (by decide +kernel)

def box27686_17_gram1325 : Tree 12 := .split 26 0x84938193807391436372435187a032709840807376536372547153717051403187a084a03270a073807375a1a471a37143717031 1 10 (126464569001375) box27686_17_gram1326 box27686_17_gram1327
private theorem box27686_17_gram1325_checked : box27686_17_gram1325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1323_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1325_run box27686_17_gram1325_left_eq box27686_17_gram1325_right_eq box27686_17_gram1326_checked box27686_17_gram1327_checked

def box27686_17_gram1323 : Tree 12 := .split 0 0x0 1 7 (-80379861973071) box27686_17_gram1324 box27686_17_gram1325
private theorem box27686_17_gram1323_checked : box27686_17_gram1323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1322_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1323_run box27686_17_gram1323_left_eq box27686_17_gram1323_right_eq box27686_17_gram1324_checked box27686_17_gram1325_checked

private def box27686_17_gram1328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1322_right.bind (run row27686Orientation.signs 3 0x703171a57531))).map Grid.toRows)
private def box27686_17_gram1328_run0 : Option (Grid 12) := box27686_17_gram1328_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1328_run0_eq : (box27686_17_gram1322_right.bind (run row27686Orientation.signs 3 0x703171a57531)) = box27686_17_gram1328_run0 := by decide +kernel

private theorem box27686_17_gram1328_run : box27686_17_gram1322_right.bind (run row27686Orientation.signs 3 0x703171a57531) = box27686_17_gram1328_run0 :=
  box27686_17_gram1328_run0_eq

def box27686_17_gram1328 : Tree 12 := .close 3 0x703171a57531
private theorem box27686_17_gram1328_checked : box27686_17_gram1328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1322_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1328_run (by decide +kernel)

def box27686_17_gram1322 : Tree 12 := .split 5 0x705184a775a1a471a051 3 7 (99804057662636) box27686_17_gram1323 box27686_17_gram1328
private theorem box27686_17_gram1322_checked : box27686_17_gram1322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1321_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1322_run box27686_17_gram1322_left_eq box27686_17_gram1322_right_eq box27686_17_gram1323_checked box27686_17_gram1328_checked

private def box27686_17_gram1329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1321_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_17_gram1329_run0 : Option (Grid 12) := box27686_17_gram1329_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1329_run0_eq : (box27686_17_gram1321_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_17_gram1329_run0 := by decide +kernel

private theorem box27686_17_gram1329_run : box27686_17_gram1321_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_17_gram1329_run0 :=
  box27686_17_gram1329_run0_eq

def box27686_17_gram1329 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_17_gram1329_checked : box27686_17_gram1329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1321_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1329_run (by decide +kernel)

def box27686_17_gram1321 : Tree 12 := .split 4 0x507375a187317031 1 10 (137985745758451) box27686_17_gram1322 box27686_17_gram1329
private theorem box27686_17_gram1321_checked : box27686_17_gram1321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1319_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1321_run box27686_17_gram1321_left_eq box27686_17_gram1321_right_eq box27686_17_gram1322_checked box27686_17_gram1329_checked

def box27686_17_gram1319 : Tree 12 := .split 2 0x32717531 1 7 (-91901038730147) box27686_17_gram1320 box27686_17_gram1321
theorem box27686_17_gram1319_checked : box27686_17_gram1319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1281_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1319_run box27686_17_gram1319_left_eq box27686_17_gram1319_right_eq box27686_17_gram1320_checked box27686_17_gram1321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
