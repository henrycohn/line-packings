module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram389_run : box36647_6_gram388_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram388_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram388_left

private def box36647_6_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram388_left 0 0 5 6 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram389_left : Option (Grid 11) := box36647_6_gram389_leftRows.map Grid.ofRows
private theorem box36647_6_gram389_left_eq : splitChild? row36647Orientation.signs box36647_6_gram388_left 0 0 5 6 (70029626330934) false = box36647_6_gram389_left := by decide +kernel

private def box36647_6_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram388_left 0 0 5 6 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram389_right : Option (Grid 11) := box36647_6_gram389_rightRows.map Grid.ofRows
private theorem box36647_6_gram389_right_eq : splitChild? row36647Orientation.signs box36647_6_gram388_left 0 0 5 6 (70029626330934) true = box36647_6_gram389_right := by decide +kernel

private def box36647_6_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram389_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram390_run0 : Option (Grid 11) := box36647_6_gram390_run0Rows.map Grid.ofRows
private theorem box36647_6_gram390_run0_eq : (box36647_6_gram389_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram390_run0 := by decide +kernel

private theorem box36647_6_gram390_run : box36647_6_gram389_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram390_run0 :=
  box36647_6_gram390_run0_eq

private def box36647_6_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram390_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram390_left : Option (Grid 11) := box36647_6_gram390_leftRows.map Grid.ofRows
private theorem box36647_6_gram390_left_eq : splitChild? row36647Orientation.signs box36647_6_gram390_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram390_left := by decide +kernel

private def box36647_6_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram390_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram390_right : Option (Grid 11) := box36647_6_gram390_rightRows.map Grid.ofRows
private theorem box36647_6_gram390_right_eq : splitChild? row36647Orientation.signs box36647_6_gram390_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram390_right := by decide +kernel

private def box36647_6_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram390_left.bind (run row36647Orientation.signs 6 0x986482a642a6a49686949564))).map Grid.toRows)
private def box36647_6_gram391_run0 : Option (Grid 11) := box36647_6_gram391_run0Rows.map Grid.ofRows
private theorem box36647_6_gram391_run0_eq : (box36647_6_gram390_left.bind (run row36647Orientation.signs 6 0x986482a642a6a49686949564)) = box36647_6_gram391_run0 := by decide +kernel

private theorem box36647_6_gram391_run : box36647_6_gram390_left.bind (run row36647Orientation.signs 6 0x986482a642a6a49686949564) = box36647_6_gram391_run0 :=
  box36647_6_gram391_run0_eq

private def box36647_6_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram391_run0 0 0 4 5 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram391_left : Option (Grid 11) := box36647_6_gram391_leftRows.map Grid.ofRows
private theorem box36647_6_gram391_left_eq : splitChild? row36647Orientation.signs box36647_6_gram391_run0 0 0 4 5 (108188775249349) false = box36647_6_gram391_left := by decide +kernel

private def box36647_6_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram391_run0 0 0 4 5 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram391_right : Option (Grid 11) := box36647_6_gram391_rightRows.map Grid.ofRows
private theorem box36647_6_gram391_right_eq : splitChild? row36647Orientation.signs box36647_6_gram391_run0 0 0 4 5 (108188775249349) true = box36647_6_gram391_right := by decide +kernel

private def box36647_6_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram391_left.bind (run row36647Orientation.signs 8 0xa961615421546152425121a661949154))).map Grid.toRows)
private def box36647_6_gram392_run0 : Option (Grid 11) := box36647_6_gram392_run0Rows.map Grid.ofRows
private theorem box36647_6_gram392_run0_eq : (box36647_6_gram391_left.bind (run row36647Orientation.signs 8 0xa961615421546152425121a661949154)) = box36647_6_gram392_run0 := by decide +kernel

private theorem box36647_6_gram392_run : box36647_6_gram391_left.bind (run row36647Orientation.signs 8 0xa961615421546152425121a661949154) = box36647_6_gram392_run0 :=
  box36647_6_gram392_run0_eq

private def box36647_6_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram392_run0 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram392_left : Option (Grid 11) := box36647_6_gram392_leftRows.map Grid.ofRows
private theorem box36647_6_gram392_left_eq : splitChild? row36647Orientation.signs box36647_6_gram392_run0 0 0 5 6 (57309910024795) false = box36647_6_gram392_left := by decide +kernel

private def box36647_6_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram392_run0 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram392_right : Option (Grid 11) := box36647_6_gram392_rightRows.map Grid.ofRows
private theorem box36647_6_gram392_right_eq : splitChild? row36647Orientation.signs box36647_6_gram392_run0 0 0 5 6 (57309910024795) true = box36647_6_gram392_right := by decide +kernel

private def box36647_6_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram392_left.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a165216561546152))).map Grid.toRows)
private def box36647_6_gram393_run0 : Option (Grid 11) := box36647_6_gram393_run0Rows.map Grid.ofRows
private theorem box36647_6_gram393_run0_eq : (box36647_6_gram392_left.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a165216561546152)) = box36647_6_gram393_run0 := by decide +kernel

private def box36647_6_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram393_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a96140515021))).map Grid.toRows)
private def box36647_6_gram393_run8 : Option (Grid 11) := box36647_6_gram393_run8Rows.map Grid.ofRows
private theorem box36647_6_gram393_run8_eq : (box36647_6_gram393_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a96140515021)) = box36647_6_gram393_run8 := by decide +kernel

private def box36647_6_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram393_run8.bind (run row36647Orientation.signs 6 0x807387428042704240518041))).map Grid.toRows)
private def box36647_6_gram393_run16 : Option (Grid 11) := box36647_6_gram393_run16Rows.map Grid.ofRows
private theorem box36647_6_gram393_run16_eq : (box36647_6_gram393_run8.bind (run row36647Orientation.signs 6 0x807387428042704240518041)) = box36647_6_gram393_run16 := by decide +kernel

private theorem box36647_6_gram393_run : box36647_6_gram392_left.bind (run row36647Orientation.signs 22 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a165216561546152) = box36647_6_gram393_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a165216561546152 box36647_6_gram393_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x80738742804270424051804182a981a9749298425042a96140515021 box36647_6_gram393_run8_eq (box36647_6_gram393_run16_eq))

def box36647_6_gram393 : Tree 11 := .close 22 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a165216561546152
private theorem box36647_6_gram393_checked : box36647_6_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram392_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram393_run (by decide +kernel)

private def box36647_6_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram392_right.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154a452a9616451a465a265426561546152))).map Grid.toRows)
private def box36647_6_gram394_run0 : Option (Grid 11) := box36647_6_gram394_run0Rows.map Grid.ofRows
private theorem box36647_6_gram394_run0_eq : (box36647_6_gram392_right.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154a452a9616451a465a265426561546152)) = box36647_6_gram394_run0 := by decide +kernel

private def box36647_6_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram394_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154))).map Grid.toRows)
private def box36647_6_gram394_run8 : Option (Grid 11) := box36647_6_gram394_run8Rows.map Grid.ofRows
private theorem box36647_6_gram394_run8_eq : (box36647_6_gram394_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154)) = box36647_6_gram394_run8 := by decide +kernel

private def box36647_6_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram394_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a99154749298425042a96140515021))).map Grid.toRows)
private def box36647_6_gram394_run16 : Option (Grid 11) := box36647_6_gram394_run16Rows.map Grid.ofRows
private theorem box36647_6_gram394_run16_eq : (box36647_6_gram394_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a99154749298425042a96140515021)) = box36647_6_gram394_run16 := by decide +kernel

private def box36647_6_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram394_run16.bind (run row36647Orientation.signs 7 0x80738742804270424051804182a9))).map Grid.toRows)
private def box36647_6_gram394_run24 : Option (Grid 11) := box36647_6_gram394_run24Rows.map Grid.ofRows
private theorem box36647_6_gram394_run24_eq : (box36647_6_gram394_run16.bind (run row36647Orientation.signs 7 0x80738742804270424051804182a9)) = box36647_6_gram394_run24 := by decide +kernel

private theorem box36647_6_gram394_run : box36647_6_gram392_right.bind (run row36647Orientation.signs 31 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154a452a9616451a465a265426561546152) = box36647_6_gram394_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154a452a9616451a465a265426561546152 box36647_6_gram394_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154 box36647_6_gram394_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x80738742804270424051804182a981a99154749298425042a96140515021 box36647_6_gram394_run16_eq (box36647_6_gram394_run24_eq)))

def box36647_6_gram394 : Tree 11 := .close 31 0x80738742804270424051804182a981a99154749298425042a9614051502182a992a67495a165216582a495646154a452a9616451a465a265426561546152
private theorem box36647_6_gram394_checked : box36647_6_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram392_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram394_run (by decide +kernel)

def box36647_6_gram392 : Tree 11 := .split 8 0xa961615421546152425121a661949154 5 6 (57309910024795) box36647_6_gram393 box36647_6_gram394
private theorem box36647_6_gram392_checked : box36647_6_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram391_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram392_run box36647_6_gram392_left_eq box36647_6_gram392_right_eq box36647_6_gram393_checked box36647_6_gram394_checked

private def box36647_6_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram391_right.bind (run row36647Orientation.signs 8 0x8254a9614251615421546152425142a621a6a46561949154))).map Grid.toRows)
private def box36647_6_gram395_run0 : Option (Grid 11) := box36647_6_gram395_run0Rows.map Grid.ofRows
private theorem box36647_6_gram395_run0_eq : (box36647_6_gram391_right.bind (run row36647Orientation.signs 8 0x8254a9614251615421546152425142a621a6a46561949154)) = box36647_6_gram395_run0 := by decide +kernel

private def box36647_6_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram395_run0.bind (run row36647Orientation.signs 4 0x8254a96142516154))).map Grid.toRows)
private def box36647_6_gram395_run8 : Option (Grid 11) := box36647_6_gram395_run8Rows.map Grid.ofRows
private theorem box36647_6_gram395_run8_eq : (box36647_6_gram395_run0.bind (run row36647Orientation.signs 4 0x8254a96142516154)) = box36647_6_gram395_run8 := by decide +kernel

private theorem box36647_6_gram395_run : box36647_6_gram391_right.bind (run row36647Orientation.signs 12 0x8254a9614251615421546152425142a621a6a46561949154) = box36647_6_gram395_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x8254a9614251615421546152425142a621a6a46561949154 box36647_6_gram395_run0_eq (box36647_6_gram395_run8_eq)

private def box36647_6_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram395_run8 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram395_left : Option (Grid 11) := box36647_6_gram395_leftRows.map Grid.ofRows
private theorem box36647_6_gram395_left_eq : splitChild? row36647Orientation.signs box36647_6_gram395_run8 0 0 5 6 (57309910024795) false = box36647_6_gram395_left := by decide +kernel

private def box36647_6_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram395_run8 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram395_right : Option (Grid 11) := box36647_6_gram395_rightRows.map Grid.ofRows
private theorem box36647_6_gram395_right_eq : splitChild? row36647Orientation.signs box36647_6_gram395_run8 0 0 5 6 (57309910024795) true = box36647_6_gram395_right := by decide +kernel

private def box36647_6_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram395_left.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a16521656154))).map Grid.toRows)
private def box36647_6_gram396_run0 : Option (Grid 11) := box36647_6_gram396_run0Rows.map Grid.ofRows
private theorem box36647_6_gram396_run0_eq : (box36647_6_gram395_left.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a16521656154)) = box36647_6_gram396_run0 := by decide +kernel

private def box36647_6_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram396_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a9614051))).map Grid.toRows)
private def box36647_6_gram396_run8 : Option (Grid 11) := box36647_6_gram396_run8Rows.map Grid.ofRows
private theorem box36647_6_gram396_run8_eq : (box36647_6_gram396_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051804182a981a9749298425042a9614051)) = box36647_6_gram396_run8 := by decide +kernel

private def box36647_6_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram396_run8.bind (run row36647Orientation.signs 5 0x80738742804270424051))).map Grid.toRows)
private def box36647_6_gram396_run16 : Option (Grid 11) := box36647_6_gram396_run16Rows.map Grid.ofRows
private theorem box36647_6_gram396_run16_eq : (box36647_6_gram396_run8.bind (run row36647Orientation.signs 5 0x80738742804270424051)) = box36647_6_gram396_run16 := by decide +kernel

private theorem box36647_6_gram396_run : box36647_6_gram395_left.bind (run row36647Orientation.signs 21 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a16521656154) = box36647_6_gram396_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a16521656154 box36647_6_gram396_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x80738742804270424051804182a981a9749298425042a9614051 box36647_6_gram396_run8_eq (box36647_6_gram396_run16_eq))

def box36647_6_gram396 : Tree 11 := .close 21 0x80738742804270424051804182a981a9749298425042a9614051502182a992a6a2654265a16521656154
private theorem box36647_6_gram396_checked : box36647_6_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram395_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram396_run (by decide +kernel)

private def box36647_6_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram395_right.bind (run row36647Orientation.signs 8 0x80738742804270424051749292a674955042a9619561804181a9956491549842a961956164514051502182a992a6a2654265a165216561546152))).map Grid.toRows)
private def box36647_6_gram397_run0 : Option (Grid 11) := box36647_6_gram397_run0Rows.map Grid.ofRows
private theorem box36647_6_gram397_run0_eq : (box36647_6_gram395_right.bind (run row36647Orientation.signs 8 0x80738742804270424051749292a674955042a9619561804181a9956491549842a961956164514051502182a992a6a2654265a165216561546152)) = box36647_6_gram397_run0 := by decide +kernel

private def box36647_6_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram397_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051749292a674955042a9619561804181a9956491549842a9619561645140515021))).map Grid.toRows)
private def box36647_6_gram397_run8 : Option (Grid 11) := box36647_6_gram397_run8Rows.map Grid.ofRows
private theorem box36647_6_gram397_run8_eq : (box36647_6_gram397_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051749292a674955042a9619561804181a9956491549842a9619561645140515021)) = box36647_6_gram397_run8 := by decide +kernel

private def box36647_6_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram397_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051749292a674955042a9619561804181a9))).map Grid.toRows)
private def box36647_6_gram397_run16 : Option (Grid 11) := box36647_6_gram397_run16Rows.map Grid.ofRows
private theorem box36647_6_gram397_run16_eq : (box36647_6_gram397_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051749292a674955042a9619561804181a9)) = box36647_6_gram397_run16 := by decide +kernel

private def box36647_6_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram397_run16.bind (run row36647Orientation.signs 5 0x80738742804270424051))).map Grid.toRows)
private def box36647_6_gram397_run24 : Option (Grid 11) := box36647_6_gram397_run24Rows.map Grid.ofRows
private theorem box36647_6_gram397_run24_eq : (box36647_6_gram397_run16.bind (run row36647Orientation.signs 5 0x80738742804270424051)) = box36647_6_gram397_run24 := by decide +kernel

private theorem box36647_6_gram397_run : box36647_6_gram395_right.bind (run row36647Orientation.signs 29 0x80738742804270424051749292a674955042a9619561804181a9956491549842a961956164514051502182a992a6a2654265a165216561546152) = box36647_6_gram397_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x80738742804270424051749292a674955042a9619561804181a9956491549842a961956164514051502182a992a6a2654265a165216561546152 box36647_6_gram397_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x80738742804270424051749292a674955042a9619561804181a9956491549842a9619561645140515021 box36647_6_gram397_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x80738742804270424051749292a674955042a9619561804181a9 box36647_6_gram397_run16_eq (box36647_6_gram397_run24_eq)))

def box36647_6_gram397 : Tree 11 := .close 29 0x80738742804270424051749292a674955042a9619561804181a9956491549842a961956164514051502182a992a6a2654265a165216561546152
private theorem box36647_6_gram397_checked : box36647_6_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram395_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram397_run (by decide +kernel)

def box36647_6_gram395 : Tree 11 := .split 12 0x8254a9614251615421546152425142a621a6a46561949154 5 6 (57309910024795) box36647_6_gram396 box36647_6_gram397
private theorem box36647_6_gram395_checked : box36647_6_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram391_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram395_run box36647_6_gram395_left_eq box36647_6_gram395_right_eq box36647_6_gram396_checked box36647_6_gram397_checked

def box36647_6_gram391 : Tree 11 := .split 6 0x986482a642a6a49686949564 4 5 (108188775249349) box36647_6_gram392 box36647_6_gram395
private theorem box36647_6_gram391_checked : box36647_6_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram390_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram391_run box36647_6_gram391_left_eq box36647_6_gram391_right_eq box36647_6_gram392_checked box36647_6_gram395_checked

private def box36647_6_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram390_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564))).map Grid.toRows)
private def box36647_6_gram398_run0 : Option (Grid 11) := box36647_6_gram398_run0Rows.map Grid.ofRows
private theorem box36647_6_gram398_run0_eq : (box36647_6_gram390_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564)) = box36647_6_gram398_run0 := by decide +kernel

private theorem box36647_6_gram398_run : box36647_6_gram390_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a69564) = box36647_6_gram398_run0 :=
  box36647_6_gram398_run0_eq

def box36647_6_gram398 : Tree 11 := .close 8 0x6542425121a642656194915442a69564
private theorem box36647_6_gram398_checked : box36647_6_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram390_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram398_run (by decide +kernel)

def box36647_6_gram390 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram391 box36647_6_gram398
private theorem box36647_6_gram390_checked : box36647_6_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram389_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram390_run box36647_6_gram390_left_eq box36647_6_gram390_right_eq box36647_6_gram391_checked box36647_6_gram398_checked

private def box36647_6_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram389_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram399_run0 : Option (Grid 11) := box36647_6_gram399_run0Rows.map Grid.ofRows
private theorem box36647_6_gram399_run0_eq : (box36647_6_gram389_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram399_run0 := by decide +kernel

private theorem box36647_6_gram399_run : box36647_6_gram389_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram399_run0 :=
  box36647_6_gram399_run0_eq

private def box36647_6_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram399_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram399_left : Option (Grid 11) := box36647_6_gram399_leftRows.map Grid.ofRows
private theorem box36647_6_gram399_left_eq : splitChild? row36647Orientation.signs box36647_6_gram399_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram399_left := by decide +kernel

private def box36647_6_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram399_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram399_right : Option (Grid 11) := box36647_6_gram399_rightRows.map Grid.ofRows
private theorem box36647_6_gram399_right_eq : splitChild? row36647Orientation.signs box36647_6_gram399_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram399_right := by decide +kernel

private def box36647_6_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram399_left.bind (run row36647Orientation.signs 3 0xa49686949864))).map Grid.toRows)
private def box36647_6_gram400_run0 : Option (Grid 11) := box36647_6_gram400_run0Rows.map Grid.ofRows
private theorem box36647_6_gram400_run0_eq : (box36647_6_gram399_left.bind (run row36647Orientation.signs 3 0xa49686949864)) = box36647_6_gram400_run0 := by decide +kernel

private theorem box36647_6_gram400_run : box36647_6_gram399_left.bind (run row36647Orientation.signs 3 0xa49686949864) = box36647_6_gram400_run0 :=
  box36647_6_gram400_run0_eq

private def box36647_6_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram400_run0 0 0 4 5 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram400_left : Option (Grid 11) := box36647_6_gram400_leftRows.map Grid.ofRows
private theorem box36647_6_gram400_left_eq : splitChild? row36647Orientation.signs box36647_6_gram400_run0 0 0 4 5 (108188775249349) false = box36647_6_gram400_left := by decide +kernel

private def box36647_6_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram400_run0 0 0 4 5 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram400_right : Option (Grid 11) := box36647_6_gram400_rightRows.map Grid.ofRows
private theorem box36647_6_gram400_right_eq : splitChild? row36647Orientation.signs box36647_6_gram400_run0 0 0 4 5 (108188775249349) true = box36647_6_gram400_right := by decide +kernel

private def box36647_6_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram400_left.bind (run row36647Orientation.signs 8 0x3120321031204251a96482542154425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_6_gram401_run0 : Option (Grid 11) := box36647_6_gram401_run0Rows.map Grid.ofRows
private theorem box36647_6_gram401_run0_eq : (box36647_6_gram400_left.bind (run row36647Orientation.signs 8 0x3120321031204251a96482542154425121a66194915442a6a4659564)) = box36647_6_gram401_run0 := by decide +kernel

private def box36647_6_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram401_run0.bind (run row36647Orientation.signs 6 0x3120321031204251a9648254))).map Grid.toRows)
private def box36647_6_gram401_run8 : Option (Grid 11) := box36647_6_gram401_run8Rows.map Grid.ofRows
private theorem box36647_6_gram401_run8_eq : (box36647_6_gram401_run0.bind (run row36647Orientation.signs 6 0x3120321031204251a9648254)) = box36647_6_gram401_run8 := by decide +kernel

private theorem box36647_6_gram401_run : box36647_6_gram400_left.bind (run row36647Orientation.signs 14 0x3120321031204251a96482542154425121a66194915442a6a4659564) = box36647_6_gram401_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x3120321031204251a96482542154425121a66194915442a6a4659564 box36647_6_gram401_run0_eq (box36647_6_gram401_run8_eq)

private def box36647_6_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram401_run8 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram401_left : Option (Grid 11) := box36647_6_gram401_leftRows.map Grid.ofRows
private theorem box36647_6_gram401_left_eq : splitChild? row36647Orientation.signs box36647_6_gram401_run8 0 0 5 6 (82749342637072) false = box36647_6_gram401_left := by decide +kernel

private def box36647_6_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram401_run8 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram401_right : Option (Grid 11) := box36647_6_gram401_rightRows.map Grid.ofRows
private theorem box36647_6_gram401_right_eq : splitChild? row36647Orientation.signs box36647_6_gram401_run8 0 0 5 6 (82749342637072) true = box36647_6_gram401_right := by decide +kernel

private def box36647_6_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram401_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6a2654265a16571652165956461546152))).map Grid.toRows)
private def box36647_6_gram402_run0 : Option (Grid 11) := box36647_6_gram402_run0Rows.map Grid.ofRows
private theorem box36647_6_gram402_run0_eq : (box36647_6_gram401_left.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6a2654265a16571652165956461546152)) = box36647_6_gram402_run0 := by decide +kernel

private def box36647_6_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6))).map Grid.toRows)
private def box36647_6_gram402_run8 : Option (Grid 11) := box36647_6_gram402_run8Rows.map Grid.ofRows
private theorem box36647_6_gram402_run8_eq : (box36647_6_gram402_run0.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6)) = box36647_6_gram402_run8 := by decide +kernel

private def box36647_6_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a961))).map Grid.toRows)
private def box36647_6_gram402_run16 : Option (Grid 11) := box36647_6_gram402_run16Rows.map Grid.ofRows
private theorem box36647_6_gram402_run16_eq : (box36647_6_gram402_run8.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a961)) = box36647_6_gram402_run16 := by decide +kernel

private def box36647_6_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run16.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a4))).map Grid.toRows)
private def box36647_6_gram402_run24 : Option (Grid 11) := box36647_6_gram402_run24Rows.map Grid.ofRows
private theorem box36647_6_gram402_run24_eq : (box36647_6_gram402_run16.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a4)) = box36647_6_gram402_run24 := by decide +kernel

private def box36647_6_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run24.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a961))).map Grid.toRows)
private def box36647_6_gram402_run32 : Option (Grid 11) := box36647_6_gram402_run32Rows.map Grid.ofRows
private theorem box36647_6_gram402_run32_eq : (box36647_6_gram402_run24.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a961)) = box36647_6_gram402_run32 := by decide +kernel

private def box36647_6_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run32.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961))).map Grid.toRows)
private def box36647_6_gram402_run40 : Option (Grid 11) := box36647_6_gram402_run40Rows.map Grid.ofRows
private theorem box36647_6_gram402_run40_eq : (box36647_6_gram402_run32.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961)) = box36647_6_gram402_run40 := by decide +kernel

private def box36647_6_gram402_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run40.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a4657492))).map Grid.toRows)
private def box36647_6_gram402_run48 : Option (Grid 11) := box36647_6_gram402_run48Rows.map Grid.ofRows
private theorem box36647_6_gram402_run48_eq : (box36647_6_gram402_run40.bind (run row36647Orientation.signs 8 0x8073874280427042405182a942a672a5a4657492)) = box36647_6_gram402_run48 := by decide +kernel

private def box36647_6_gram402_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram402_run48.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_6_gram402_run56 : Option (Grid 11) := box36647_6_gram402_run56Rows.map Grid.ofRows
private theorem box36647_6_gram402_run56_eq : (box36647_6_gram402_run48.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_6_gram402_run56 := by decide +kernel

private theorem box36647_6_gram402_run : box36647_6_gram401_left.bind (run row36647Orientation.signs 58 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6a2654265a16571652165956461546152) = box36647_6_gram402_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6a2654265a16571652165956461546152 box36647_6_gram402_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6 box36647_6_gram402_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a961 box36647_6_gram402_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a4 box36647_6_gram402_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a961 box36647_6_gram402_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961 box36647_6_gram402_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x8073874280427042405182a942a672a5a4657492 box36647_6_gram402_run48_eq (box36647_6_gram402_run56_eq)))))))

def box36647_6_gram402 : Tree 11 := .close 58 0x8073874280427042405182a942a672a5a465749298425042a79142a672a574957195a961956182a495649154a792a452a791a96195616451804181a992a642a6a46598a492a495648254915471546154a452a96195617451645140518541502182a681a6a2654265a16571652165956461546152
private theorem box36647_6_gram402_checked : box36647_6_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram401_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram402_run (by decide +kernel)

private def box36647_6_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram401_right.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a69276a465a26571659564615231203210))).map Grid.toRows)
private def box36647_6_gram403_run0 : Option (Grid 11) := box36647_6_gram403_run0Rows.map Grid.ofRows
private theorem box36647_6_gram403_run0_eq : (box36647_6_gram401_right.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a69276a465a26571659564615231203210)) = box36647_6_gram403_run0 := by decide +kernel

private def box36647_6_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run0.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a6))).map Grid.toRows)
private def box36647_6_gram403_run8 : Option (Grid 11) := box36647_6_gram403_run8Rows.map Grid.ofRows
private theorem box36647_6_gram403_run8_eq : (box36647_6_gram403_run0.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a6)) = box36647_6_gram403_run8 := by decide +kernel

private def box36647_6_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run8.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a49154))).map Grid.toRows)
private def box36647_6_gram403_run16 : Option (Grid 11) := box36647_6_gram403_run16Rows.map Grid.ofRows
private theorem box36647_6_gram403_run16_eq : (box36647_6_gram403_run8.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a49154)) = box36647_6_gram403_run16 := by decide +kernel

private def box36647_6_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run16.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a16521658254))).map Grid.toRows)
private def box36647_6_gram403_run24 : Option (Grid 11) := box36647_6_gram403_run24Rows.map Grid.ofRows
private theorem box36647_6_gram403_run24_eq : (box36647_6_gram403_run16.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a16521658254)) = box36647_6_gram403_run24 := by decide +kernel

private def box36647_6_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run24.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a961))).map Grid.toRows)
private def box36647_6_gram403_run32 : Option (Grid 11) := box36647_6_gram403_run32Rows.map Grid.ofRows
private theorem box36647_6_gram403_run32_eq : (box36647_6_gram403_run24.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a961)) = box36647_6_gram403_run32 := by decide +kernel

private def box36647_6_gram403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run32.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a792))).map Grid.toRows)
private def box36647_6_gram403_run40 : Option (Grid 11) := box36647_6_gram403_run40Rows.map Grid.ofRows
private theorem box36647_6_gram403_run40_eq : (box36647_6_gram403_run32.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a792)) = box36647_6_gram403_run40 := by decide +kernel

private def box36647_6_gram403_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run40.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561))).map Grid.toRows)
private def box36647_6_gram403_run48 : Option (Grid 11) := box36647_6_gram403_run48Rows.map Grid.ofRows
private theorem box36647_6_gram403_run48_eq : (box36647_6_gram403_run40.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561)) = box36647_6_gram403_run48 := by decide +kernel

private def box36647_6_gram403_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run48.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692))).map Grid.toRows)
private def box36647_6_gram403_run56 : Option (Grid 11) := box36647_6_gram403_run56Rows.map Grid.ofRows
private theorem box36647_6_gram403_run56_eq : (box36647_6_gram403_run48.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692)) = box36647_6_gram403_run56 := by decide +kernel

private def box36647_6_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run56.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a6))).map Grid.toRows)
private def box36647_6_gram403_run64 : Option (Grid 11) := box36647_6_gram403_run64Rows.map Grid.ofRows
private theorem box36647_6_gram403_run64_eq : (box36647_6_gram403_run56.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a6)) = box36647_6_gram403_run64 := by decide +kernel

private def box36647_6_gram403_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run64.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a1))).map Grid.toRows)
private def box36647_6_gram403_run72 : Option (Grid 11) := box36647_6_gram403_run72Rows.map Grid.ofRows
private theorem box36647_6_gram403_run72_eq : (box36647_6_gram403_run64.bind (run row36647Orientation.signs 8 0x54313120321031a95397329795a6927676a572a59354a7924382937292a1)) = box36647_6_gram403_run72 := by decide +kernel

private def box36647_6_gram403_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram403_run72.bind (run row36647Orientation.signs 7 0x54313120321031a95397329795a6))).map Grid.toRows)
private def box36647_6_gram403_run80 : Option (Grid 11) := box36647_6_gram403_run80Rows.map Grid.ofRows
private theorem box36647_6_gram403_run80_eq : (box36647_6_gram403_run72.bind (run row36647Orientation.signs 7 0x54313120321031a95397329795a6)) = box36647_6_gram403_run80 := by decide +kernel

private theorem box36647_6_gram403_run : box36647_6_gram401_right.bind (run row36647Orientation.signs 87 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a69276a465a26571659564615231203210) = box36647_6_gram403_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a69276a465a26571659564615231203210 box36647_6_gram403_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a6 box36647_6_gram403_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a49154 box36647_6_gram403_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a16521658254 box36647_6_gram403_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a961 box36647_6_gram403_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a792 box36647_6_gram403_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561 box36647_6_gram403_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692 box36647_6_gram403_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a6 box36647_6_gram403_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x54313120321031a95397329795a6927676a572a59354a7924382937292a1 box36647_6_gram403_run72_eq (box36647_6_gram403_run80_eq))))))))))

def box36647_6_gram403 : Tree 11 := .close 87 0x54313120321031a95397329795a6927676a572a59354a7924382937292a17691a96195613120321043a8539795a682a6927686a572a531849154a7927692a3929372437293a192a18691a9619561854181a9927672a598a491649154a7927692a961956172a59154a792a791a96195619276915495617651a165216582549154615495626152854181a992a4915471542154a4529842a961745182a642a69276a465a26571659564615231203210
private theorem box36647_6_gram403_checked : box36647_6_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram401_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram403_run (by decide +kernel)

def box36647_6_gram401 : Tree 11 := .split 14 0x3120321031204251a96482542154425121a66194915442a6a4659564 5 6 (82749342637072) box36647_6_gram402 box36647_6_gram403
private theorem box36647_6_gram401_checked : box36647_6_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram400_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram401_run box36647_6_gram401_left_eq box36647_6_gram401_right_eq box36647_6_gram402_checked box36647_6_gram403_checked

private def box36647_6_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram400_right.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9915442a6a9649864956486546154a451))).map Grid.toRows)
private def box36647_6_gram404_run0 : Option (Grid 11) := box36647_6_gram404_run0Rows.map Grid.ofRows
private theorem box36647_6_gram404_run0_eq : (box36647_6_gram400_right.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9915442a6a9649864956486546154a451)) = box36647_6_gram404_run0 := by decide +kernel

private def box36647_6_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_run0.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9))).map Grid.toRows)
private def box36647_6_gram404_run8 : Option (Grid 11) := box36647_6_gram404_run8Rows.map Grid.ofRows
private theorem box36647_6_gram404_run8_eq : (box36647_6_gram404_run0.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9)) = box36647_6_gram404_run8 := by decide +kernel

private def box36647_6_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_run8.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a9614251))).map Grid.toRows)
private def box36647_6_gram404_run16 : Option (Grid 11) := box36647_6_gram404_run16Rows.map Grid.ofRows
private theorem box36647_6_gram404_run16_eq : (box36647_6_gram404_run8.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a9614251)) = box36647_6_gram404_run16 := by decide +kernel

private def box36647_6_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_run16.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a96184))).map Grid.toRows)
private def box36647_6_gram404_run24 : Option (Grid 11) := box36647_6_gram404_run24Rows.map Grid.ofRows
private theorem box36647_6_gram404_run24_eq : (box36647_6_gram404_run16.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a96184)) = box36647_6_gram404_run24 := by decide +kernel

private def box36647_6_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_run24.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a96195618541))).map Grid.toRows)
private def box36647_6_gram404_run32 : Option (Grid 11) := box36647_6_gram404_run32Rows.map Grid.ofRows
private theorem box36647_6_gram404_run32_eq : (box36647_6_gram404_run24.bind (run row36647Orientation.signs 8 0x618481a99864865482549154a96195618541)) = box36647_6_gram404_run32 := by decide +kernel

private def box36647_6_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_run32.bind (run row36647Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36647_6_gram404_run40 : Option (Grid 11) := box36647_6_gram404_run40Rows.map Grid.ofRows
private theorem box36647_6_gram404_run40_eq : (box36647_6_gram404_run32.bind (run row36647Orientation.signs 1 0x6184)) = box36647_6_gram404_run40 := by decide +kernel

private theorem box36647_6_gram404_run : box36647_6_gram400_right.bind (run row36647Orientation.signs 41 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9915442a6a9649864956486546154a451) = box36647_6_gram404_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9915442a6a9649864956486546154a451 box36647_6_gram404_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9 box36647_6_gram404_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a9614251 box36647_6_gram404_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a96184 box36647_6_gram404_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x618481a99864865482549154a96195618541 box36647_6_gram404_run32_eq (box36647_6_gram404_run40_eq)))))

private def box36647_6_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram404_run40 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram404_left : Option (Grid 11) := box36647_6_gram404_leftRows.map Grid.ofRows
private theorem box36647_6_gram404_left_eq : splitChild? row36647Orientation.signs box36647_6_gram404_run40 0 0 5 6 (82749342637072) false = box36647_6_gram404_left := by decide +kernel

private def box36647_6_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram404_run40 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram404_right : Option (Grid 11) := box36647_6_gram404_rightRows.map Grid.ofRows
private theorem box36647_6_gram404_right_eq : splitChild? row36647Orientation.signs box36647_6_gram404_run40 0 0 5 6 (82749342637072) true = box36647_6_gram404_right := by decide +kernel

private def box36647_6_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_left.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6a465a2654265a1657165216561546152))).map Grid.toRows)
private def box36647_6_gram405_run0 : Option (Grid 11) := box36647_6_gram405_run0Rows.map Grid.ofRows
private theorem box36647_6_gram405_run0_eq : (box36647_6_gram404_left.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6a465a2654265a1657165216561546152)) = box36647_6_gram405_run0 := by decide +kernel

private def box36647_6_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram405_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6))).map Grid.toRows)
private def box36647_6_gram405_run8 : Option (Grid 11) := box36647_6_gram405_run8Rows.map Grid.ofRows
private theorem box36647_6_gram405_run8_eq : (box36647_6_gram405_run0.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6)) = box36647_6_gram405_run8 := by decide +kernel

private def box36647_6_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram405_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a96195613120))).map Grid.toRows)
private def box36647_6_gram405_run16 : Option (Grid 11) := box36647_6_gram405_run16Rows.map Grid.ofRows
private theorem box36647_6_gram405_run16_eq : (box36647_6_gram405_run8.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a96195613120)) = box36647_6_gram405_run16 := by decide +kernel

private def box36647_6_gram405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram405_run16.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154))).map Grid.toRows)
private def box36647_6_gram405_run24 : Option (Grid 11) := box36647_6_gram405_run24Rows.map Grid.ofRows
private theorem box36647_6_gram405_run24_eq : (box36647_6_gram405_run16.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154)) = box36647_6_gram405_run24 := by decide +kernel

private def box36647_6_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram405_run24.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691))).map Grid.toRows)
private def box36647_6_gram405_run32 : Option (Grid 11) := box36647_6_gram405_run32Rows.map Grid.ofRows
private theorem box36647_6_gram405_run32_eq : (box36647_6_gram405_run24.bind (run row36647Orientation.signs 8 0x87428732321082a9319791547154749295a6749672a5a792984293a17691)) = box36647_6_gram405_run32 := by decide +kernel

private def box36647_6_gram405_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram405_run32.bind (run row36647Orientation.signs 7 0x87428732321082a9319791547154))).map Grid.toRows)
private def box36647_6_gram405_run40 : Option (Grid 11) := box36647_6_gram405_run40Rows.map Grid.ofRows
private theorem box36647_6_gram405_run40_eq : (box36647_6_gram405_run32.bind (run row36647Orientation.signs 7 0x87428732321082a9319791547154)) = box36647_6_gram405_run40 := by decide +kernel

private theorem box36647_6_gram405_run : box36647_6_gram404_left.bind (run row36647Orientation.signs 47 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6a465a2654265a1657165216561546152) = box36647_6_gram405_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6a465a2654265a1657165216561546152 box36647_6_gram405_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6 box36647_6_gram405_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a96195613120 box36647_6_gram405_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154 box36647_6_gram405_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x87428732321082a9319791547154749295a6749672a5a792984293a17691 box36647_6_gram405_run32_eq (box36647_6_gram405_run40_eq)))))

def box36647_6_gram405 : Tree 11 := .close 47 0x87428732321082a9319791547154749295a6749672a5a792984293a17691a96195613120321082a992a672a59154a792769298429542a791a9619561312092a491547154a4529561745192a682a6a465a2654265a1657165216561546152
private theorem box36647_6_gram405_checked : box36647_6_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram404_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram405_run (by decide +kernel)

private def box36647_6_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram404_right.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265a1657165216561848654915461529561))).map Grid.toRows)
private def box36647_6_gram406_run0 : Option (Grid 11) := box36647_6_gram406_run0Rows.map Grid.ofRows
private theorem box36647_6_gram406_run0_eq : (box36647_6_gram404_right.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265a1657165216561848654915461529561)) = box36647_6_gram406_run0 := by decide +kernel

private def box36647_6_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run0.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265))).map Grid.toRows)
private def box36647_6_gram406_run8 : Option (Grid 11) := box36647_6_gram406_run8Rows.map Grid.ofRows
private theorem box36647_6_gram406_run8_eq : (box36647_6_gram406_run0.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265)) = box36647_6_gram406_run8 := by decide +kernel

private def box36647_6_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run8.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a452))).map Grid.toRows)
private def box36647_6_gram406_run16 : Option (Grid 11) := box36647_6_gram406_run16Rows.map Grid.ofRows
private theorem box36647_6_gram406_run16_eq : (box36647_6_gram406_run8.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a452)) = box36647_6_gram406_run16 := by decide +kernel

private def box36647_6_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run16.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a961956131203210))).map Grid.toRows)
private def box36647_6_gram406_run24 : Option (Grid 11) := box36647_6_gram406_run24Rows.map Grid.ofRows
private theorem box36647_6_gram406_run24_eq : (box36647_6_gram406_run16.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a961956131203210)) = box36647_6_gram406_run24 := by decide +kernel

private def box36647_6_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run24.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562))).map Grid.toRows)
private def box36647_6_gram406_run32 : Option (Grid 11) := box36647_6_gram406_run32Rows.map Grid.ofRows
private theorem box36647_6_gram406_run32_eq : (box36647_6_gram406_run24.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562)) = box36647_6_gram406_run32 := by decide +kernel

private def box36647_6_gram406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run32.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a18691956131203210))).map Grid.toRows)
private def box36647_6_gram406_run40 : Option (Grid 11) := box36647_6_gram406_run40Rows.map Grid.ofRows
private theorem box36647_6_gram406_run40_eq : (box36647_6_gram406_run32.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a18691956131203210)) = box36647_6_gram406_run40 := by decide +kernel

private def box36647_6_gram406_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run40.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a16561849154715421549372))).map Grid.toRows)
private def box36647_6_gram406_run48 : Option (Grid 11) := box36647_6_gram406_run48Rows.map Grid.ofRows
private theorem box36647_6_gram406_run48_eq : (box36647_6_gram406_run40.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a16561849154715421549372)) = box36647_6_gram406_run48 := by decide +kernel

private def box36647_6_gram406_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run48.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a96195613120))).map Grid.toRows)
private def box36647_6_gram406_run56 : Option (Grid 11) := box36647_6_gram406_run56Rows.map Grid.ofRows
private theorem box36647_6_gram406_run56_eq : (box36647_6_gram406_run48.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a96195613120)) = box36647_6_gram406_run56 := by decide +kernel

private def box36647_6_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run56.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a1))).map Grid.toRows)
private def box36647_6_gram406_run64 : Option (Grid 11) := box36647_6_gram406_run64Rows.map Grid.ofRows
private theorem box36647_6_gram406_run64_eq : (box36647_6_gram406_run56.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a1)) = box36647_6_gram406_run64 := by decide +kernel

private def box36647_6_gram406_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run64.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a67496))).map Grid.toRows)
private def box36647_6_gram406_run72 : Option (Grid 11) := box36647_6_gram406_run72Rows.map Grid.ofRows
private theorem box36647_6_gram406_run72_eq : (box36647_6_gram406_run64.bind (run row36647Orientation.signs 8 0x72313120321031973274915471542154749243829561321043a882a67496)) = box36647_6_gram406_run72 := by decide +kernel

private def box36647_6_gram406_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram406_run72.bind (run row36647Orientation.signs 7 0x7231312032103197327491547154))).map Grid.toRows)
private def box36647_6_gram406_run80 : Option (Grid 11) := box36647_6_gram406_run80Rows.map Grid.ofRows
private theorem box36647_6_gram406_run80_eq : (box36647_6_gram406_run72.bind (run row36647Orientation.signs 7 0x7231312032103197327491547154)) = box36647_6_gram406_run80 := by decide +kernel

private theorem box36647_6_gram406_run : box36647_6_gram404_right.bind (run row36647Orientation.signs 87 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265a1657165216561848654915461529561) = box36647_6_gram406_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265a1657165216561848654915461529561 box36647_6_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265 box36647_6_gram406_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a452 box36647_6_gram406_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a961956131203210 box36647_6_gram406_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562 box36647_6_gram406_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a18691956131203210 box36647_6_gram406_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a16561849154715421549372 box36647_6_gram406_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a96195613120 box36647_6_gram406_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a1 box36647_6_gram406_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x72313120321031973274915471542154749243829561321043a882a67496 box36647_6_gram406_run72_eq (box36647_6_gram406_run80_eq))))))))))

def box36647_6_gram406 : Tree 11 := .close 87 0x72313120321031973274915471542154749243829561321043a882a674964296927676a572a5a7659154a34293a192a1a79186917691a391a9619561312032104296a165618491547154215493724372a452984292a1869195613120321074964296927672a592a4915421549562a4529842a7917691a9619561312032104296927692a47694915471549562a45292a195617451312082a642a69276a265a1657165216561848654915461529561
private theorem box36647_6_gram406_checked : box36647_6_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram406_run (by decide +kernel)

def box36647_6_gram404 : Tree 11 := .split 41 0x618481a99864865482549154a9619561854181a96184a96181a96184a96181a961846152a961425181a921546152a961425121a6618481a9a961615221a6618481a9915442a6a9649864956486546154a451 5 6 (82749342637072) box36647_6_gram405 box36647_6_gram406
private theorem box36647_6_gram404_checked : box36647_6_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram400_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram404_run box36647_6_gram404_left_eq box36647_6_gram404_right_eq box36647_6_gram405_checked box36647_6_gram406_checked

def box36647_6_gram400 : Tree 11 := .split 3 0xa49686949864 4 5 (108188775249349) box36647_6_gram401 box36647_6_gram404
private theorem box36647_6_gram400_checked : box36647_6_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram399_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram400_run box36647_6_gram400_left_eq box36647_6_gram400_right_eq box36647_6_gram401_checked box36647_6_gram404_checked

private def box36647_6_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram399_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_6_gram407_run0 : Option (Grid 11) := box36647_6_gram407_run0Rows.map Grid.ofRows
private theorem box36647_6_gram407_run0_eq : (box36647_6_gram399_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_6_gram407_run0 := by decide +kernel

private theorem box36647_6_gram407_run : box36647_6_gram399_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_6_gram407_run0 :=
  box36647_6_gram407_run0_eq

private def box36647_6_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram407_run0 0 0 4 5 (108188775249349) false).map Grid.toRows)
private def box36647_6_gram407_left : Option (Grid 11) := box36647_6_gram407_leftRows.map Grid.ofRows
private theorem box36647_6_gram407_left_eq : splitChild? row36647Orientation.signs box36647_6_gram407_run0 0 0 4 5 (108188775249349) false = box36647_6_gram407_left := by decide +kernel

private def box36647_6_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram407_run0 0 0 4 5 (108188775249349) true).map Grid.toRows)
private def box36647_6_gram407_right : Option (Grid 11) := box36647_6_gram407_rightRows.map Grid.ofRows
private theorem box36647_6_gram407_right_eq : splitChild? row36647Orientation.signs box36647_6_gram407_run0 0 0 4 5 (108188775249349) true = box36647_6_gram407_right := by decide +kernel

private def box36647_6_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram407_left.bind (run row36647Orientation.signs 6 0x425142a621a6a46561949154))).map Grid.toRows)
private def box36647_6_gram408_run0 : Option (Grid 11) := box36647_6_gram408_run0Rows.map Grid.ofRows
private theorem box36647_6_gram408_run0_eq : (box36647_6_gram407_left.bind (run row36647Orientation.signs 6 0x425142a621a6a46561949154)) = box36647_6_gram408_run0 := by decide +kernel

private theorem box36647_6_gram408_run : box36647_6_gram407_left.bind (run row36647Orientation.signs 6 0x425142a621a6a46561949154) = box36647_6_gram408_run0 :=
  box36647_6_gram408_run0_eq

def box36647_6_gram408 : Tree 11 := .close 6 0x425142a621a6a46561949154
private theorem box36647_6_gram408_checked : box36647_6_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram407_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram408_run (by decide +kernel)

private def box36647_6_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram407_right.bind (run row36647Orientation.signs 7 0x425142a621a6a46561949154a451))).map Grid.toRows)
private def box36647_6_gram409_run0 : Option (Grid 11) := box36647_6_gram409_run0Rows.map Grid.ofRows
private theorem box36647_6_gram409_run0_eq : (box36647_6_gram407_right.bind (run row36647Orientation.signs 7 0x425142a621a6a46561949154a451)) = box36647_6_gram409_run0 := by decide +kernel

private theorem box36647_6_gram409_run : box36647_6_gram407_right.bind (run row36647Orientation.signs 7 0x425142a621a6a46561949154a451) = box36647_6_gram409_run0 :=
  box36647_6_gram409_run0_eq

def box36647_6_gram409 : Tree 11 := .close 7 0x425142a621a6a46561949154a451
private theorem box36647_6_gram409_checked : box36647_6_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram407_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram409_run (by decide +kernel)

def box36647_6_gram407 : Tree 11 := .split 1 0x9564 4 5 (108188775249349) box36647_6_gram408 box36647_6_gram409
private theorem box36647_6_gram407_checked : box36647_6_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram399_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram407_run box36647_6_gram407_left_eq box36647_6_gram407_right_eq box36647_6_gram408_checked box36647_6_gram409_checked

def box36647_6_gram399 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram400 box36647_6_gram407
private theorem box36647_6_gram399_checked : box36647_6_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram389_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram399_run box36647_6_gram399_left_eq box36647_6_gram399_right_eq box36647_6_gram400_checked box36647_6_gram407_checked

def box36647_6_gram389 : Tree 11 := .split 0 0x0 5 6 (70029626330934) box36647_6_gram390 box36647_6_gram399
theorem box36647_6_gram389_checked : box36647_6_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram388_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram389_run box36647_6_gram389_left_eq box36647_6_gram389_right_eq box36647_6_gram390_checked box36647_6_gram399_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
