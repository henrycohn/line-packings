module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram955_right.bind (run row17503Orientation.signs 2 0xa285a083))).map Grid.toRows)
private def box17503_5_gram983_run0 : Option (Grid 11) := box17503_5_gram983_run0Rows.map Grid.ofRows
private theorem box17503_5_gram983_run0_eq : (box17503_5_gram955_right.bind (run row17503Orientation.signs 2 0xa285a083)) = box17503_5_gram983_run0 := by decide +kernel

private theorem box17503_5_gram983_run : box17503_5_gram955_right.bind (run row17503Orientation.signs 2 0xa285a083) = box17503_5_gram983_run0 :=
  box17503_5_gram983_run0_eq

private def box17503_5_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram983_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram983_left : Option (Grid 11) := box17503_5_gram983_leftRows.map Grid.ofRows
private theorem box17503_5_gram983_left_eq : splitChild? row17503Orientation.signs box17503_5_gram983_run0 0 0 1 8 (172069478299726) false = box17503_5_gram983_left := by decide +kernel

private def box17503_5_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram983_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram983_right : Option (Grid 11) := box17503_5_gram983_rightRows.map Grid.ofRows
private theorem box17503_5_gram983_right_eq : splitChild? row17503Orientation.signs box17503_5_gram983_run0 0 0 1 8 (172069478299726) true = box17503_5_gram983_right := by decide +kernel

private def box17503_5_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram983_left.bind (run row17503Orientation.signs 7 0x93819184438184a040a1a0818031))).map Grid.toRows)
private def box17503_5_gram984_run0 : Option (Grid 11) := box17503_5_gram984_run0Rows.map Grid.ofRows
private theorem box17503_5_gram984_run0_eq : (box17503_5_gram983_left.bind (run row17503Orientation.signs 7 0x93819184438184a040a1a0818031)) = box17503_5_gram984_run0 := by decide +kernel

private theorem box17503_5_gram984_run : box17503_5_gram983_left.bind (run row17503Orientation.signs 7 0x93819184438184a040a1a0818031) = box17503_5_gram984_run0 :=
  box17503_5_gram984_run0_eq

private def box17503_5_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram984_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram984_left : Option (Grid 11) := box17503_5_gram984_leftRows.map Grid.ofRows
private theorem box17503_5_gram984_left_eq : splitChild? row17503Orientation.signs box17503_5_gram984_run0 0 0 1 10 (132957403678015) false = box17503_5_gram984_left := by decide +kernel

private def box17503_5_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram984_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram984_right : Option (Grid 11) := box17503_5_gram984_rightRows.map Grid.ofRows
private theorem box17503_5_gram984_right_eq : splitChild? row17503Orientation.signs box17503_5_gram984_run0 0 0 1 10 (132957403678015) true = box17503_5_gram984_right := by decide +kernel

private def box17503_5_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram984_left.bind (run row17503Orientation.signs 7 0x9183918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_5_gram985_run0 : Option (Grid 11) := box17503_5_gram985_run0Rows.map Grid.ofRows
private theorem box17503_5_gram985_run0_eq : (box17503_5_gram984_left.bind (run row17503Orientation.signs 7 0x9183918487a384a140a1a381a081)) = box17503_5_gram985_run0 := by decide +kernel

private theorem box17503_5_gram985_run : box17503_5_gram984_left.bind (run row17503Orientation.signs 7 0x9183918487a384a140a1a381a081) = box17503_5_gram985_run0 :=
  box17503_5_gram985_run0_eq

private def box17503_5_gram985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram985_run0 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram985_left : Option (Grid 11) := box17503_5_gram985_leftRows.map Grid.ofRows
private theorem box17503_5_gram985_left_eq : splitChild? row17503Orientation.signs box17503_5_gram985_run0 0 0 8 10 (-5278362381398) false = box17503_5_gram985_left := by decide +kernel

private def box17503_5_gram985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram985_run0 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram985_right : Option (Grid 11) := box17503_5_gram985_rightRows.map Grid.ofRows
private theorem box17503_5_gram985_right_eq : splitChild? row17503Orientation.signs box17503_5_gram985_run0 0 0 8 10 (-5278362381398) true = box17503_5_gram985_right := by decide +kernel

private def box17503_5_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram985_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251923175a893a871a851a8a38787a1a941))).map Grid.toRows)
private def box17503_5_gram986_run0 : Option (Grid 11) := box17503_5_gram986_run0Rows.map Grid.ofRows
private theorem box17503_5_gram986_run0_eq : (box17503_5_gram985_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251923175a893a871a851a8a38787a1a941)) = box17503_5_gram986_run0 := by decide +kernel

private def box17503_5_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram986_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251))).map Grid.toRows)
private def box17503_5_gram986_run8 : Option (Grid 11) := box17503_5_gram986_run8Rows.map Grid.ofRows
private theorem box17503_5_gram986_run8_eq : (box17503_5_gram986_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697817251)) = box17503_5_gram986_run8 := by decide +kernel

private theorem box17503_5_gram986_run : box17503_5_gram985_left.bind (run row17503Orientation.signs 16 0x93212130321021977296927697817251923175a893a871a851a8a38787a1a941) = box17503_5_gram986_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93212130321021977296927697817251923175a893a871a851a8a38787a1a941 box17503_5_gram986_run0_eq (box17503_5_gram986_run8_eq)

def box17503_5_gram986 : Tree 11 := .close 16 0x93212130321021977296927697817251923175a893a871a851a8a38787a1a941
private theorem box17503_5_gram986_checked : box17503_5_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram985_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram986_run (by decide +kernel)

private def box17503_5_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram985_right.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a851a8918487a3a981a081a94184a0a380))).map Grid.toRows)
private def box17503_5_gram987_run0 : Option (Grid 11) := box17503_5_gram987_run0Rows.map Grid.ofRows
private theorem box17503_5_gram987_run0_eq : (box17503_5_gram985_right.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a851a8918487a3a981a081a94184a0a380)) = box17503_5_gram987_run0 := by decide +kernel

private def box17503_5_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram987_run0.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a8))).map Grid.toRows)
private def box17503_5_gram987_run8 : Option (Grid 11) := box17503_5_gram987_run8Rows.map Grid.ofRows
private theorem box17503_5_gram987_run8_eq : (box17503_5_gram987_run0.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a8)) = box17503_5_gram987_run8 := by decide +kernel

private def box17503_5_gram987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram987_run8.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a871a8a387218772969184978391838173))).map Grid.toRows)
private def box17503_5_gram987_run16 : Option (Grid 11) := box17503_5_gram987_run16Rows.map Grid.ofRows
private theorem box17503_5_gram987_run16_eq : (box17503_5_gram987_run8.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a871a8a387218772969184978391838173)) = box17503_5_gram987_run16 := by decide +kernel

private def box17503_5_gram987_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram987_run16.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a8))).map Grid.toRows)
private def box17503_5_gram987_run24 : Option (Grid 11) := box17503_5_gram987_run24Rows.map Grid.ofRows
private theorem box17503_5_gram987_run24_eq : (box17503_5_gram987_run16.bind (run row17503Orientation.signs 8 0x906260323271923190312130321093a8)) = box17503_5_gram987_run24 := by decide +kernel

private theorem box17503_5_gram987_run : box17503_5_gram985_right.bind (run row17503Orientation.signs 32 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a851a8918487a3a981a081a94184a0a380) = box17503_5_gram987_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a851a8918487a3a981a081a94184a0a380 box17503_5_gram987_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a8 box17503_5_gram987_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x906260323271923190312130321093a871a8a387218772969184978391838173 box17503_5_gram987_run16_eq (box17503_5_gram987_run24_eq)))

def box17503_5_gram987 : Tree 11 := .close 32 0x906260323271923190312130321093a871a8a38721877296918497839183817387a192717251923184a075a893a871a851a8918487a3a981a081a94184a0a380
private theorem box17503_5_gram987_checked : box17503_5_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram985_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram987_run (by decide +kernel)

def box17503_5_gram985 : Tree 11 := .split 7 0x9183918487a384a140a1a381a081 8 10 (-5278362381398) box17503_5_gram986 box17503_5_gram987
private theorem box17503_5_gram985_checked : box17503_5_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram984_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram985_run box17503_5_gram985_left_eq box17503_5_gram985_right_eq box17503_5_gram986_checked box17503_5_gram987_checked

private def box17503_5_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram984_right.bind (run row17503Orientation.signs 8 0x918393a8a94143989184918351a484a140a1a371a041))).map Grid.toRows)
private def box17503_5_gram988_run0 : Option (Grid 11) := box17503_5_gram988_run0Rows.map Grid.ofRows
private theorem box17503_5_gram988_run0_eq : (box17503_5_gram984_right.bind (run row17503Orientation.signs 8 0x918393a8a94143989184918351a484a140a1a371a041)) = box17503_5_gram988_run0 := by decide +kernel

private def box17503_5_gram988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram988_run0.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_5_gram988_run8 : Option (Grid 11) := box17503_5_gram988_run8Rows.map Grid.ofRows
private theorem box17503_5_gram988_run8_eq : (box17503_5_gram988_run0.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_5_gram988_run8 := by decide +kernel

private theorem box17503_5_gram988_run : box17503_5_gram984_right.bind (run row17503Orientation.signs 11 0x918393a8a94143989184918351a484a140a1a371a041) = box17503_5_gram988_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x918393a8a94143989184918351a484a140a1a371a041 box17503_5_gram988_run0_eq (box17503_5_gram988_run8_eq)

private def box17503_5_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram988_run8 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram988_left : Option (Grid 11) := box17503_5_gram988_leftRows.map Grid.ofRows
private theorem box17503_5_gram988_left_eq : splitChild? row17503Orientation.signs box17503_5_gram988_run8 0 0 8 10 (-5278362381398) false = box17503_5_gram988_left := by decide +kernel

private def box17503_5_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram988_run8 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram988_right : Option (Grid 11) := box17503_5_gram988_rightRows.map Grid.ofRows
private theorem box17503_5_gram988_right_eq : splitChild? row17503Orientation.signs box17503_5_gram988_run8 0 0 8 10 (-5278362381398) true = box17503_5_gram988_right := by decide +kernel

private def box17503_5_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram988_left.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0a28582a0a28582a0a25153a851a8a381))).map Grid.toRows)
private def box17503_5_gram989_run0 : Option (Grid 11) := box17503_5_gram989_run0Rows.map Grid.ofRows
private theorem box17503_5_gram989_run0_eq : (box17503_5_gram988_left.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0a28582a0a28582a0a25153a851a8a381)) = box17503_5_gram989_run0 := by decide +kernel

private def box17503_5_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram989_run0.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0))).map Grid.toRows)
private def box17503_5_gram989_run8 : Option (Grid 11) := box17503_5_gram989_run8Rows.map Grid.ofRows
private theorem box17503_5_gram989_run8_eq : (box17503_5_gram989_run0.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0)) = box17503_5_gram989_run8 := by decide +kernel

private def box17503_5_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram989_run8.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0))).map Grid.toRows)
private def box17503_5_gram989_run16 : Option (Grid 11) := box17503_5_gram989_run16Rows.map Grid.ofRows
private theorem box17503_5_gram989_run16_eq : (box17503_5_gram989_run8.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0)) = box17503_5_gram989_run16 := by decide +kernel

private def box17503_5_gram989_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram989_run16.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941))).map Grid.toRows)
private def box17503_5_gram989_run24 : Option (Grid 11) := box17503_5_gram989_run24Rows.map Grid.ofRows
private theorem box17503_5_gram989_run24_eq : (box17503_5_gram989_run16.bind (run row17503Orientation.signs 8 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941)) = box17503_5_gram989_run24 := by decide +kernel

private def box17503_5_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram989_run24.bind (run row17503Orientation.signs 5 0x92a84298a28582a0a285))).map Grid.toRows)
private def box17503_5_gram989_run32 : Option (Grid 11) := box17503_5_gram989_run32Rows.map Grid.ofRows
private theorem box17503_5_gram989_run32_eq : (box17503_5_gram989_run24.bind (run row17503Orientation.signs 5 0x92a84298a28582a0a285)) = box17503_5_gram989_run32 := by decide +kernel

private theorem box17503_5_gram989_run : box17503_5_gram988_left.bind (run row17503Orientation.signs 37 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0a28582a0a28582a0a25153a851a8a381) = box17503_5_gram989_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0a28582a0a28582a0a25153a851a8a381 box17503_5_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0 box17503_5_gram989_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0 box17503_5_gram989_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941 box17503_5_gram989_run24_eq (box17503_5_gram989_run32_eq))))

private def box17503_5_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram989_run32 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram989_left : Option (Grid 11) := box17503_5_gram989_leftRows.map Grid.ofRows
private theorem box17503_5_gram989_left_eq : splitChild? row17503Orientation.signs box17503_5_gram989_run32 0 0 1 8 (159705755286427) false = box17503_5_gram989_left := by decide +kernel

private def box17503_5_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram989_run32 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram989_right : Option (Grid 11) := box17503_5_gram989_rightRows.map Grid.ofRows
private theorem box17503_5_gram989_right_eq : splitChild? row17503Orientation.signs box17503_5_gram989_run32 0 0 1 8 (159705755286427) true = box17503_5_gram989_right := by decide +kernel

private def box17503_5_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram989_left.bind (run row17503Orientation.signs 8 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3a94384a1a981a3814381a08140818031))).map Grid.toRows)
private def box17503_5_gram990_run0 : Option (Grid 11) := box17503_5_gram990_run0Rows.map Grid.ofRows
private theorem box17503_5_gram990_run0_eq : (box17503_5_gram989_left.bind (run row17503Orientation.signs 8 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3a94384a1a981a3814381a08140818031)) = box17503_5_gram990_run0 := by decide +kernel

private def box17503_5_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram990_run0.bind (run row17503Orientation.signs 8 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3))).map Grid.toRows)
private def box17503_5_gram990_run8 : Option (Grid 11) := box17503_5_gram990_run8Rows.map Grid.ofRows
private theorem box17503_5_gram990_run8_eq : (box17503_5_gram990_run0.bind (run row17503Orientation.signs 8 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3)) = box17503_5_gram990_run8 := by decide +kernel

private def box17503_5_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram990_run8.bind (run row17503Orientation.signs 8 0x9076908497836073639287a1923190314031))).map Grid.toRows)
private def box17503_5_gram990_run16 : Option (Grid 11) := box17503_5_gram990_run16Rows.map Grid.ofRows
private theorem box17503_5_gram990_run16_eq : (box17503_5_gram990_run8.bind (run row17503Orientation.signs 8 0x9076908497836073639287a1923190314031)) = box17503_5_gram990_run16 := by decide +kernel

private def box17503_5_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram990_run16.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_5_gram990_run24 : Option (Grid 11) := box17503_5_gram990_run24Rows.map Grid.ofRows
private theorem box17503_5_gram990_run24_eq : (box17503_5_gram990_run16.bind (run row17503Orientation.signs 1 0x9076)) = box17503_5_gram990_run24 := by decide +kernel

private theorem box17503_5_gram990_run : box17503_5_gram989_left.bind (run row17503Orientation.signs 25 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3a94384a1a981a3814381a08140818031) = box17503_5_gram990_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3a94384a1a981a3814381a08140818031 box17503_5_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3 box17503_5_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9076908497836073639287a1923190314031 box17503_5_gram990_run16_eq (box17503_5_gram990_run24_eq)))

def box17503_5_gram990 : Tree 11 := .close 25 0x9076908497836073639287a192319031403184a03240213093a870a8439891a487a3a94384a1a981a3814381a08140818031
private theorem box17503_5_gram990_checked : box17503_5_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram989_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram990_run (by decide +kernel)

private def box17503_5_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram989_right.bind (run row17503Orientation.signs 8 0x943242a1a2519231932121305120321051a850a821a49184429384a14381a081803132402130))).map Grid.toRows)
private def box17503_5_gram991_run0 : Option (Grid 11) := box17503_5_gram991_run0Rows.map Grid.ofRows
private theorem box17503_5_gram991_run0_eq : (box17503_5_gram989_right.bind (run row17503Orientation.signs 8 0x943242a1a2519231932121305120321051a850a821a49184429384a14381a081803132402130)) = box17503_5_gram991_run0 := by decide +kernel

private def box17503_5_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram991_run0.bind (run row17503Orientation.signs 8 0x943242a1a2519231932121305120321051a850a821a4))).map Grid.toRows)
private def box17503_5_gram991_run8 : Option (Grid 11) := box17503_5_gram991_run8Rows.map Grid.ofRows
private theorem box17503_5_gram991_run8_eq : (box17503_5_gram991_run0.bind (run row17503Orientation.signs 8 0x943242a1a2519231932121305120321051a850a821a4)) = box17503_5_gram991_run8 := by decide +kernel

private def box17503_5_gram991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram991_run8.bind (run row17503Orientation.signs 3 0x943242a1a251))).map Grid.toRows)
private def box17503_5_gram991_run16 : Option (Grid 11) := box17503_5_gram991_run16Rows.map Grid.ofRows
private theorem box17503_5_gram991_run16_eq : (box17503_5_gram991_run8.bind (run row17503Orientation.signs 3 0x943242a1a251)) = box17503_5_gram991_run16 := by decide +kernel

private theorem box17503_5_gram991_run : box17503_5_gram989_right.bind (run row17503Orientation.signs 19 0x943242a1a2519231932121305120321051a850a821a49184429384a14381a081803132402130) = box17503_5_gram991_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x943242a1a2519231932121305120321051a850a821a49184429384a14381a081803132402130 box17503_5_gram991_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x943242a1a2519231932121305120321051a850a821a4 box17503_5_gram991_run8_eq (box17503_5_gram991_run16_eq))

def box17503_5_gram991 : Tree 11 := .close 19 0x943242a1a2519231932121305120321051a850a821a49184429384a14381a081803132402130
private theorem box17503_5_gram991_checked : box17503_5_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram989_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram991_run (by decide +kernel)

def box17503_5_gram989 : Tree 11 := .split 37 0x92a84298a28582a0a28582a03240a28582a093a84298a285a941923182a042a02130a2853285918382a0a28582a0a28582a093a8a285a94182a0a28582a0a28582a0a25153a851a8a381 1 8 (159705755286427) box17503_5_gram990 box17503_5_gram991
private theorem box17503_5_gram989_checked : box17503_5_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram988_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram989_run box17503_5_gram989_left_eq box17503_5_gram989_right_eq box17503_5_gram990_checked box17503_5_gram991_checked

private def box17503_5_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram988_right.bind (run row17503Orientation.signs 8 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8918487a384a1a981a381a081a941a380))).map Grid.toRows)
private def box17503_5_gram992_run0 : Option (Grid 11) := box17503_5_gram992_run0Rows.map Grid.ofRows
private theorem box17503_5_gram992_run0_eq : (box17503_5_gram988_right.bind (run row17503Orientation.signs 8 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8918487a384a1a981a381a081a941a380)) = box17503_5_gram992_run0 := by decide +kernel

private def box17503_5_gram992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram992_run0.bind (run row17503Orientation.signs 8 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8))).map Grid.toRows)
private def box17503_5_gram992_run8 : Option (Grid 11) := box17503_5_gram992_run8Rows.map Grid.ofRows
private theorem box17503_5_gram992_run8_eq : (box17503_5_gram992_run0.bind (run row17503Orientation.signs 8 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8)) = box17503_5_gram992_run8 := by decide +kernel

private def box17503_5_gram992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram992_run8.bind (run row17503Orientation.signs 8 0x4098907660729031403184a097a870a8439872969783))).map Grid.toRows)
private def box17503_5_gram992_run16 : Option (Grid 11) := box17503_5_gram992_run16Rows.map Grid.ofRows
private theorem box17503_5_gram992_run16_eq : (box17503_5_gram992_run8.bind (run row17503Orientation.signs 8 0x4098907660729031403184a097a870a8439872969783)) = box17503_5_gram992_run16 := by decide +kernel

private def box17503_5_gram992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram992_run16.bind (run row17503Orientation.signs 3 0x409890766072))).map Grid.toRows)
private def box17503_5_gram992_run24 : Option (Grid 11) := box17503_5_gram992_run24Rows.map Grid.ofRows
private theorem box17503_5_gram992_run24_eq : (box17503_5_gram992_run16.bind (run row17503Orientation.signs 3 0x409890766072)) = box17503_5_gram992_run24 := by decide +kernel

private theorem box17503_5_gram992_run : box17503_5_gram988_right.bind (run row17503Orientation.signs 27 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8918487a384a1a981a381a081a941a380) = box17503_5_gram992_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8918487a384a1a981a381a081a941a380 box17503_5_gram992_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8 box17503_5_gram992_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x4098907660729031403184a097a870a8439872969783 box17503_5_gram992_run16_eq (box17503_5_gram992_run24_eq)))

def box17503_5_gram992 : Tree 11 := .close 27 0x4098907660729031403184a097a870a843987296978387a192717251a941923175a893a851a8918487a384a1a981a381a081a941a380
private theorem box17503_5_gram992_checked : box17503_5_gram992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram988_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram992_run (by decide +kernel)

def box17503_5_gram988 : Tree 11 := .split 11 0x918393a8a94143989184918351a484a140a1a371a041 8 10 (-5278362381398) box17503_5_gram989 box17503_5_gram992
private theorem box17503_5_gram988_checked : box17503_5_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram984_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram988_run box17503_5_gram988_left_eq box17503_5_gram988_right_eq box17503_5_gram989_checked box17503_5_gram992_checked

def box17503_5_gram984 : Tree 11 := .split 7 0x93819184438184a040a1a0818031 1 10 (132957403678015) box17503_5_gram985 box17503_5_gram988
private theorem box17503_5_gram984_checked : box17503_5_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram983_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram984_run box17503_5_gram984_left_eq box17503_5_gram984_right_eq box17503_5_gram985_checked box17503_5_gram988_checked

private def box17503_5_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram983_right.bind (run row17503Orientation.signs 8 0x74519031918354a19381438151a89183a083a38184318031))).map Grid.toRows)
private def box17503_5_gram993_run0 : Option (Grid 11) := box17503_5_gram993_run0Rows.map Grid.ofRows
private theorem box17503_5_gram993_run0_eq : (box17503_5_gram983_right.bind (run row17503Orientation.signs 8 0x74519031918354a19381438151a89183a083a38184318031)) = box17503_5_gram993_run0 := by decide +kernel

private def box17503_5_gram993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram993_run0.bind (run row17503Orientation.signs 4 0x74519031918354a1))).map Grid.toRows)
private def box17503_5_gram993_run8 : Option (Grid 11) := box17503_5_gram993_run8Rows.map Grid.ofRows
private theorem box17503_5_gram993_run8_eq : (box17503_5_gram993_run0.bind (run row17503Orientation.signs 4 0x74519031918354a1)) = box17503_5_gram993_run8 := by decide +kernel

private theorem box17503_5_gram993_run : box17503_5_gram983_right.bind (run row17503Orientation.signs 12 0x74519031918354a19381438151a89183a083a38184318031) = box17503_5_gram993_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x74519031918354a19381438151a89183a083a38184318031 box17503_5_gram993_run0_eq (box17503_5_gram993_run8_eq)

private def box17503_5_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram993_run8 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram993_left : Option (Grid 11) := box17503_5_gram993_leftRows.map Grid.ofRows
private theorem box17503_5_gram993_left_eq : splitChild? row17503Orientation.signs box17503_5_gram993_run8 0 0 1 10 (132957403678015) false = box17503_5_gram993_left := by decide +kernel

private def box17503_5_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram993_run8 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram993_right : Option (Grid 11) := box17503_5_gram993_rightRows.map Grid.ofRows
private theorem box17503_5_gram993_right_eq : splitChild? row17503Orientation.signs box17503_5_gram993_run8 0 0 1 10 (132957403678015) true = box17503_5_gram993_right := by decide +kernel

private def box17503_5_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram993_left.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8439887a571a4918475a184a174a1a081))).map Grid.toRows)
private def box17503_5_gram994_run0 : Option (Grid 11) := box17503_5_gram994_run0Rows.map Grid.ofRows
private theorem box17503_5_gram994_run0_eq : (box17503_5_gram993_left.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8439887a571a4918475a184a174a1a081)) = box17503_5_gram994_run0 := by decide +kernel

private def box17503_5_gram994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_run0.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8))).map Grid.toRows)
private def box17503_5_gram994_run8 : Option (Grid 11) := box17503_5_gram994_run8Rows.map Grid.ofRows
private theorem box17503_5_gram994_run8_eq : (box17503_5_gram994_run0.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8)) = box17503_5_gram994_run8 := by decide +kernel

private def box17503_5_gram994_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_run8.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8))).map Grid.toRows)
private def box17503_5_gram994_run16 : Option (Grid 11) := box17503_5_gram994_run16Rows.map Grid.ofRows
private theorem box17503_5_gram994_run16_eq : (box17503_5_gram994_run8.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8)) = box17503_5_gram994_run16 := by decide +kernel

private def box17503_5_gram994_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_run16.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_5_gram994_run24 : Option (Grid 11) := box17503_5_gram994_run24Rows.map Grid.ofRows
private theorem box17503_5_gram994_run24_eq : (box17503_5_gram994_run16.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_5_gram994_run24 := by decide +kernel

private def box17503_5_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_run24.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_5_gram994_run32 : Option (Grid 11) := box17503_5_gram994_run32Rows.map Grid.ofRows
private theorem box17503_5_gram994_run32_eq : (box17503_5_gram994_run24.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a941)) = box17503_5_gram994_run32 := by decide +kernel

private def box17503_5_gram994_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_run32.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a941))).map Grid.toRows)
private def box17503_5_gram994_run40 : Option (Grid 11) := box17503_5_gram994_run40Rows.map Grid.ofRows
private theorem box17503_5_gram994_run40_eq : (box17503_5_gram994_run32.bind (run row17503Orientation.signs 8 0x93a891a872969271a94172969183927193a891a8729692a1a941)) = box17503_5_gram994_run40 := by decide +kernel

private def box17503_5_gram994_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_run40.bind (run row17503Orientation.signs 5 0x93a891a872969271a941))).map Grid.toRows)
private def box17503_5_gram994_run48 : Option (Grid 11) := box17503_5_gram994_run48Rows.map Grid.ofRows
private theorem box17503_5_gram994_run48_eq : (box17503_5_gram994_run40.bind (run row17503Orientation.signs 5 0x93a891a872969271a941)) = box17503_5_gram994_run48 := by decide +kernel

private theorem box17503_5_gram994_run : box17503_5_gram993_left.bind (run row17503Orientation.signs 53 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8439887a571a4918475a184a174a1a081) = box17503_5_gram994_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8439887a571a4918475a184a174a1a081 box17503_5_gram994_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8 box17503_5_gram994_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8 box17503_5_gram994_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_5_gram994_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a941 box17503_5_gram994_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a872969271a94172969183927193a891a8729692a1a941 box17503_5_gram994_run40_eq (box17503_5_gram994_run48_eq))))))

private def box17503_5_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram994_run48 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram994_left : Option (Grid 11) := box17503_5_gram994_leftRows.map Grid.ofRows
private theorem box17503_5_gram994_left_eq : splitChild? row17503Orientation.signs box17503_5_gram994_run48 0 0 8 10 (-5278362381398) false = box17503_5_gram994_left := by decide +kernel

private def box17503_5_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram994_run48 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram994_right : Option (Grid 11) := box17503_5_gram994_rightRows.map Grid.ofRows
private theorem box17503_5_gram994_right_eq : splitChild? row17503Orientation.signs box17503_5_gram994_run48 0 0 8 10 (-5278362381398) true = box17503_5_gram994_right := by decide +kernel

private def box17503_5_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_left.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a893a891a870a872969183a3819271a941))).map Grid.toRows)
private def box17503_5_gram995_run0 : Option (Grid 11) := box17503_5_gram995_run0Rows.map Grid.ofRows
private theorem box17503_5_gram995_run0_eq : (box17503_5_gram994_left.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a893a891a870a872969183a3819271a941)) = box17503_5_gram995_run0 := by decide +kernel

private def box17503_5_gram995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram995_run0.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a8))).map Grid.toRows)
private def box17503_5_gram995_run8 : Option (Grid 11) := box17503_5_gram995_run8Rows.map Grid.ofRows
private theorem box17503_5_gram995_run8_eq : (box17503_5_gram995_run0.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a8)) = box17503_5_gram995_run8 := by decide +kernel

private def box17503_5_gram995_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram995_run8.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a87296))).map Grid.toRows)
private def box17503_5_gram995_run16 : Option (Grid 11) := box17503_5_gram995_run16Rows.map Grid.ofRows
private theorem box17503_5_gram995_run16_eq : (box17503_5_gram995_run8.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a87296)) = box17503_5_gram995_run16 := by decide +kernel

private def box17503_5_gram995_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram995_run16.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296))).map Grid.toRows)
private def box17503_5_gram995_run24 : Option (Grid 11) := box17503_5_gram995_run24Rows.map Grid.ofRows
private theorem box17503_5_gram995_run24_eq : (box17503_5_gram995_run16.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296)) = box17503_5_gram995_run24 := by decide +kernel

private def box17503_5_gram995_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram995_run24.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183))).map Grid.toRows)
private def box17503_5_gram995_run32 : Option (Grid 11) := box17503_5_gram995_run32Rows.map Grid.ofRows
private theorem box17503_5_gram995_run32_eq : (box17503_5_gram995_run24.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183)) = box17503_5_gram995_run32 := by decide +kernel

private def box17503_5_gram995_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram995_run32.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4))).map Grid.toRows)
private def box17503_5_gram995_run40 : Option (Grid 11) := box17503_5_gram995_run40Rows.map Grid.ofRows
private theorem box17503_5_gram995_run40_eq : (box17503_5_gram995_run32.bind (run row17503Orientation.signs 8 0x409880949062927140318490431090a8409891a4)) = box17503_5_gram995_run40 := by decide +kernel

private def box17503_5_gram995_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram995_run40.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_5_gram995_run48 : Option (Grid 11) := box17503_5_gram995_run48Rows.map Grid.ofRows
private theorem box17503_5_gram995_run48_eq : (box17503_5_gram995_run40.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_5_gram995_run48 := by decide +kernel

private theorem box17503_5_gram995_run : box17503_5_gram994_left.bind (run row17503Orientation.signs 50 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a893a891a870a872969183a3819271a941) = box17503_5_gram995_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a893a891a870a872969183a3819271a941 box17503_5_gram995_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a8 box17503_5_gram995_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a87296 box17503_5_gram995_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296 box17503_5_gram995_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183 box17503_5_gram995_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x409880949062927140318490431090a8409891a4 box17503_5_gram995_run40_eq (box17503_5_gram995_run48_eq))))))

def box17503_5_gram995 : Tree 11 := .close 50 0x409880949062927140318490431090a8409891a4607290629271a941a98091a872969183607290629271a94197a893a891a87296918360729271a94197a893a891a872969271a94191a8729691839271a94197a893a891a870a872969183a3819271a941
private theorem box17503_5_gram995_checked : box17503_5_gram995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram994_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram995_run (by decide +kernel)

private def box17503_5_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram994_right.bind (run row17503Orientation.signs 8 0x4310409890766054607254a165717031403197a875a871a851a870a850a84398619487a184a1a081))).map Grid.toRows)
private def box17503_5_gram996_run0 : Option (Grid 11) := box17503_5_gram996_run0Rows.map Grid.ofRows
private theorem box17503_5_gram996_run0_eq : (box17503_5_gram994_right.bind (run row17503Orientation.signs 8 0x4310409890766054607254a165717031403197a875a871a851a870a850a84398619487a184a1a081)) = box17503_5_gram996_run0 := by decide +kernel

private def box17503_5_gram996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram996_run0.bind (run row17503Orientation.signs 8 0x4310409890766054607254a165717031403197a875a871a8))).map Grid.toRows)
private def box17503_5_gram996_run8 : Option (Grid 11) := box17503_5_gram996_run8Rows.map Grid.ofRows
private theorem box17503_5_gram996_run8_eq : (box17503_5_gram996_run0.bind (run row17503Orientation.signs 8 0x4310409890766054607254a165717031403197a875a871a8)) = box17503_5_gram996_run8 := by decide +kernel

private def box17503_5_gram996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram996_run8.bind (run row17503Orientation.signs 4 0x4310409890766054))).map Grid.toRows)
private def box17503_5_gram996_run16 : Option (Grid 11) := box17503_5_gram996_run16Rows.map Grid.ofRows
private theorem box17503_5_gram996_run16_eq : (box17503_5_gram996_run8.bind (run row17503Orientation.signs 4 0x4310409890766054)) = box17503_5_gram996_run16 := by decide +kernel

private theorem box17503_5_gram996_run : box17503_5_gram994_right.bind (run row17503Orientation.signs 20 0x4310409890766054607254a165717031403197a875a871a851a870a850a84398619487a184a1a081) = box17503_5_gram996_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4310409890766054607254a165717031403197a875a871a851a870a850a84398619487a184a1a081 box17503_5_gram996_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x4310409890766054607254a165717031403197a875a871a8 box17503_5_gram996_run8_eq (box17503_5_gram996_run16_eq))

def box17503_5_gram996 : Tree 11 := .close 20 0x4310409890766054607254a165717031403197a875a871a851a870a850a84398619487a184a1a081
private theorem box17503_5_gram996_checked : box17503_5_gram996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram994_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram996_run (by decide +kernel)

def box17503_5_gram994 : Tree 11 := .split 53 0x93a891a872969271a94172969183927193a891a8729692a1a94197a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a8918387a19381a371a251a941403151a8439887a571a4918475a184a174a1a081 8 10 (-5278362381398) box17503_5_gram995 box17503_5_gram996
private theorem box17503_5_gram994_checked : box17503_5_gram994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram993_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram994_run box17503_5_gram994_left_eq box17503_5_gram994_right_eq box17503_5_gram995_checked box17503_5_gram996_checked

private def box17503_5_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram993_right.bind (run row17503Orientation.signs 8 0x93a8a94187a5918375a151a4918484a19381a371))).map Grid.toRows)
private def box17503_5_gram997_run0 : Option (Grid 11) := box17503_5_gram997_run0Rows.map Grid.ofRows
private theorem box17503_5_gram997_run0_eq : (box17503_5_gram993_right.bind (run row17503Orientation.signs 8 0x93a8a94187a5918375a151a4918484a19381a371)) = box17503_5_gram997_run0 := by decide +kernel

private def box17503_5_gram997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram997_run0.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_5_gram997_run8 : Option (Grid 11) := box17503_5_gram997_run8Rows.map Grid.ofRows
private theorem box17503_5_gram997_run8_eq : (box17503_5_gram997_run0.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_5_gram997_run8 := by decide +kernel

private theorem box17503_5_gram997_run : box17503_5_gram993_right.bind (run row17503Orientation.signs 10 0x93a8a94187a5918375a151a4918484a19381a371) = box17503_5_gram997_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a94187a5918375a151a4918484a19381a371 box17503_5_gram997_run0_eq (box17503_5_gram997_run8_eq)

private def box17503_5_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram997_run8 0 0 8 10 (-5278362381398) false).map Grid.toRows)
private def box17503_5_gram997_left : Option (Grid 11) := box17503_5_gram997_leftRows.map Grid.ofRows
private theorem box17503_5_gram997_left_eq : splitChild? row17503Orientation.signs box17503_5_gram997_run8 0 0 8 10 (-5278362381398) false = box17503_5_gram997_left := by decide +kernel

private def box17503_5_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram997_run8 0 0 8 10 (-5278362381398) true).map Grid.toRows)
private def box17503_5_gram997_right : Option (Grid 11) := box17503_5_gram997_rightRows.map Grid.ofRows
private theorem box17503_5_gram997_right_eq : splitChild? row17503Orientation.signs box17503_5_gram997_run8 0 0 8 10 (-5278362381398) true = box17503_5_gram997_right := by decide +kernel

private def box17503_5_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram997_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891a8a941a2859183a381))).map Grid.toRows)
private def box17503_5_gram998_run0 : Option (Grid 11) := box17503_5_gram998_run0Rows.map Grid.ofRows
private theorem box17503_5_gram998_run0_eq : (box17503_5_gram997_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891a8a941a2859183a381)) = box17503_5_gram998_run0 := by decide +kernel

private def box17503_5_gram998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram998_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_5_gram998_run8 : Option (Grid 11) := box17503_5_gram998_run8Rows.map Grid.ofRows
private theorem box17503_5_gram998_run8_eq : (box17503_5_gram998_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_5_gram998_run8 := by decide +kernel

private def box17503_5_gram998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram998_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8))).map Grid.toRows)
private def box17503_5_gram998_run16 : Option (Grid 11) := box17503_5_gram998_run16Rows.map Grid.ofRows
private theorem box17503_5_gram998_run16_eq : (box17503_5_gram998_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8)) = box17503_5_gram998_run16 := by decide +kernel

private def box17503_5_gram998_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram998_run16.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8))).map Grid.toRows)
private def box17503_5_gram998_run24 : Option (Grid 11) := box17503_5_gram998_run24Rows.map Grid.ofRows
private theorem box17503_5_gram998_run24_eq : (box17503_5_gram998_run16.bind (run row17503Orientation.signs 5 0x93a891a89183a94193a8)) = box17503_5_gram998_run24 := by decide +kernel

private theorem box17503_5_gram998_run : box17503_5_gram997_left.bind (run row17503Orientation.signs 29 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891a8a941a2859183a381) = box17503_5_gram998_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891a8a941a2859183a381 box17503_5_gram998_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_5_gram998_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a89183a94193a891a89183a94193a891a89183a94193a8 box17503_5_gram998_run16_eq (box17503_5_gram998_run24_eq)))

private def box17503_5_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram998_run24 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram998_left : Option (Grid 11) := box17503_5_gram998_leftRows.map Grid.ofRows
private theorem box17503_5_gram998_left_eq : splitChild? row17503Orientation.signs box17503_5_gram998_run24 0 0 1 8 (184433201313025) false = box17503_5_gram998_left := by decide +kernel

private def box17503_5_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram998_run24 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram998_right : Option (Grid 11) := box17503_5_gram998_rightRows.map Grid.ofRows
private theorem box17503_5_gram998_right_eq : splitChild? row17503Orientation.signs box17503_5_gram998_run24 0 0 1 8 (184433201313025) true = box17503_5_gram998_right := by decide +kernel

private def box17503_5_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram998_left.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a84398918387a184a1a981a3814381a081a9418031))).map Grid.toRows)
private def box17503_5_gram999_run0 : Option (Grid 11) := box17503_5_gram999_run0Rows.map Grid.ofRows
private theorem box17503_5_gram999_run0_eq : (box17503_5_gram998_left.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a84398918387a184a1a981a3814381a081a9418031)) = box17503_5_gram999_run0 := by decide +kernel

private def box17503_5_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram999_run0.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a843989183))).map Grid.toRows)
private def box17503_5_gram999_run8 : Option (Grid 11) := box17503_5_gram999_run8Rows.map Grid.ofRows
private theorem box17503_5_gram999_run8_eq : (box17503_5_gram999_run0.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a843989183)) = box17503_5_gram999_run8 := by decide +kernel

private def box17503_5_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram999_run8.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941))).map Grid.toRows)
private def box17503_5_gram999_run16 : Option (Grid 11) := box17503_5_gram999_run16Rows.map Grid.ofRows
private theorem box17503_5_gram999_run16_eq : (box17503_5_gram999_run8.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941)) = box17503_5_gram999_run16 := by decide +kernel

private def box17503_5_gram999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram999_run16.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a8))).map Grid.toRows)
private def box17503_5_gram999_run24 : Option (Grid 11) := box17503_5_gram999_run24Rows.map Grid.ofRows
private theorem box17503_5_gram999_run24_eq : (box17503_5_gram999_run16.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a8)) = box17503_5_gram999_run24 := by decide +kernel

private def box17503_5_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram999_run24.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8))).map Grid.toRows)
private def box17503_5_gram999_run32 : Option (Grid 11) := box17503_5_gram999_run32Rows.map Grid.ofRows
private theorem box17503_5_gram999_run32_eq : (box17503_5_gram999_run24.bind (run row17503Orientation.signs 8 0x952192a021a0a29095809180a250a940954091a890a850a8)) = box17503_5_gram999_run32 := by decide +kernel

private def box17503_5_gram999_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram999_run32.bind (run row17503Orientation.signs 4 0x952192a021a0a290))).map Grid.toRows)
private def box17503_5_gram999_run40 : Option (Grid 11) := box17503_5_gram999_run40Rows.map Grid.ofRows
private theorem box17503_5_gram999_run40_eq : (box17503_5_gram999_run32.bind (run row17503Orientation.signs 4 0x952192a021a0a290)) = box17503_5_gram999_run40 := by decide +kernel

private theorem box17503_5_gram999_run : box17503_5_gram998_left.bind (run row17503Orientation.signs 44 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a84398918387a184a1a981a3814381a081a9418031) = box17503_5_gram999_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a84398918387a184a1a981a3814381a081a9418031 box17503_5_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a843989183 box17503_5_gram999_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941 box17503_5_gram999_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a8 box17503_5_gram999_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x952192a021a0a29095809180a250a940954091a890a850a8 box17503_5_gram999_run32_eq (box17503_5_gram999_run40_eq)))))

def box17503_5_gram999 : Tree 11 := .close 44 0x952192a021a0a29095809180a250a940954091a890a850a8a098509840989076607295a1a94197a891a87296918354a192a1a981a251a941403197a893a891a851a870a84398918387a184a1a981a3814381a081a9418031
private theorem box17503_5_gram999_checked : box17503_5_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram998_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram999_run (by decide +kernel)

private def box17503_5_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram998_right.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a851a850a89183a381a0815081a9418031))).map Grid.toRows)
private def box17503_5_gram1000_run0 : Option (Grid 11) := box17503_5_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1000_run0_eq : (box17503_5_gram998_right.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a851a850a89183a381a0815081a9418031)) = box17503_5_gram1000_run0 := by decide +kernel

private def box17503_5_gram1000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1000_run0.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a8))).map Grid.toRows)
private def box17503_5_gram1000_run8 : Option (Grid 11) := box17503_5_gram1000_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1000_run8_eq : (box17503_5_gram1000_run0.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a8)) = box17503_5_gram1000_run8 := by decide +kernel

private def box17503_5_gram1000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1000_run8.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a0))).map Grid.toRows)
private def box17503_5_gram1000_run16 : Option (Grid 11) := box17503_5_gram1000_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1000_run16_eq : (box17503_5_gram1000_run8.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a0)) = box17503_5_gram1000_run16 := by decide +kernel

private def box17503_5_gram1000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1000_run16.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a8))).map Grid.toRows)
private def box17503_5_gram1000_run24 : Option (Grid 11) := box17503_5_gram1000_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1000_run24_eq : (box17503_5_gram1000_run16.bind (run row17503Orientation.signs 8 0xa9323291a2519251a9413290a38091802150952093a891a8)) = box17503_5_gram1000_run24 := by decide +kernel

private def box17503_5_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1000_run24.bind (run row17503Orientation.signs 4 0xa9323291a2519251))).map Grid.toRows)
private def box17503_5_gram1000_run32 : Option (Grid 11) := box17503_5_gram1000_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1000_run32_eq : (box17503_5_gram1000_run24.bind (run row17503Orientation.signs 4 0xa9323291a2519251)) = box17503_5_gram1000_run32 := by decide +kernel

private theorem box17503_5_gram1000_run : box17503_5_gram998_right.bind (run row17503Orientation.signs 36 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a851a850a89183a381a0815081a9418031) = box17503_5_gram1000_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a851a850a89183a381a0815081a9418031 box17503_5_gram1000_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a8 box17503_5_gram1000_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a0 box17503_5_gram1000_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa9323291a2519251a9413290a38091802150952093a891a8 box17503_5_gram1000_run24_eq (box17503_5_gram1000_run32_eq))))

def box17503_5_gram1000 : Tree 11 := .close 36 0xa9323291a2519251a9413290a38091802150952093a891a890a850a8a09892859052a941954182a091a8918354a192a1a251a94193a891a851a850a89183a381a0815081a9418031
private theorem box17503_5_gram1000_checked : box17503_5_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram998_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1000_run (by decide +kernel)

def box17503_5_gram998 : Tree 11 := .split 29 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a89183a94193a891a8a941a2859183a381 1 8 (184433201313025) box17503_5_gram999 box17503_5_gram1000
private theorem box17503_5_gram998_checked : box17503_5_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram997_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram998_run box17503_5_gram998_left_eq box17503_5_gram998_right_eq box17503_5_gram999_checked box17503_5_gram1000_checked

private def box17503_5_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram997_right.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a94193a851a887a59184918384a1a381a081))).map Grid.toRows)
private def box17503_5_gram1001_run0 : Option (Grid 11) := box17503_5_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_5_gram1001_run0_eq : (box17503_5_gram997_right.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a94193a851a887a59184918384a1a381a081)) = box17503_5_gram1001_run0 := by decide +kernel

private def box17503_5_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1001_run0.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a941))).map Grid.toRows)
private def box17503_5_gram1001_run8 : Option (Grid 11) := box17503_5_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_5_gram1001_run8_eq : (box17503_5_gram1001_run0.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a941)) = box17503_5_gram1001_run8 := by decide +kernel

private def box17503_5_gram1001_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1001_run8.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a8))).map Grid.toRows)
private def box17503_5_gram1001_run16 : Option (Grid 11) := box17503_5_gram1001_run16Rows.map Grid.ofRows
private theorem box17503_5_gram1001_run16_eq : (box17503_5_gram1001_run8.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a8)) = box17503_5_gram1001_run16 := by decide +kernel

private def box17503_5_gram1001_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1001_run16.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a8))).map Grid.toRows)
private def box17503_5_gram1001_run24 : Option (Grid 11) := box17503_5_gram1001_run24Rows.map Grid.ofRows
private theorem box17503_5_gram1001_run24_eq : (box17503_5_gram1001_run16.bind (run row17503Orientation.signs 8 0x906292519541213095a891a890a8325491836072a94193a853a891a8)) = box17503_5_gram1001_run24 := by decide +kernel

private def box17503_5_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram1001_run24.bind (run row17503Orientation.signs 6 0x906292519541213095a891a8))).map Grid.toRows)
private def box17503_5_gram1001_run32 : Option (Grid 11) := box17503_5_gram1001_run32Rows.map Grid.ofRows
private theorem box17503_5_gram1001_run32_eq : (box17503_5_gram1001_run24.bind (run row17503Orientation.signs 6 0x906292519541213095a891a8)) = box17503_5_gram1001_run32 := by decide +kernel

private theorem box17503_5_gram1001_run : box17503_5_gram997_right.bind (run row17503Orientation.signs 38 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a94193a851a887a59184918384a1a381a081) = box17503_5_gram1001_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a94193a851a887a59184918384a1a381a081 box17503_5_gram1001_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a941 box17503_5_gram1001_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a8 box17503_5_gram1001_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x906292519541213095a891a890a8325491836072a94193a853a891a8 box17503_5_gram1001_run24_eq (box17503_5_gram1001_run32_eq))))

def box17503_5_gram1001 : Tree 11 := .close 38 0x906292519541213095a891a890a8325491836072a94193a853a891a87296928591834251a941954197a893a891a882a59183708387a154a1a251a94193a851a887a59184918384a1a381a081
private theorem box17503_5_gram1001_checked : box17503_5_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram997_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram1001_run (by decide +kernel)

def box17503_5_gram997 : Tree 11 := .split 10 0x93a8a94187a5918375a151a4918484a19381a371 8 10 (-5278362381398) box17503_5_gram998 box17503_5_gram1001
private theorem box17503_5_gram997_checked : box17503_5_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram993_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram997_run box17503_5_gram997_left_eq box17503_5_gram997_right_eq box17503_5_gram998_checked box17503_5_gram1001_checked

def box17503_5_gram993 : Tree 11 := .split 12 0x74519031918354a19381438151a89183a083a38184318031 1 10 (132957403678015) box17503_5_gram994 box17503_5_gram997
private theorem box17503_5_gram993_checked : box17503_5_gram993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram983_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram993_run box17503_5_gram993_left_eq box17503_5_gram993_right_eq box17503_5_gram994_checked box17503_5_gram997_checked

def box17503_5_gram983 : Tree 11 := .split 2 0xa285a083 1 8 (172069478299726) box17503_5_gram984 box17503_5_gram993
theorem box17503_5_gram983_checked : box17503_5_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram955_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram983_run box17503_5_gram983_left_eq box17503_5_gram983_right_eq box17503_5_gram984_checked box17503_5_gram993_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
