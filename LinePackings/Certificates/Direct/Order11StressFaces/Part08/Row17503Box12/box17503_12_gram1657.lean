module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1645_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram1657_run0 : Option (Grid 11) := box17503_12_gram1657_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1657_run0_eq : (box17503_12_gram1645_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram1657_run0 := by decide +kernel

private theorem box17503_12_gram1657_run : box17503_12_gram1645_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram1657_run0 :=
  box17503_12_gram1657_run0_eq

private def box17503_12_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1657_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1657_left : Option (Grid 11) := box17503_12_gram1657_leftRows.map Grid.ofRows
private theorem box17503_12_gram1657_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1657_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1657_left := by decide +kernel

private def box17503_12_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1657_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1657_right : Option (Grid 11) := box17503_12_gram1657_rightRows.map Grid.ofRows
private theorem box17503_12_gram1657_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1657_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1657_right := by decide +kernel

private theorem box17503_12_gram1658_run : box17503_12_gram1657_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1657_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1657_left

private def box17503_12_gram1658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1657_left 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1658_left : Option (Grid 11) := box17503_12_gram1658_leftRows.map Grid.ofRows
private theorem box17503_12_gram1658_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1657_left 0 0 1 8 (187740317091245) false = box17503_12_gram1658_left := by decide +kernel

private def box17503_12_gram1658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1657_left 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1658_right : Option (Grid 11) := box17503_12_gram1658_rightRows.map Grid.ofRows
private theorem box17503_12_gram1658_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1657_left 0 0 1 8 (187740317091245) true = box17503_12_gram1658_right := by decide +kernel

private def box17503_12_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1658_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1659_run0 : Option (Grid 11) := box17503_12_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1659_run0_eq : (box17503_12_gram1658_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a851a89184918384a1a3819381a0818031)) = box17503_12_gram1659_run0 := by decide +kernel

private def box17503_12_gram1659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1659_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a8))).map Grid.toRows)
private def box17503_12_gram1659_run8 : Option (Grid 11) := box17503_12_gram1659_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1659_run8_eq : (box17503_12_gram1659_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a8)) = box17503_12_gram1659_run8 := by decide +kernel

private def box17503_12_gram1659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1659_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0))).map Grid.toRows)
private def box17503_12_gram1659_run16 : Option (Grid 11) := box17503_12_gram1659_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1659_run16_eq : (box17503_12_gram1659_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0)) = box17503_12_gram1659_run16 := by decide +kernel

private def box17503_12_gram1659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1659_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_12_gram1659_run24 : Option (Grid 11) := box17503_12_gram1659_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1659_run24_eq : (box17503_12_gram1659_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a285918382a093a8)) = box17503_12_gram1659_run24 := by decide +kernel

private def box17503_12_gram1659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1659_run24.bind (run row17503Orientation.signs 3 0xa285918382a0))).map Grid.toRows)
private def box17503_12_gram1659_run32 : Option (Grid 11) := box17503_12_gram1659_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1659_run32_eq : (box17503_12_gram1659_run24.bind (run row17503Orientation.signs 3 0xa285918382a0)) = box17503_12_gram1659_run32 := by decide +kernel

private theorem box17503_12_gram1659_run : box17503_12_gram1658_left.bind (run row17503Orientation.signs 35 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a851a89184918384a1a3819381a0818031) = box17503_12_gram1659_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a851a89184918384a1a3819381a0818031 box17503_12_gram1659_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a8 box17503_12_gram1659_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0 box17503_12_gram1659_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa285918382a093a8a285a94182a0a285918382a093a8 box17503_12_gram1659_run24_eq (box17503_12_gram1659_run32_eq))))

private def box17503_12_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1659_run32 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1659_left : Option (Grid 11) := box17503_12_gram1659_leftRows.map Grid.ofRows
private theorem box17503_12_gram1659_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1659_run32 0 0 1 10 (119029551451253) false = box17503_12_gram1659_left := by decide +kernel

private def box17503_12_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1659_run32 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1659_right : Option (Grid 11) := box17503_12_gram1659_rightRows.map Grid.ofRows
private theorem box17503_12_gram1659_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1659_run32 0 0 1 10 (119029551451253) true = box17503_12_gram1659_right := by decide +kernel

private def box17503_12_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1659_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184954397a175a184a154a1a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1660_run0 : Option (Grid 11) := box17503_12_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1660_run0_eq : (box17503_12_gram1659_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184954397a175a184a154a1a081a94182a0)) = box17503_12_gram1660_run0 := by decide +kernel

private def box17503_12_gram1660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1660_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184))).map Grid.toRows)
private def box17503_12_gram1660_run8 : Option (Grid 11) := box17503_12_gram1660_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1660_run8_eq : (box17503_12_gram1660_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184)) = box17503_12_gram1660_run8 := by decide +kernel

private def box17503_12_gram1660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1660_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a143817251))).map Grid.toRows)
private def box17503_12_gram1660_run16 : Option (Grid 11) := box17503_12_gram1660_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1660_run16_eq : (box17503_12_gram1660_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a143817251)) = box17503_12_gram1660_run16 := by decide +kernel

private def box17503_12_gram1660_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1660_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_12_gram1660_run24 : Option (Grid 11) := box17503_12_gram1660_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1660_run24_eq : (box17503_12_gram1660_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_12_gram1660_run24 := by decide +kernel

private theorem box17503_12_gram1660_run : box17503_12_gram1659_left.bind (run row17503Orientation.signs 29 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184954397a175a184a154a1a081a94182a0) = box17503_12_gram1660_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184954397a175a184a154a1a081a94182a0 box17503_12_gram1660_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184 box17503_12_gram1660_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28592859543976297a154a192a143817251 box17503_12_gram1660_run16_eq (box17503_12_gram1660_run24_eq)))

def box17503_12_gram1660 : Tree 11 := .close 29 0x21a7219772969276a28592859543976297a154a192a143817251a94182a021a051a87296a28592859184954397a175a184a154a1a081a94182a0
private theorem box17503_12_gram1660_checked : box17503_12_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1659_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1660_run (by decide +kernel)

private def box17503_12_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1659_right.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a093a853a851a850a8a285918484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram1661_run0 : Option (Grid 11) := box17503_12_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1661_run0_eq : (box17503_12_gram1659_right.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a093a853a851a850a8a285918484a140a1a381a08182a0)) = box17503_12_gram1661_run0 := by decide +kernel

private def box17503_12_gram1661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1661_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1661_run8 : Option (Grid 11) := box17503_12_gram1661_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1661_run8_eq : (box17503_12_gram1661_run0.bind (run row17503Orientation.signs 8 0x8094905292769285954397a154a143817251a94182a021a093a853a851a8)) = box17503_12_gram1661_run8 := by decide +kernel

private def box17503_12_gram1661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1661_run8.bind (run row17503Orientation.signs 7 0x8094905292769285954397a154a1))).map Grid.toRows)
private def box17503_12_gram1661_run16 : Option (Grid 11) := box17503_12_gram1661_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1661_run16_eq : (box17503_12_gram1661_run8.bind (run row17503Orientation.signs 7 0x8094905292769285954397a154a1)) = box17503_12_gram1661_run16 := by decide +kernel

private theorem box17503_12_gram1661_run : box17503_12_gram1659_right.bind (run row17503Orientation.signs 23 0x8094905292769285954397a154a143817251a94182a021a093a853a851a850a8a285918484a140a1a381a08182a0) = box17503_12_gram1661_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292769285954397a154a143817251a94182a021a093a853a851a850a8a285918484a140a1a381a08182a0 box17503_12_gram1661_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292769285954397a154a143817251a94182a021a093a853a851a8 box17503_12_gram1661_run8_eq (box17503_12_gram1661_run16_eq))

def box17503_12_gram1661 : Tree 11 := .close 23 0x8094905292769285954397a154a143817251a94182a021a093a853a851a850a8a285918484a140a1a381a08182a0
private theorem box17503_12_gram1661_checked : box17503_12_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1659_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1661_run (by decide +kernel)

def box17503_12_gram1659 : Tree 11 := .split 35 0xa285918382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a0a28582a0a28582a075a193814381a251903153a851a89184918384a1a3819381a0818031 1 10 (119029551451253) box17503_12_gram1660 box17503_12_gram1661
private theorem box17503_12_gram1659_checked : box17503_12_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1658_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1659_run box17503_12_gram1659_left_eq box17503_12_gram1659_right_eq box17503_12_gram1660_checked box17503_12_gram1661_checked

private def box17503_12_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1658_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a94187a575a1938191a851a890a4918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1662_run0 : Option (Grid 11) := box17503_12_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1662_run0_eq : (box17503_12_gram1658_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a94187a575a1938191a851a890a4918484a140a1a381a0818031)) = box17503_12_gram1662_run0 := by decide +kernel

private def box17503_12_gram1662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1662_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a94187a575a1938191a8))).map Grid.toRows)
private def box17503_12_gram1662_run8 : Option (Grid 11) := box17503_12_gram1662_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1662_run8_eq : (box17503_12_gram1662_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a8a94187a575a1938191a8)) = box17503_12_gram1662_run8 := by decide +kernel

private def box17503_12_gram1662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1662_run8.bind (run row17503Orientation.signs 5 0x918393a8a941918393a8))).map Grid.toRows)
private def box17503_12_gram1662_run16 : Option (Grid 11) := box17503_12_gram1662_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1662_run16_eq : (box17503_12_gram1662_run8.bind (run row17503Orientation.signs 5 0x918393a8a941918393a8)) = box17503_12_gram1662_run16 := by decide +kernel

private theorem box17503_12_gram1662_run : box17503_12_gram1658_right.bind (run row17503Orientation.signs 21 0x918393a8a941918393a8a941918393a8a94187a575a1938191a851a890a4918484a140a1a381a0818031) = box17503_12_gram1662_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x918393a8a941918393a8a941918393a8a94187a575a1938191a851a890a4918484a140a1a381a0818031 box17503_12_gram1662_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x918393a8a941918393a8a941918393a8a94187a575a1938191a8 box17503_12_gram1662_run8_eq (box17503_12_gram1662_run16_eq))

private def box17503_12_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1662_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1662_left : Option (Grid 11) := box17503_12_gram1662_leftRows.map Grid.ofRows
private theorem box17503_12_gram1662_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1662_run16 0 0 1 10 (119029551451253) false = box17503_12_gram1662_left := by decide +kernel

private def box17503_12_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1662_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1662_right : Option (Grid 11) := box17503_12_gram1662_rightRows.map Grid.ofRows
private theorem box17503_12_gram1662_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1662_run16 0 0 1 10 (119029551451253) true = box17503_12_gram1662_right := by decide +kernel

private def box17503_12_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1662_left.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8918487a184a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1663_run0 : Option (Grid 11) := box17503_12_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run0_eq : (box17503_12_gram1662_left.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8918487a184a154a140a1a381a081a941)) = box17503_12_gram1663_run0 := by decide +kernel

private def box17503_12_gram1663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run0.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8))).map Grid.toRows)
private def box17503_12_gram1663_run8 : Option (Grid 11) := box17503_12_gram1663_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run8_eq : (box17503_12_gram1663_run0.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8)) = box17503_12_gram1663_run8 := by decide +kernel

private def box17503_12_gram1663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run8.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a891839543))).map Grid.toRows)
private def box17503_12_gram1663_run16 : Option (Grid 11) := box17503_12_gram1663_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run16_eq : (box17503_12_gram1663_run8.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a891839543)) = box17503_12_gram1663_run16 := by decide +kernel

private def box17503_12_gram1663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run16.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a285))).map Grid.toRows)
private def box17503_12_gram1663_run24 : Option (Grid 11) := box17503_12_gram1663_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run24_eq : (box17503_12_gram1663_run16.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a285)) = box17503_12_gram1663_run24 := by decide +kernel

private def box17503_12_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run24.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a8))).map Grid.toRows)
private def box17503_12_gram1663_run32 : Option (Grid 11) := box17503_12_gram1663_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run32_eq : (box17503_12_gram1663_run24.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a8)) = box17503_12_gram1663_run32 := by decide +kernel

private def box17503_12_gram1663_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run32.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183))).map Grid.toRows)
private def box17503_12_gram1663_run40 : Option (Grid 11) := box17503_12_gram1663_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run40_eq : (box17503_12_gram1663_run32.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183)) = box17503_12_gram1663_run40 := by decide +kernel

private def box17503_12_gram1663_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run40.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a940))).map Grid.toRows)
private def box17503_12_gram1663_run48 : Option (Grid 11) := box17503_12_gram1663_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run48_eq : (box17503_12_gram1663_run40.bind (run row17503Orientation.signs 8 0x40988094905292a140a1a271a251a04121a08490a940)) = box17503_12_gram1663_run48 := by decide +kernel

private def box17503_12_gram1663_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1663_run48.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_12_gram1663_run56 : Option (Grid 11) := box17503_12_gram1663_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1663_run56_eq : (box17503_12_gram1663_run48.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_12_gram1663_run56 := by decide +kernel

private theorem box17503_12_gram1663_run : box17503_12_gram1662_left.bind (run row17503Orientation.signs 59 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8918487a184a154a140a1a381a081a941) = box17503_12_gram1663_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8918487a184a154a140a1a381a081a941 box17503_12_gram1663_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8 box17503_12_gram1663_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a891839543 box17503_12_gram1663_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a285 box17503_12_gram1663_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a8 box17503_12_gram1663_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183 box17503_12_gram1663_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094905292a140a1a271a251a04121a08490a940 box17503_12_gram1663_run48_eq (box17503_12_gram1663_run56_eq)))))))

def box17503_12_gram1663 : Tree 11 := .close 59 0x40988094905292a140a1a271a251a04121a08490a94050a840987296a2859285918490849183905240a1a04182a0849097a895a893a890a84098a2859052a94182a095a8a28592859183a94182a095a893a8918395434381a251a941215093a853a851a850a8918487a184a154a140a1a381a081a941
private theorem box17503_12_gram1663_checked : box17503_12_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1662_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1663_run (by decide +kernel)

private def box17503_12_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1662_right.bind (run row17503Orientation.signs 8 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a890a850a8918484a154a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1664_run0 : Option (Grid 11) := box17503_12_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1664_run0_eq : (box17503_12_gram1662_right.bind (run row17503Orientation.signs 8 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a890a850a8918484a154a1a381a081a941)) = box17503_12_gram1664_run0 := by decide +kernel

private def box17503_12_gram1664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1664_run0.bind (run row17503Orientation.signs 8 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a8))).map Grid.toRows)
private def box17503_12_gram1664_run8 : Option (Grid 11) := box17503_12_gram1664_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1664_run8_eq : (box17503_12_gram1664_run0.bind (run row17503Orientation.signs 8 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a8)) = box17503_12_gram1664_run8 := by decide +kernel

private def box17503_12_gram1664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1664_run8.bind (run row17503Orientation.signs 8 0x918395a893a8a9419285918395a893a8a94182a0))).map Grid.toRows)
private def box17503_12_gram1664_run16 : Option (Grid 11) := box17503_12_gram1664_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1664_run16_eq : (box17503_12_gram1664_run8.bind (run row17503Orientation.signs 8 0x918395a893a8a9419285918395a893a8a94182a0)) = box17503_12_gram1664_run16 := by decide +kernel

private def box17503_12_gram1664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1664_run16.bind (run row17503Orientation.signs 2 0x918395a8))).map Grid.toRows)
private def box17503_12_gram1664_run24 : Option (Grid 11) := box17503_12_gram1664_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1664_run24_eq : (box17503_12_gram1664_run16.bind (run row17503Orientation.signs 2 0x918395a8)) = box17503_12_gram1664_run24 := by decide +kernel

private theorem box17503_12_gram1664_run : box17503_12_gram1662_right.bind (run row17503Orientation.signs 26 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a890a850a8918484a154a1a381a081a941) = box17503_12_gram1664_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a890a850a8918484a154a1a381a081a941 box17503_12_gram1664_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a8 box17503_12_gram1664_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x918395a893a8a9419285918395a893a8a94182a0 box17503_12_gram1664_run16_eq (box17503_12_gram1664_run24_eq)))

private def box17503_12_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1664_run24 0 0 8 10 (-44466694524760) false).map Grid.toRows)
private def box17503_12_gram1664_left : Option (Grid 11) := box17503_12_gram1664_leftRows.map Grid.ofRows
private theorem box17503_12_gram1664_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1664_run24 0 0 8 10 (-44466694524760) false = box17503_12_gram1664_left := by decide +kernel

private def box17503_12_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1664_run24 0 0 8 10 (-44466694524760) true).map Grid.toRows)
private def box17503_12_gram1664_right : Option (Grid 11) := box17503_12_gram1664_rightRows.map Grid.ofRows
private theorem box17503_12_gram1664_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1664_run24 0 0 8 10 (-44466694524760) true = box17503_12_gram1664_right := by decide +kernel

private def box17503_12_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1664_left.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a851a850a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1665_run0 : Option (Grid 11) := box17503_12_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1665_run0_eq : (box17503_12_gram1664_left.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a851a850a8918484a140a1a381a081a941)) = box17503_12_gram1665_run0 := by decide +kernel

private def box17503_12_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1665_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a8))).map Grid.toRows)
private def box17503_12_gram1665_run8 : Option (Grid 11) := box17503_12_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1665_run8_eq : (box17503_12_gram1665_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a8)) = box17503_12_gram1665_run8 := by decide +kernel

private def box17503_12_gram1665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1665_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a943))).map Grid.toRows)
private def box17503_12_gram1665_run16 : Option (Grid 11) := box17503_12_gram1665_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1665_run16_eq : (box17503_12_gram1665_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a943)) = box17503_12_gram1665_run16 := by decide +kernel

private def box17503_12_gram1665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1665_run16.bind (run row17503Orientation.signs 7 0x1053509292a190a150a1a251a941))).map Grid.toRows)
private def box17503_12_gram1665_run24 : Option (Grid 11) := box17503_12_gram1665_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1665_run24_eq : (box17503_12_gram1665_run16.bind (run row17503Orientation.signs 7 0x1053509292a190a150a1a251a941)) = box17503_12_gram1665_run24 := by decide +kernel

private theorem box17503_12_gram1665_run : box17503_12_gram1664_left.bind (run row17503Orientation.signs 31 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a851a850a8918484a140a1a381a081a941) = box17503_12_gram1665_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a851a850a8918484a140a1a381a081a941 box17503_12_gram1665_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a8 box17503_12_gram1665_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a943 box17503_12_gram1665_run16_eq (box17503_12_gram1665_run24_eq)))

def box17503_12_gram1665 : Tree 11 := .close 31 0x1053509292a190a150a1a251a941a04121a0a9809140913093a84098a9439043905292a14381a251215095a893a851a850a8918484a140a1a381a081a941
private theorem box17503_12_gram1665_checked : box17503_12_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1664_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1665_run (by decide +kernel)

private def box17503_12_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1664_right.bind (run row17503Orientation.signs 8 0x4098905240a1a041849095a850a840989285905284a140a1a081a94182a0))).map Grid.toRows)
private def box17503_12_gram1666_run0 : Option (Grid 11) := box17503_12_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1666_run0_eq : (box17503_12_gram1664_right.bind (run row17503Orientation.signs 8 0x4098905240a1a041849095a850a840989285905284a140a1a081a94182a0)) = box17503_12_gram1666_run0 := by decide +kernel

private def box17503_12_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1666_run0.bind (run row17503Orientation.signs 7 0x4098905240a1a041849095a850a8))).map Grid.toRows)
private def box17503_12_gram1666_run8 : Option (Grid 11) := box17503_12_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1666_run8_eq : (box17503_12_gram1666_run0.bind (run row17503Orientation.signs 7 0x4098905240a1a041849095a850a8)) = box17503_12_gram1666_run8 := by decide +kernel

private theorem box17503_12_gram1666_run : box17503_12_gram1664_right.bind (run row17503Orientation.signs 15 0x4098905240a1a041849095a850a840989285905284a140a1a081a94182a0) = box17503_12_gram1666_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x4098905240a1a041849095a850a840989285905284a140a1a081a94182a0 box17503_12_gram1666_run0_eq (box17503_12_gram1666_run8_eq)

def box17503_12_gram1666 : Tree 11 := .close 15 0x4098905240a1a041849095a850a840989285905284a140a1a081a94182a0
private theorem box17503_12_gram1666_checked : box17503_12_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1664_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1666_run (by decide +kernel)

def box17503_12_gram1664 : Tree 11 := .split 26 0x918395a893a8a9419285918395a893a8a94182a0918395434381a251215093a853a851a890a850a8918484a154a1a381a081a941 8 10 (-44466694524760) box17503_12_gram1665 box17503_12_gram1666
private theorem box17503_12_gram1664_checked : box17503_12_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1662_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1664_run box17503_12_gram1664_left_eq box17503_12_gram1664_right_eq box17503_12_gram1665_checked box17503_12_gram1666_checked

def box17503_12_gram1662 : Tree 11 := .split 21 0x918393a8a941918393a8a941918393a8a94187a575a1938191a851a890a4918484a140a1a381a0818031 1 10 (119029551451253) box17503_12_gram1663 box17503_12_gram1664
private theorem box17503_12_gram1662_checked : box17503_12_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1658_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1662_run box17503_12_gram1662_left_eq box17503_12_gram1662_right_eq box17503_12_gram1663_checked box17503_12_gram1664_checked

def box17503_12_gram1658 : Tree 11 := .split 0 0x0 1 8 (187740317091245) box17503_12_gram1659 box17503_12_gram1662
private theorem box17503_12_gram1658_checked : box17503_12_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1657_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1658_run box17503_12_gram1658_left_eq box17503_12_gram1658_right_eq box17503_12_gram1659_checked box17503_12_gram1662_checked

private def box17503_12_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1657_right.bind (run row17503Orientation.signs 7 0x87a1745187a575a154a195a851a8))).map Grid.toRows)
private def box17503_12_gram1667_run0 : Option (Grid 11) := box17503_12_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1667_run0_eq : (box17503_12_gram1657_right.bind (run row17503Orientation.signs 7 0x87a1745187a575a154a195a851a8)) = box17503_12_gram1667_run0 := by decide +kernel

private theorem box17503_12_gram1667_run : box17503_12_gram1657_right.bind (run row17503Orientation.signs 7 0x87a1745187a575a154a195a851a8) = box17503_12_gram1667_run0 :=
  box17503_12_gram1667_run0_eq

private def box17503_12_gram1667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1667_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1667_left : Option (Grid 11) := box17503_12_gram1667_leftRows.map Grid.ofRows
private theorem box17503_12_gram1667_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1667_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1667_left := by decide +kernel

private def box17503_12_gram1667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1667_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1667_right : Option (Grid 11) := box17503_12_gram1667_rightRows.map Grid.ofRows
private theorem box17503_12_gram1667_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1667_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1667_right := by decide +kernel

private def box17503_12_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1667_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183938151a89184918387a184a1a3818031))).map Grid.toRows)
private def box17503_12_gram1668_run0 : Option (Grid 11) := box17503_12_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1668_run0_eq : (box17503_12_gram1667_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183938151a89184918387a184a1a3818031)) = box17503_12_gram1668_run0 := by decide +kernel

private def box17503_12_gram1668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1668_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183))).map Grid.toRows)
private def box17503_12_gram1668_run8 : Option (Grid 11) := box17503_12_gram1668_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1668_run8_eq : (box17503_12_gram1668_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a9419183)) = box17503_12_gram1668_run8 := by decide +kernel

private def box17503_12_gram1668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1668_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_12_gram1668_run16 : Option (Grid 11) := box17503_12_gram1668_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1668_run16_eq : (box17503_12_gram1668_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_12_gram1668_run16 := by decide +kernel

private theorem box17503_12_gram1668_run : box17503_12_gram1667_left.bind (run row17503Orientation.signs 17 0x93a8a941918393a8a941918393a8a9419183938151a89184918387a184a1a3818031) = box17503_12_gram1668_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a941918393a8a941918393a8a9419183938151a89184918387a184a1a3818031 box17503_12_gram1668_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a941918393a8a941918393a8a9419183 box17503_12_gram1668_run8_eq (box17503_12_gram1668_run16_eq))

private def box17503_12_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1668_run16 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1668_left : Option (Grid 11) := box17503_12_gram1668_leftRows.map Grid.ofRows
private theorem box17503_12_gram1668_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1668_run16 0 0 1 10 (119029551451253) false = box17503_12_gram1668_left := by decide +kernel

private def box17503_12_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1668_run16 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1668_right : Option (Grid 11) := box17503_12_gram1668_rightRows.map Grid.ofRows
private theorem box17503_12_gram1668_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1668_run16 0 0 1 10 (119029551451253) true = box17503_12_gram1668_right := by decide +kernel

private def box17503_12_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1668_left.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a843989184918387a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1669_run0 : Option (Grid 11) := box17503_12_gram1669_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run0_eq : (box17503_12_gram1668_left.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a843989184918387a184a154a1a381a081a941)) = box17503_12_gram1669_run0 := by decide +kernel

private def box17503_12_gram1669_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run0.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a84398))).map Grid.toRows)
private def box17503_12_gram1669_run8 : Option (Grid 11) := box17503_12_gram1669_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run8_eq : (box17503_12_gram1669_run0.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a84398)) = box17503_12_gram1669_run8 := by decide +kernel

private def box17503_12_gram1669_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run8.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a251))).map Grid.toRows)
private def box17503_12_gram1669_run16 : Option (Grid 11) := box17503_12_gram1669_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run16_eq : (box17503_12_gram1669_run8.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a251)) = box17503_12_gram1669_run16 := by decide +kernel

private def box17503_12_gram1669_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run16.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8))).map Grid.toRows)
private def box17503_12_gram1669_run24 : Option (Grid 11) := box17503_12_gram1669_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run24_eq : (box17503_12_gram1669_run16.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8)) = box17503_12_gram1669_run24 := by decide +kernel

private def box17503_12_gram1669_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run24.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a17251))).map Grid.toRows)
private def box17503_12_gram1669_run32 : Option (Grid 11) := box17503_12_gram1669_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run32_eq : (box17503_12_gram1669_run24.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a17251)) = box17503_12_gram1669_run32 := by decide +kernel

private def box17503_12_gram1669_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run32.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a8))).map Grid.toRows)
private def box17503_12_gram1669_run40 : Option (Grid 11) := box17503_12_gram1669_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run40_eq : (box17503_12_gram1669_run32.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a8)) = box17503_12_gram1669_run40 := by decide +kernel

private def box17503_12_gram1669_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run40.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052))).map Grid.toRows)
private def box17503_12_gram1669_run48 : Option (Grid 11) := box17503_12_gram1669_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run48_eq : (box17503_12_gram1669_run40.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052)) = box17503_12_gram1669_run48 := by decide +kernel

private def box17503_12_gram1669_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run48.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a0))).map Grid.toRows)
private def box17503_12_gram1669_run56 : Option (Grid 11) := box17503_12_gram1669_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run56_eq : (box17503_12_gram1669_run48.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a0)) = box17503_12_gram1669_run56 := by decide +kernel

private def box17503_12_gram1669_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run56.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a4))).map Grid.toRows)
private def box17503_12_gram1669_run64 : Option (Grid 11) := box17503_12_gram1669_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run64_eq : (box17503_12_gram1669_run56.bind (run row17503Orientation.signs 8 0x421021a9a2984098927682a5a285928597a4)) = box17503_12_gram1669_run64 := by decide +kernel

private def box17503_12_gram1669_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1669_run64.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_12_gram1669_run72 : Option (Grid 11) := box17503_12_gram1669_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1669_run72_eq : (box17503_12_gram1669_run64.bind (run row17503Orientation.signs 1 0x4210)) = box17503_12_gram1669_run72 := by decide +kernel

private theorem box17503_12_gram1669_run : box17503_12_gram1668_left.bind (run row17503Orientation.signs 73 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a843989184918387a184a154a1a381a081a941) = box17503_12_gram1669_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a843989184918387a184a154a1a381a081a941 box17503_12_gram1669_run0_eq (run_from_eq row17503Orientation.signs 8 57 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a84398 box17503_12_gram1669_run8_eq (run_from_eq row17503Orientation.signs 8 49 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a251 box17503_12_gram1669_run16_eq (run_from_eq row17503Orientation.signs 8 41 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8 box17503_12_gram1669_run24_eq (run_from_eq row17503Orientation.signs 8 33 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a17251 box17503_12_gram1669_run32_eq (run_from_eq row17503Orientation.signs 8 25 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a8 box17503_12_gram1669_run40_eq (run_from_eq row17503Orientation.signs 8 17 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052 box17503_12_gram1669_run48_eq (run_from_eq row17503Orientation.signs 8 9 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a0 box17503_12_gram1669_run56_eq (run_from_eq row17503Orientation.signs 8 1 0x421021a9a2984098927682a5a285928597a4 box17503_12_gram1669_run64_eq (box17503_12_gram1669_run72_eq)))))))))

def box17503_12_gram1669 : Tree 11 := .close 73 0x421021a9a2984098927682a5a285928597a491a495439052438172514251a94182a08490a290a98095802130927691839052a2517251a9413270213097a893a890a872969276928532549183954340a172514251a941903182a0213097a893a850a8a0873254918375a174a154a14381a2514251a94193a853a871a851a870a843989184918387a184a154a1a381a081a941
private theorem box17503_12_gram1669_checked : box17503_12_gram1669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1668_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1669_run (by decide +kernel)

private def box17503_12_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1668_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8918484a1a381a941))).map Grid.toRows)
private def box17503_12_gram1670_run0 : Option (Grid 11) := box17503_12_gram1670_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1670_run0_eq : (box17503_12_gram1668_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8918484a1a381a941)) = box17503_12_gram1670_run0 := by decide +kernel

private def box17503_12_gram1670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1670_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_12_gram1670_run8 : Option (Grid 11) := box17503_12_gram1670_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1670_run8_eq : (box17503_12_gram1670_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_12_gram1670_run8 := by decide +kernel

private theorem box17503_12_gram1670_run : box17503_12_gram1668_right.bind (run row17503Orientation.signs 9 0x918393a8a941918393a8918484a1a381a941) = box17503_12_gram1670_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8918484a1a381a941 box17503_12_gram1670_run0_eq (box17503_12_gram1670_run8_eq)

private def box17503_12_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1670_run8 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1670_left : Option (Grid 11) := box17503_12_gram1670_leftRows.map Grid.ofRows
private theorem box17503_12_gram1670_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1670_run8 0 0 8 10 (-32039551703678) false = box17503_12_gram1670_left := by decide +kernel

private def box17503_12_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1670_run8 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1670_right : Option (Grid 11) := box17503_12_gram1670_rightRows.map Grid.ofRows
private theorem box17503_12_gram1670_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1670_run8 0 0 8 10 (-32039551703678) true = box17503_12_gram1670_right := by decide +kernel

private def box17503_12_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1670_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_12_gram1671_run0 : Option (Grid 11) := box17503_12_gram1671_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1671_run0_eq : (box17503_12_gram1670_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941)) = box17503_12_gram1671_run0 := by decide +kernel

private def box17503_12_gram1671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1671_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251a9412150))).map Grid.toRows)
private def box17503_12_gram1671_run8 : Option (Grid 11) := box17503_12_gram1671_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1671_run8_eq : (box17503_12_gram1671_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251a9412150)) = box17503_12_gram1671_run8 := by decide +kernel

private def box17503_12_gram1671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1671_run8.bind (run row17503Orientation.signs 3 0x21a9a29882a7))).map Grid.toRows)
private def box17503_12_gram1671_run16 : Option (Grid 11) := box17503_12_gram1671_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1671_run16_eq : (box17503_12_gram1671_run8.bind (run row17503Orientation.signs 3 0x21a9a29882a7)) = box17503_12_gram1671_run16 := by decide +kernel

private theorem box17503_12_gram1671_run : box17503_12_gram1670_left.bind (run row17503Orientation.signs 19 0x21a9a29882a721a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941) = box17503_12_gram1671_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x21a9a29882a721a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941 box17503_12_gram1671_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x21a9a29882a721a77296927692a1a2517251a9412150 box17503_12_gram1671_run8_eq (box17503_12_gram1671_run16_eq))

def box17503_12_gram1671 : Tree 11 := .close 19 0x21a9a29882a721a77296927692a1a2517251a941215097a875a851a850a8918484a1a081a941
private theorem box17503_12_gram1671_checked : box17503_12_gram1671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1670_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1671_run (by decide +kernel)

private def box17503_12_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1670_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a851a850a8918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1672_run0 : Option (Grid 11) := box17503_12_gram1672_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1672_run0_eq : (box17503_12_gram1670_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a851a850a8918487a184a1a381a081a941)) = box17503_12_gram1672_run0 := by decide +kernel

private def box17503_12_gram1672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1672_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_12_gram1672_run8 : Option (Grid 11) := box17503_12_gram1672_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1672_run8_eq : (box17503_12_gram1672_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a8)) = box17503_12_gram1672_run8 := by decide +kernel

private def box17503_12_gram1672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1672_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a2989276))).map Grid.toRows)
private def box17503_12_gram1672_run16 : Option (Grid 11) := box17503_12_gram1672_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1672_run16_eq : (box17503_12_gram1672_run8.bind (run row17503Orientation.signs 6 0x312032a921a993a8a2989276)) = box17503_12_gram1672_run16 := by decide +kernel

private theorem box17503_12_gram1672_run : box17503_12_gram1670_right.bind (run row17503Orientation.signs 22 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a851a850a8918487a184a1a381a081a941) = box17503_12_gram1672_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a851a850a8918487a184a1a381a081a941 box17503_12_gram1672_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a8 box17503_12_gram1672_run8_eq (box17503_12_gram1672_run16_eq))

def box17503_12_gram1672 : Tree 11 := .close 22 0x312032a921a993a8a298927682a592a1a2517251a941215097a875a851a850a8918487a184a1a381a081a941
private theorem box17503_12_gram1672_checked : box17503_12_gram1672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1670_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1672_run (by decide +kernel)

def box17503_12_gram1670 : Tree 11 := .split 9 0x918393a8a941918393a8918484a1a381a941 8 10 (-32039551703678) box17503_12_gram1671 box17503_12_gram1672
private theorem box17503_12_gram1670_checked : box17503_12_gram1670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1668_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1670_run box17503_12_gram1670_left_eq box17503_12_gram1670_right_eq box17503_12_gram1671_checked box17503_12_gram1672_checked

def box17503_12_gram1668 : Tree 11 := .split 17 0x93a8a941918393a8a941918393a8a9419183938151a89184918387a184a1a3818031 1 10 (119029551451253) box17503_12_gram1669 box17503_12_gram1670
private theorem box17503_12_gram1668_checked : box17503_12_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1667_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1668_run box17503_12_gram1668_left_eq box17503_12_gram1668_right_eq box17503_12_gram1669_checked box17503_12_gram1670_checked

private def box17503_12_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1667_right.bind (run row17503Orientation.signs 6 0x938190419184918384a18031))).map Grid.toRows)
private def box17503_12_gram1673_run0 : Option (Grid 11) := box17503_12_gram1673_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1673_run0_eq : (box17503_12_gram1667_right.bind (run row17503Orientation.signs 6 0x938190419184918384a18031)) = box17503_12_gram1673_run0 := by decide +kernel

private theorem box17503_12_gram1673_run : box17503_12_gram1667_right.bind (run row17503Orientation.signs 6 0x938190419184918384a18031) = box17503_12_gram1673_run0 :=
  box17503_12_gram1673_run0_eq

private def box17503_12_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1673_run0 0 0 1 10 (119029551451253) false).map Grid.toRows)
private def box17503_12_gram1673_left : Option (Grid 11) := box17503_12_gram1673_leftRows.map Grid.ofRows
private theorem box17503_12_gram1673_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1673_run0 0 0 1 10 (119029551451253) false = box17503_12_gram1673_left := by decide +kernel

private def box17503_12_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1673_run0 0 0 1 10 (119029551451253) true).map Grid.toRows)
private def box17503_12_gram1673_right : Option (Grid 11) := box17503_12_gram1673_rightRows.map Grid.ofRows
private theorem box17503_12_gram1673_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1673_run0 0 0 1 10 (119029551451253) true = box17503_12_gram1673_right := by decide +kernel

private def box17503_12_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1673_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941918393a8a9419184918387a184a1a381))).map Grid.toRows)
private def box17503_12_gram1674_run0 : Option (Grid 11) := box17503_12_gram1674_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1674_run0_eq : (box17503_12_gram1673_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941918393a8a9419184918387a184a1a381)) = box17503_12_gram1674_run0 := by decide +kernel

private def box17503_12_gram1674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1674_run0.bind (run row17503Orientation.signs 6 0x93a891a8a941918393a8a941))).map Grid.toRows)
private def box17503_12_gram1674_run8 : Option (Grid 11) := box17503_12_gram1674_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1674_run8_eq : (box17503_12_gram1674_run0.bind (run row17503Orientation.signs 6 0x93a891a8a941918393a8a941)) = box17503_12_gram1674_run8 := by decide +kernel

private theorem box17503_12_gram1674_run : box17503_12_gram1673_left.bind (run row17503Orientation.signs 14 0x93a891a8a941918393a8a941918393a8a9419184918387a184a1a381) = box17503_12_gram1674_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a891a8a941918393a8a941918393a8a9419184918387a184a1a381 box17503_12_gram1674_run0_eq (box17503_12_gram1674_run8_eq)

private def box17503_12_gram1674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1674_run8 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1674_left : Option (Grid 11) := box17503_12_gram1674_leftRows.map Grid.ofRows
private theorem box17503_12_gram1674_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1674_run8 0 0 8 10 (-32039551703678) false = box17503_12_gram1674_left := by decide +kernel

private def box17503_12_gram1674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1674_run8 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1674_right : Option (Grid 11) := box17503_12_gram1674_rightRows.map Grid.ofRows
private theorem box17503_12_gram1674_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1674_run8 0 0 8 10 (-32039551703678) true = box17503_12_gram1674_right := by decide +kernel

private def box17503_12_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1674_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251215097a875a851a850a8a081a941))).map Grid.toRows)
private def box17503_12_gram1675_run0 : Option (Grid 11) := box17503_12_gram1675_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1675_run0_eq : (box17503_12_gram1674_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a2517251215097a875a851a850a8a081a941)) = box17503_12_gram1675_run0 := by decide +kernel

private def box17503_12_gram1675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1675_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a251))).map Grid.toRows)
private def box17503_12_gram1675_run8 : Option (Grid 11) := box17503_12_gram1675_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1675_run8_eq : (box17503_12_gram1675_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927692a1a251)) = box17503_12_gram1675_run8 := by decide +kernel

private theorem box17503_12_gram1675_run : box17503_12_gram1674_left.bind (run row17503Orientation.signs 16 0x21a9a29882a721a77296927692a1a2517251215097a875a851a850a8a081a941) = box17503_12_gram1675_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a9a29882a721a77296927692a1a2517251215097a875a851a850a8a081a941 box17503_12_gram1675_run0_eq (box17503_12_gram1675_run8_eq)

def box17503_12_gram1675 : Tree 11 := .close 16 0x21a9a29882a721a77296927692a1a2517251215097a875a851a850a8a081a941
private theorem box17503_12_gram1675_checked : box17503_12_gram1675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1674_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1675_run (by decide +kernel)

private def box17503_12_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1674_right.bind (run row17503Orientation.signs 8 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941))).map Grid.toRows)
private def box17503_12_gram1676_run0 : Option (Grid 11) := box17503_12_gram1676_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1676_run0_eq : (box17503_12_gram1674_right.bind (run row17503Orientation.signs 8 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941)) = box17503_12_gram1676_run0 := by decide +kernel

private def box17503_12_gram1676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1676_run0.bind (run row17503Orientation.signs 8 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a8))).map Grid.toRows)
private def box17503_12_gram1676_run8 : Option (Grid 11) := box17503_12_gram1676_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1676_run8_eq : (box17503_12_gram1676_run0.bind (run row17503Orientation.signs 8 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a8)) = box17503_12_gram1676_run8 := by decide +kernel

private def box17503_12_gram1676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1676_run8.bind (run row17503Orientation.signs 7 0x821082a921a992a891a8a29882a7))).map Grid.toRows)
private def box17503_12_gram1676_run16 : Option (Grid 11) := box17503_12_gram1676_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1676_run16_eq : (box17503_12_gram1676_run8.bind (run row17503Orientation.signs 7 0x821082a921a992a891a8a29882a7)) = box17503_12_gram1676_run16 := by decide +kernel

private theorem box17503_12_gram1676_run : box17503_12_gram1674_right.bind (run row17503Orientation.signs 23 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941) = box17503_12_gram1676_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941 box17503_12_gram1676_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a8 box17503_12_gram1676_run8_eq (box17503_12_gram1676_run16_eq))

def box17503_12_gram1676 : Tree 11 := .close 23 0x821082a921a992a891a8a29882a77296927692a1a2517251a941215097a875a891a851a850a8918387a1a081a941
private theorem box17503_12_gram1676_checked : box17503_12_gram1676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1674_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1676_run (by decide +kernel)

def box17503_12_gram1674 : Tree 11 := .split 14 0x93a891a8a941918393a8a941918393a8a9419184918387a184a1a381 8 10 (-32039551703678) box17503_12_gram1675 box17503_12_gram1676
private theorem box17503_12_gram1674_checked : box17503_12_gram1674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1673_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1674_run box17503_12_gram1674_left_eq box17503_12_gram1674_right_eq box17503_12_gram1675_checked box17503_12_gram1676_checked

private def box17503_12_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1673_right.bind (run row17503Orientation.signs 7 0x918393a84381a941918384a1a381))).map Grid.toRows)
private def box17503_12_gram1677_run0 : Option (Grid 11) := box17503_12_gram1677_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1677_run0_eq : (box17503_12_gram1673_right.bind (run row17503Orientation.signs 7 0x918393a84381a941918384a1a381)) = box17503_12_gram1677_run0 := by decide +kernel

private theorem box17503_12_gram1677_run : box17503_12_gram1673_right.bind (run row17503Orientation.signs 7 0x918393a84381a941918384a1a381) = box17503_12_gram1677_run0 :=
  box17503_12_gram1677_run0_eq

private def box17503_12_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1677_run0 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1677_left : Option (Grid 11) := box17503_12_gram1677_leftRows.map Grid.ofRows
private theorem box17503_12_gram1677_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1677_run0 0 0 8 10 (-32039551703678) false = box17503_12_gram1677_left := by decide +kernel

private def box17503_12_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1677_run0 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1677_right : Option (Grid 11) := box17503_12_gram1677_rightRows.map Grid.ofRows
private theorem box17503_12_gram1677_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1677_run0 0 0 8 10 (-32039551703678) true = box17503_12_gram1677_right := by decide +kernel

private def box17503_12_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1677_left.bind (run row17503Orientation.signs 8 0x905292a195a890a89276954354a1a2517251a941215097a875a853a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_12_gram1678_run0 : Option (Grid 11) := box17503_12_gram1678_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1678_run0_eq : (box17503_12_gram1677_left.bind (run row17503Orientation.signs 8 0x905292a195a890a89276954354a1a2517251a941215097a875a853a851a850a8918484a1a081a941)) = box17503_12_gram1678_run0 := by decide +kernel

private def box17503_12_gram1678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1678_run0.bind (run row17503Orientation.signs 8 0x905292a195a890a89276954354a1a2517251a941215097a8))).map Grid.toRows)
private def box17503_12_gram1678_run8 : Option (Grid 11) := box17503_12_gram1678_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1678_run8_eq : (box17503_12_gram1678_run0.bind (run row17503Orientation.signs 8 0x905292a195a890a89276954354a1a2517251a941215097a8)) = box17503_12_gram1678_run8 := by decide +kernel

private def box17503_12_gram1678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1678_run8.bind (run row17503Orientation.signs 4 0x905292a195a890a8))).map Grid.toRows)
private def box17503_12_gram1678_run16 : Option (Grid 11) := box17503_12_gram1678_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1678_run16_eq : (box17503_12_gram1678_run8.bind (run row17503Orientation.signs 4 0x905292a195a890a8)) = box17503_12_gram1678_run16 := by decide +kernel

private theorem box17503_12_gram1678_run : box17503_12_gram1677_left.bind (run row17503Orientation.signs 20 0x905292a195a890a89276954354a1a2517251a941215097a875a853a851a850a8918484a1a081a941) = box17503_12_gram1678_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905292a195a890a89276954354a1a2517251a941215097a875a853a851a850a8918484a1a081a941 box17503_12_gram1678_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a195a890a89276954354a1a2517251a941215097a8 box17503_12_gram1678_run8_eq (box17503_12_gram1678_run16_eq))

def box17503_12_gram1678 : Tree 11 := .close 20 0x905292a195a890a89276954354a1a2517251a941215097a875a853a851a850a8918484a1a081a941
private theorem box17503_12_gram1678_checked : box17503_12_gram1678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1677_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1678_run (by decide +kernel)

private def box17503_12_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1677_right.bind (run row17503Orientation.signs 8 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a851a850a8918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1679_run0 : Option (Grid 11) := box17503_12_gram1679_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1679_run0_eq : (box17503_12_gram1677_right.bind (run row17503Orientation.signs 8 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a851a850a8918487a184a1a381a081a941)) = box17503_12_gram1679_run0 := by decide +kernel

private def box17503_12_gram1679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1679_run0.bind (run row17503Orientation.signs 8 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a8))).map Grid.toRows)
private def box17503_12_gram1679_run8 : Option (Grid 11) := box17503_12_gram1679_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1679_run8_eq : (box17503_12_gram1679_run0.bind (run row17503Orientation.signs 8 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a8)) = box17503_12_gram1679_run8 := by decide +kernel

private def box17503_12_gram1679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1679_run8.bind (run row17503Orientation.signs 7 0x905295a890a89276954354a192a1))).map Grid.toRows)
private def box17503_12_gram1679_run16 : Option (Grid 11) := box17503_12_gram1679_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1679_run16_eq : (box17503_12_gram1679_run8.bind (run row17503Orientation.signs 7 0x905295a890a89276954354a192a1)) = box17503_12_gram1679_run16 := by decide +kernel

private theorem box17503_12_gram1679_run : box17503_12_gram1677_right.bind (run row17503Orientation.signs 23 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a851a850a8918487a184a1a381a081a941) = box17503_12_gram1679_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a851a850a8918487a184a1a381a081a941 box17503_12_gram1679_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a8 box17503_12_gram1679_run8_eq (box17503_12_gram1679_run16_eq))

def box17503_12_gram1679 : Tree 11 := .close 23 0x905295a890a89276954354a192a1a2517251a941215097a875a893a853a851a850a8918487a184a1a381a081a941
private theorem box17503_12_gram1679_checked : box17503_12_gram1679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1677_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1679_run (by decide +kernel)

def box17503_12_gram1677 : Tree 11 := .split 7 0x918393a84381a941918384a1a381 8 10 (-32039551703678) box17503_12_gram1678 box17503_12_gram1679
private theorem box17503_12_gram1677_checked : box17503_12_gram1677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1673_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1677_run box17503_12_gram1677_left_eq box17503_12_gram1677_right_eq box17503_12_gram1678_checked box17503_12_gram1679_checked

def box17503_12_gram1673 : Tree 11 := .split 6 0x938190419184918384a18031 1 10 (119029551451253) box17503_12_gram1674 box17503_12_gram1677
private theorem box17503_12_gram1673_checked : box17503_12_gram1673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1667_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1673_run box17503_12_gram1673_left_eq box17503_12_gram1673_right_eq box17503_12_gram1674_checked box17503_12_gram1677_checked

def box17503_12_gram1667 : Tree 11 := .split 7 0x87a1745187a575a154a195a851a8 1 8 (187740317091245) box17503_12_gram1668 box17503_12_gram1673
private theorem box17503_12_gram1667_checked : box17503_12_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1657_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1667_run box17503_12_gram1667_left_eq box17503_12_gram1667_right_eq box17503_12_gram1668_checked box17503_12_gram1673_checked

def box17503_12_gram1657 : Tree 11 := .split 1 0x51a4 8 10 (-38253123114219) box17503_12_gram1658 box17503_12_gram1667
theorem box17503_12_gram1657_checked : box17503_12_gram1657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1645_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1657_run box17503_12_gram1657_left_eq box17503_12_gram1657_right_eq box17503_12_gram1658_checked box17503_12_gram1667_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
