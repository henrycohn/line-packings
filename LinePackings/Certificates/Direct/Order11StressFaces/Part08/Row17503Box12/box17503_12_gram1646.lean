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
private theorem box17503_12_gram1646_run : box17503_12_gram1645_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1645_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1645_left

private def box17503_12_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1645_left 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1646_left : Option (Grid 11) := box17503_12_gram1646_leftRows.map Grid.ofRows
private theorem box17503_12_gram1646_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1645_left 0 0 8 10 (-38253123114219) false = box17503_12_gram1646_left := by decide +kernel

private def box17503_12_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1645_left 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1646_right : Option (Grid 11) := box17503_12_gram1646_rightRows.map Grid.ofRows
private theorem box17503_12_gram1646_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1645_left 0 0 8 10 (-38253123114219) true = box17503_12_gram1646_right := by decide +kernel

private def box17503_12_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1646_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_12_gram1647_run0 : Option (Grid 11) := box17503_12_gram1647_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1647_run0_eq : (box17503_12_gram1646_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_12_gram1647_run0 := by decide +kernel

private theorem box17503_12_gram1647_run : box17503_12_gram1646_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_12_gram1647_run0 :=
  box17503_12_gram1647_run0_eq

private def box17503_12_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1647_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1647_left : Option (Grid 11) := box17503_12_gram1647_leftRows.map Grid.ofRows
private theorem box17503_12_gram1647_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1647_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1647_left := by decide +kernel

private def box17503_12_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1647_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1647_right : Option (Grid 11) := box17503_12_gram1647_rightRows.map Grid.ofRows
private theorem box17503_12_gram1647_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1647_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1647_right := by decide +kernel

private def box17503_12_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1647_left.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1648_run0 : Option (Grid 11) := box17503_12_gram1648_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run0_eq : (box17503_12_gram1647_left.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a89184918387a184a1a3819381a0818031)) = box17503_12_gram1648_run0 := by decide +kernel

private def box17503_12_gram1648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1648_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a8))).map Grid.toRows)
private def box17503_12_gram1648_run8 : Option (Grid 11) := box17503_12_gram1648_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run8_eq : (box17503_12_gram1648_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a8)) = box17503_12_gram1648_run8 := by decide +kernel

private def box17503_12_gram1648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1648_run8.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a1))).map Grid.toRows)
private def box17503_12_gram1648_run16 : Option (Grid 11) := box17503_12_gram1648_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run16_eq : (box17503_12_gram1648_run8.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a1)) = box17503_12_gram1648_run16 := by decide +kernel

private def box17503_12_gram1648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1648_run16.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_12_gram1648_run24 : Option (Grid 11) := box17503_12_gram1648_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run24_eq : (box17503_12_gram1648_run16.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8)) = box17503_12_gram1648_run24 := by decide +kernel

private def box17503_12_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1648_run24.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a285928572859543))).map Grid.toRows)
private def box17503_12_gram1648_run32 : Option (Grid 11) := box17503_12_gram1648_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run32_eq : (box17503_12_gram1648_run24.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0324093a842989276a285928572859543)) = box17503_12_gram1648_run32 := by decide +kernel

private def box17503_12_gram1648_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1648_run32.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0))).map Grid.toRows)
private def box17503_12_gram1648_run40 : Option (Grid 11) := box17503_12_gram1648_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run40_eq : (box17503_12_gram1648_run32.bind (run row17503Orientation.signs 8 0x542121305120321021a44293924342a121a0)) = box17503_12_gram1648_run40 := by decide +kernel

private def box17503_12_gram1648_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1648_run40.bind (run row17503Orientation.signs 1 0x5421))).map Grid.toRows)
private def box17503_12_gram1648_run48 : Option (Grid 11) := box17503_12_gram1648_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1648_run48_eq : (box17503_12_gram1648_run40.bind (run row17503Orientation.signs 1 0x5421)) = box17503_12_gram1648_run48 := by decide +kernel

private theorem box17503_12_gram1648_run : box17503_12_gram1647_left.bind (run row17503Orientation.signs 49 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a89184918387a184a1a3819381a0818031) = box17503_12_gram1648_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a89184918387a184a1a3819381a0818031 box17503_12_gram1648_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a8 box17503_12_gram1648_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a1 box17503_12_gram1648_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8 box17503_12_gram1648_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x542121305120321021a44293924342a121a0324093a842989276a285928572859543 box17503_12_gram1648_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x542121305120321021a44293924342a121a0 box17503_12_gram1648_run40_eq (box17503_12_gram1648_run48_eq))))))

def box17503_12_gram1648 : Tree 11 := .close 49 0x542121305120321021a44293924342a121a0324093a842989276a28592857285954397a14251a94182a0a285918382a093a8a2859781a94182a050a8a087918375a154a1938143814081a25153a851a870a89184918387a184a1a3819381a0818031
private theorem box17503_12_gram1648_checked : box17503_12_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1647_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1648_run (by decide +kernel)

private def box17503_12_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1647_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a1a941918393a8a94191839381918375a19381904151a89184918384a1a3818031))).map Grid.toRows)
private def box17503_12_gram1649_run0 : Option (Grid 11) := box17503_12_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1649_run0_eq : (box17503_12_gram1647_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a1a941918393a8a94191839381918375a19381904151a89184918384a1a3818031)) = box17503_12_gram1649_run0 := by decide +kernel

private def box17503_12_gram1649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1649_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a1a941918393a8a94191839381918375a1))).map Grid.toRows)
private def box17503_12_gram1649_run8 : Option (Grid 11) := box17503_12_gram1649_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1649_run8_eq : (box17503_12_gram1649_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a1a941918393a8a94191839381918375a1)) = box17503_12_gram1649_run8 := by decide +kernel

private def box17503_12_gram1649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1649_run8.bind (run row17503Orientation.signs 6 0x918393a8a941918393a897a1))).map Grid.toRows)
private def box17503_12_gram1649_run16 : Option (Grid 11) := box17503_12_gram1649_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1649_run16_eq : (box17503_12_gram1649_run8.bind (run row17503Orientation.signs 6 0x918393a8a941918393a897a1)) = box17503_12_gram1649_run16 := by decide +kernel

private theorem box17503_12_gram1649_run : box17503_12_gram1647_right.bind (run row17503Orientation.signs 22 0x918393a8a941918393a897a1a941918393a8a94191839381918375a19381904151a89184918384a1a3818031) = box17503_12_gram1649_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x918393a8a941918393a897a1a941918393a8a94191839381918375a19381904151a89184918384a1a3818031 box17503_12_gram1649_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x918393a8a941918393a897a1a941918393a8a94191839381918375a1 box17503_12_gram1649_run8_eq (box17503_12_gram1649_run16_eq))

private def box17503_12_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1649_run16 0 0 1 10 (106602408630171) false).map Grid.toRows)
private def box17503_12_gram1649_left : Option (Grid 11) := box17503_12_gram1649_leftRows.map Grid.ofRows
private theorem box17503_12_gram1649_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1649_run16 0 0 1 10 (106602408630171) false = box17503_12_gram1649_left := by decide +kernel

private def box17503_12_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1649_run16 0 0 1 10 (106602408630171) true).map Grid.toRows)
private def box17503_12_gram1649_right : Option (Grid 11) := box17503_12_gram1649_rightRows.map Grid.ofRows
private theorem box17503_12_gram1649_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1649_run16 0 0 1 10 (106602408630171) true = box17503_12_gram1649_right := by decide +kernel

private def box17503_12_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1649_left.bind (run row17503Orientation.signs 8 0x8094905292a190a89276954354a14381a2517251215097a853a851a850a8918487a175a184a140a1a081a941))).map Grid.toRows)
private def box17503_12_gram1650_run0 : Option (Grid 11) := box17503_12_gram1650_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1650_run0_eq : (box17503_12_gram1649_left.bind (run row17503Orientation.signs 8 0x8094905292a190a89276954354a14381a2517251215097a853a851a850a8918487a175a184a140a1a081a941)) = box17503_12_gram1650_run0 := by decide +kernel

private def box17503_12_gram1650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1650_run0.bind (run row17503Orientation.signs 8 0x8094905292a190a89276954354a14381a2517251215097a853a851a8))).map Grid.toRows)
private def box17503_12_gram1650_run8 : Option (Grid 11) := box17503_12_gram1650_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1650_run8_eq : (box17503_12_gram1650_run0.bind (run row17503Orientation.signs 8 0x8094905292a190a89276954354a14381a2517251215097a853a851a8)) = box17503_12_gram1650_run8 := by decide +kernel

private def box17503_12_gram1650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1650_run8.bind (run row17503Orientation.signs 6 0x8094905292a190a892769543))).map Grid.toRows)
private def box17503_12_gram1650_run16 : Option (Grid 11) := box17503_12_gram1650_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1650_run16_eq : (box17503_12_gram1650_run8.bind (run row17503Orientation.signs 6 0x8094905292a190a892769543)) = box17503_12_gram1650_run16 := by decide +kernel

private theorem box17503_12_gram1650_run : box17503_12_gram1649_left.bind (run row17503Orientation.signs 22 0x8094905292a190a89276954354a14381a2517251215097a853a851a850a8918487a175a184a140a1a081a941) = box17503_12_gram1650_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292a190a89276954354a14381a2517251215097a853a851a850a8918487a175a184a140a1a081a941 box17503_12_gram1650_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a190a89276954354a14381a2517251215097a853a851a8 box17503_12_gram1650_run8_eq (box17503_12_gram1650_run16_eq))

def box17503_12_gram1650 : Tree 11 := .close 22 0x8094905292a190a89276954354a14381a2517251215097a853a851a850a8918487a175a184a140a1a081a941
private theorem box17503_12_gram1650_checked : box17503_12_gram1650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1649_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1650_run (by decide +kernel)

private def box17503_12_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1649_right.bind (run row17503Orientation.signs 8 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1651_run0 : Option (Grid 11) := box17503_12_gram1651_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1651_run0_eq : (box17503_12_gram1649_right.bind (run row17503Orientation.signs 8 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941)) = box17503_12_gram1651_run0 := by decide +kernel

private def box17503_12_gram1651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1651_run0.bind (run row17503Orientation.signs 8 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a8))).map Grid.toRows)
private def box17503_12_gram1651_run8 : Option (Grid 11) := box17503_12_gram1651_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1651_run8_eq : (box17503_12_gram1651_run0.bind (run row17503Orientation.signs 8 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a8)) = box17503_12_gram1651_run8 := by decide +kernel

private def box17503_12_gram1651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1651_run8.bind (run row17503Orientation.signs 8 0x84104098905292a195a89276954354a1))).map Grid.toRows)
private def box17503_12_gram1651_run16 : Option (Grid 11) := box17503_12_gram1651_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1651_run16_eq : (box17503_12_gram1651_run8.bind (run row17503Orientation.signs 8 0x84104098905292a195a89276954354a1)) = box17503_12_gram1651_run16 := by decide +kernel

private theorem box17503_12_gram1651_run : box17503_12_gram1649_right.bind (run row17503Orientation.signs 24 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941) = box17503_12_gram1651_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941 box17503_12_gram1651_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a8 box17503_12_gram1651_run8_eq (box17503_12_gram1651_run16_eq))

def box17503_12_gram1651 : Tree 11 := .close 24 0x84104098905292a195a89276954354a14381a2517251a941215097a893a853a851a850a8918484a140a1a381a081a941
private theorem box17503_12_gram1651_checked : box17503_12_gram1651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1649_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1651_run (by decide +kernel)

def box17503_12_gram1649 : Tree 11 := .split 22 0x918393a8a941918393a897a1a941918393a8a94191839381918375a19381904151a89184918384a1a3818031 1 10 (106602408630171) box17503_12_gram1650 box17503_12_gram1651
private theorem box17503_12_gram1649_checked : box17503_12_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1647_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1649_run box17503_12_gram1649_left_eq box17503_12_gram1649_right_eq box17503_12_gram1650_checked box17503_12_gram1651_checked

def box17503_12_gram1647 : Tree 11 := .split 4 0x87a187a575a151a8 1 8 (187740317091245) box17503_12_gram1648 box17503_12_gram1649
private theorem box17503_12_gram1647_checked : box17503_12_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1646_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1647_run box17503_12_gram1647_left_eq box17503_12_gram1647_right_eq box17503_12_gram1648_checked box17503_12_gram1649_checked

private def box17503_12_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1646_right.bind (run row17503Orientation.signs 7 0x87a1904187a5918375a151a840a1))).map Grid.toRows)
private def box17503_12_gram1652_run0 : Option (Grid 11) := box17503_12_gram1652_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1652_run0_eq : (box17503_12_gram1646_right.bind (run row17503Orientation.signs 7 0x87a1904187a5918375a151a840a1)) = box17503_12_gram1652_run0 := by decide +kernel

private theorem box17503_12_gram1652_run : box17503_12_gram1646_right.bind (run row17503Orientation.signs 7 0x87a1904187a5918375a151a840a1) = box17503_12_gram1652_run0 :=
  box17503_12_gram1652_run0_eq

private def box17503_12_gram1652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1652_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram1652_left : Option (Grid 11) := box17503_12_gram1652_leftRows.map Grid.ofRows
private theorem box17503_12_gram1652_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1652_run0 0 0 1 8 (187740317091245) false = box17503_12_gram1652_left := by decide +kernel

private def box17503_12_gram1652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1652_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram1652_right : Option (Grid 11) := box17503_12_gram1652_rightRows.map Grid.ofRows
private theorem box17503_12_gram1652_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1652_run0 0 0 1 8 (187740317091245) true = box17503_12_gram1652_right := by decide +kernel

private def box17503_12_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1652_left.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a08791849183708387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1653_run0 : Option (Grid 11) := box17503_12_gram1653_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run0_eq : (box17503_12_gram1652_left.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a08791849183708387a184a1a3819381a0818031)) = box17503_12_gram1653_run0 := by decide +kernel

private def box17503_12_gram1653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1653_run0.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a0879184))).map Grid.toRows)
private def box17503_12_gram1653_run8 : Option (Grid 11) := box17503_12_gram1653_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run8_eq : (box17503_12_gram1653_run0.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a0879184)) = box17503_12_gram1653_run8 := by decide +kernel

private def box17503_12_gram1653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1653_run8.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a19781))).map Grid.toRows)
private def box17503_12_gram1653_run16 : Option (Grid 11) := box17503_12_gram1653_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run16_eq : (box17503_12_gram1653_run8.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a19781)) = box17503_12_gram1653_run16 := by decide +kernel

private def box17503_12_gram1653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1653_run16.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a941))).map Grid.toRows)
private def box17503_12_gram1653_run24 : Option (Grid 11) := box17503_12_gram1653_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run24_eq : (box17503_12_gram1653_run16.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a941)) = box17503_12_gram1653_run24 := by decide +kernel

private def box17503_12_gram1653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1653_run24.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a285))).map Grid.toRows)
private def box17503_12_gram1653_run32 : Option (Grid 11) := box17503_12_gram1653_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run32_eq : (box17503_12_gram1653_run24.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a285)) = box17503_12_gram1653_run32 := by decide +kernel

private def box17503_12_gram1653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1653_run32.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a84298))).map Grid.toRows)
private def box17503_12_gram1653_run40 : Option (Grid 11) := box17503_12_gram1653_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run40_eq : (box17503_12_gram1653_run32.bind (run row17503Orientation.signs 8 0x21a44293923142a02130321021a993a84298)) = box17503_12_gram1653_run40 := by decide +kernel

private def box17503_12_gram1653_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1653_run40.bind (run row17503Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box17503_12_gram1653_run48 : Option (Grid 11) := box17503_12_gram1653_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1653_run48_eq : (box17503_12_gram1653_run40.bind (run row17503Orientation.signs 1 0x21a4)) = box17503_12_gram1653_run48 := by decide +kernel

private theorem box17503_12_gram1653_run : box17503_12_gram1652_left.bind (run row17503Orientation.signs 49 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a08791849183708387a184a1a3819381a0818031) = box17503_12_gram1653_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a08791849183708387a184a1a3819381a0818031 box17503_12_gram1653_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a0879184 box17503_12_gram1653_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a19781 box17503_12_gram1653_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a941 box17503_12_gram1653_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a285 box17503_12_gram1653_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21a44293923142a02130321021a993a84298 box17503_12_gram1653_run40_eq (box17503_12_gram1653_run48_eq))))))

def box17503_12_gram1653 : Tree 11 := .close 49 0x21a44293923142a02130321021a993a842989276a285728592a1a94182a097a8a2859183a94182a093a8a28591849183a94184a082a093a8a087918375a140a1978193814381a251a94151a870a8a08791849183708387a184a1a3819381a0818031
private theorem box17503_12_gram1653_checked : box17503_12_gram1653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1652_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1653_run (by decide +kernel)

private def box17503_12_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1652_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191839381438170a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1654_run0 : Option (Grid 11) := box17503_12_gram1654_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1654_run0_eq : (box17503_12_gram1652_right.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191839381438170a89184918384a1a3819381a0818031)) = box17503_12_gram1654_run0 := by decide +kernel

private def box17503_12_gram1654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1654_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a941918393814381))).map Grid.toRows)
private def box17503_12_gram1654_run8 : Option (Grid 11) := box17503_12_gram1654_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1654_run8_eq : (box17503_12_gram1654_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a941918393814381)) = box17503_12_gram1654_run8 := by decide +kernel

private def box17503_12_gram1654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1654_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a9419183))).map Grid.toRows)
private def box17503_12_gram1654_run16 : Option (Grid 11) := box17503_12_gram1654_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1654_run16_eq : (box17503_12_gram1654_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a9419183)) = box17503_12_gram1654_run16 := by decide +kernel

private def box17503_12_gram1654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1654_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_12_gram1654_run24 : Option (Grid 11) := box17503_12_gram1654_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1654_run24_eq : (box17503_12_gram1654_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_12_gram1654_run24 := by decide +kernel

private def box17503_12_gram1654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1654_run24.bind (run row17503Orientation.signs 4 0x93a891a89183a941))).map Grid.toRows)
private def box17503_12_gram1654_run32 : Option (Grid 11) := box17503_12_gram1654_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1654_run32_eq : (box17503_12_gram1654_run24.bind (run row17503Orientation.signs 4 0x93a891a89183a941)) = box17503_12_gram1654_run32 := by decide +kernel

private theorem box17503_12_gram1654_run : box17503_12_gram1652_right.bind (run row17503Orientation.signs 36 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191839381438170a89184918384a1a3819381a0818031) = box17503_12_gram1654_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191839381438170a89184918384a1a3819381a0818031 box17503_12_gram1654_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a941918393814381 box17503_12_gram1654_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a9419183 box17503_12_gram1654_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a89183a94193a891a89183a94193a891a89183a941 box17503_12_gram1654_run24_eq (box17503_12_gram1654_run32_eq))))

private def box17503_12_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1654_run32 0 0 8 10 (-32039551703678) false).map Grid.toRows)
private def box17503_12_gram1654_left : Option (Grid 11) := box17503_12_gram1654_leftRows.map Grid.ofRows
private theorem box17503_12_gram1654_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1654_run32 0 0 8 10 (-32039551703678) false = box17503_12_gram1654_left := by decide +kernel

private def box17503_12_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1654_run32 0 0 8 10 (-32039551703678) true).map Grid.toRows)
private def box17503_12_gram1654_right : Option (Grid 11) := box17503_12_gram1654_rightRows.map Grid.ofRows
private theorem box17503_12_gram1654_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1654_run32 0 0 8 10 (-32039551703678) true = box17503_12_gram1654_right := by decide +kernel

private def box17503_12_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1654_left.bind (run row17503Orientation.signs 8 0x8094409390529276954354a192a14381a2517251215097a895a875a893a853a851a890a850a884a140a1a081))).map Grid.toRows)
private def box17503_12_gram1655_run0 : Option (Grid 11) := box17503_12_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1655_run0_eq : (box17503_12_gram1654_left.bind (run row17503Orientation.signs 8 0x8094409390529276954354a192a14381a2517251215097a895a875a893a853a851a890a850a884a140a1a081)) = box17503_12_gram1655_run0 := by decide +kernel

private def box17503_12_gram1655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1655_run0.bind (run row17503Orientation.signs 8 0x8094409390529276954354a192a14381a2517251215097a895a875a8))).map Grid.toRows)
private def box17503_12_gram1655_run8 : Option (Grid 11) := box17503_12_gram1655_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1655_run8_eq : (box17503_12_gram1655_run0.bind (run row17503Orientation.signs 8 0x8094409390529276954354a192a14381a2517251215097a895a875a8)) = box17503_12_gram1655_run8 := by decide +kernel

private def box17503_12_gram1655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1655_run8.bind (run row17503Orientation.signs 6 0x8094409390529276954354a1))).map Grid.toRows)
private def box17503_12_gram1655_run16 : Option (Grid 11) := box17503_12_gram1655_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1655_run16_eq : (box17503_12_gram1655_run8.bind (run row17503Orientation.signs 6 0x8094409390529276954354a1)) = box17503_12_gram1655_run16 := by decide +kernel

private theorem box17503_12_gram1655_run : box17503_12_gram1654_left.bind (run row17503Orientation.signs 22 0x8094409390529276954354a192a14381a2517251215097a895a875a893a853a851a890a850a884a140a1a081) = box17503_12_gram1655_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094409390529276954354a192a14381a2517251215097a895a875a893a853a851a890a850a884a140a1a081 box17503_12_gram1655_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094409390529276954354a192a14381a2517251215097a895a875a8 box17503_12_gram1655_run8_eq (box17503_12_gram1655_run16_eq))

def box17503_12_gram1655 : Tree 11 := .close 22 0x8094409390529276954354a192a14381a2517251215097a895a875a893a853a851a890a850a884a140a1a081
private theorem box17503_12_gram1655_checked : box17503_12_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1654_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1655_run (by decide +kernel)

private def box17503_12_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1654_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a84398a087918387a184a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1656_run0 : Option (Grid 11) := box17503_12_gram1656_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run0_eq : (box17503_12_gram1654_right.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a84398a087918387a184a1a381a081a941)) = box17503_12_gram1656_run0 := by decide +kernel

private def box17503_12_gram1656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a8))).map Grid.toRows)
private def box17503_12_gram1656_run8 : Option (Grid 11) := box17503_12_gram1656_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run8_eq : (box17503_12_gram1656_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a8)) = box17503_12_gram1656_run8 := by decide +kernel

private def box17503_12_gram1656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a8))).map Grid.toRows)
private def box17503_12_gram1656_run16 : Option (Grid 11) := box17503_12_gram1656_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run16_eq : (box17503_12_gram1656_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a8)) = box17503_12_gram1656_run16 := by decide +kernel

private def box17503_12_gram1656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a087))).map Grid.toRows)
private def box17503_12_gram1656_run24 : Option (Grid 11) := box17503_12_gram1656_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run24_eq : (box17503_12_gram1656_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a087)) = box17503_12_gram1656_run24 := by decide +kernel

private def box17503_12_gram1656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251))).map Grid.toRows)
private def box17503_12_gram1656_run32 : Option (Grid 11) := box17503_12_gram1656_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run32_eq : (box17503_12_gram1656_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251)) = box17503_12_gram1656_run32 := by decide +kernel

private def box17503_12_gram1656_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296))).map Grid.toRows)
private def box17503_12_gram1656_run40 : Option (Grid 11) := box17503_12_gram1656_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run40_eq : (box17503_12_gram1656_run32.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296)) = box17503_12_gram1656_run40 := by decide +kernel

private def box17503_12_gram1656_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run40.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251))).map Grid.toRows)
private def box17503_12_gram1656_run48 : Option (Grid 11) := box17503_12_gram1656_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run48_eq : (box17503_12_gram1656_run40.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251)) = box17503_12_gram1656_run48 := by decide +kernel

private def box17503_12_gram1656_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run48.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a8))).map Grid.toRows)
private def box17503_12_gram1656_run56 : Option (Grid 11) := box17503_12_gram1656_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run56_eq : (box17503_12_gram1656_run48.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a8)) = box17503_12_gram1656_run56 := by decide +kernel

private def box17503_12_gram1656_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run56.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1))).map Grid.toRows)
private def box17503_12_gram1656_run64 : Option (Grid 11) := box17503_12_gram1656_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run64_eq : (box17503_12_gram1656_run56.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1)) = box17503_12_gram1656_run64 := by decide +kernel

private def box17503_12_gram1656_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1656_run64.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a29091802150))).map Grid.toRows)
private def box17503_12_gram1656_run72 : Option (Grid 11) := box17503_12_gram1656_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1656_run72_eq : (box17503_12_gram1656_run64.bind (run row17503Orientation.signs 8 0x905295a192a1a251a941a29091802150)) = box17503_12_gram1656_run72 := by decide +kernel

private theorem box17503_12_gram1656_run : box17503_12_gram1654_right.bind (run row17503Orientation.signs 80 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a84398a087918387a184a1a381a081a941) = box17503_12_gram1656_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a84398a087918387a184a1a381a081a941 box17503_12_gram1656_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a8 box17503_12_gram1656_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a8 box17503_12_gram1656_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a087 box17503_12_gram1656_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251 box17503_12_gram1656_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296 box17503_12_gram1656_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251 box17503_12_gram1656_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a8 box17503_12_gram1656_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1 box17503_12_gram1656_run64_eq (box17503_12_gram1656_run72_eq)))))))))

def box17503_12_gram1656 : Tree 11 := .close 80 0x905295a192a1a251a941a2909180215095a890a850a8a098927691a4906292a1a2517251a941a290a980213097a891a890a89276325491836072905272514251a9419541a980213097a893a891a87296927632549183905292a1a25172514251a9419541215097a893a891a850a8a0879276918354a17251a941215097a895a875a893a853a891a871a851a870a850a84398a087918387a184a1a381a081a941
private theorem box17503_12_gram1656_checked : box17503_12_gram1656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1654_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1656_run (by decide +kernel)

def box17503_12_gram1654 : Tree 11 := .split 36 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a941918393a8a941918393a8a94191839381438170a89184918384a1a3819381a0818031 8 10 (-32039551703678) box17503_12_gram1655 box17503_12_gram1656
private theorem box17503_12_gram1654_checked : box17503_12_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1652_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1654_run box17503_12_gram1654_left_eq box17503_12_gram1654_right_eq box17503_12_gram1655_checked box17503_12_gram1656_checked

def box17503_12_gram1652 : Tree 11 := .split 7 0x87a1904187a5918375a151a840a1 1 8 (187740317091245) box17503_12_gram1653 box17503_12_gram1654
private theorem box17503_12_gram1652_checked : box17503_12_gram1652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1646_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1652_run box17503_12_gram1652_left_eq box17503_12_gram1652_right_eq box17503_12_gram1653_checked box17503_12_gram1654_checked

def box17503_12_gram1646 : Tree 11 := .split 0 0x0 8 10 (-38253123114219) box17503_12_gram1647 box17503_12_gram1652
theorem box17503_12_gram1646_checked : box17503_12_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1645_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1646_run box17503_12_gram1646_left_eq box17503_12_gram1646_right_eq box17503_12_gram1647_checked box17503_12_gram1652_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
