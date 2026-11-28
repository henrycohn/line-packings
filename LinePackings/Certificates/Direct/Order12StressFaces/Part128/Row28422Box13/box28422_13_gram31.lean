module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box13.Bounds

/-! # Gram checks for row 28422 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram30_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_13_gram31_run0 : Option (Grid 12) := box28422_13_gram31_run0Rows.map Grid.ofRows
private theorem box28422_13_gram31_run0_eq : (box28422_13_gram30_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_13_gram31_run0 := by decide +kernel

private theorem box28422_13_gram31_run : box28422_13_gram30_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_13_gram31_run0 :=
  box28422_13_gram31_run0_eq

private def box28422_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram31_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box28422_13_gram31_left : Option (Grid 12) := box28422_13_gram31_leftRows.map Grid.ofRows
private theorem box28422_13_gram31_left_eq : splitChild? row28422Orientation.signs box28422_13_gram31_run0 0 0 4 7 (-73001715535640) false = box28422_13_gram31_left := by decide +kernel

private def box28422_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram31_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box28422_13_gram31_right : Option (Grid 12) := box28422_13_gram31_rightRows.map Grid.ofRows
private theorem box28422_13_gram31_right_eq : splitChild? row28422Orientation.signs box28422_13_gram31_run0 0 0 4 7 (-73001715535640) true = box28422_13_gram31_right := by decide +kernel

private def box28422_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram31_left.bind (run row28422Orientation.signs 3 0xa97497a49740))).map Grid.toRows)
private def box28422_13_gram32_run0 : Option (Grid 12) := box28422_13_gram32_run0Rows.map Grid.ofRows
private theorem box28422_13_gram32_run0_eq : (box28422_13_gram31_left.bind (run row28422Orientation.signs 3 0xa97497a49740)) = box28422_13_gram32_run0 := by decide +kernel

private theorem box28422_13_gram32_run : box28422_13_gram31_left.bind (run row28422Orientation.signs 3 0xa97497a49740) = box28422_13_gram32_run0 :=
  box28422_13_gram32_run0_eq

private def box28422_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram32_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box28422_13_gram32_left : Option (Grid 12) := box28422_13_gram32_leftRows.map Grid.ofRows
private theorem box28422_13_gram32_left_eq : splitChild? row28422Orientation.signs box28422_13_gram32_run0 0 0 0 7 (140980850685605) false = box28422_13_gram32_left := by decide +kernel

private def box28422_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram32_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box28422_13_gram32_right : Option (Grid 12) := box28422_13_gram32_rightRows.map Grid.ofRows
private theorem box28422_13_gram32_right_eq : splitChild? row28422Orientation.signs box28422_13_gram32_run0 0 0 0 7 (140980850685605) true = box28422_13_gram32_right := by decide +kernel

private def box28422_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram32_left.bind (run row28422Orientation.signs 15 0x70838073734174a071a4a074a04174a0a190a097a087a974a89371909740))).map Grid.toRows)
private def box28422_13_gram33_run0 : Option (Grid 12) := box28422_13_gram33_run0Rows.map Grid.ofRows
private theorem box28422_13_gram33_run0_eq : (box28422_13_gram32_left.bind (run row28422Orientation.signs 15 0x70838073734174a071a4a074a04174a0a190a097a087a974a89371909740)) = box28422_13_gram33_run0 := by decide +kernel

private theorem box28422_13_gram33_run : box28422_13_gram32_left.bind (run row28422Orientation.signs 15 0x70838073734174a071a4a074a04174a0a190a097a087a974a89371909740) = box28422_13_gram33_run0 :=
  box28422_13_gram33_run0_eq

def box28422_13_gram33 : Tree 12 := .close 15 0x70838073734174a071a4a074a04174a0a190a097a087a974a89371909740
private theorem box28422_13_gram33_checked : box28422_13_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram33_run (by decide +kernel)

private def box28422_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram32_right.bind (run row28422Orientation.signs 32 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a6946493a94063a9a097a6946493a091b4816390a940b1a56094a174a074a190a097a940a6976497a09764936390a940b087a087a89376926072b781719092709740))).map Grid.toRows)
private def box28422_13_gram34_run0 : Option (Grid 12) := box28422_13_gram34_run0Rows.map Grid.ofRows
private theorem box28422_13_gram34_run0_eq : (box28422_13_gram32_right.bind (run row28422Orientation.signs 32 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a6946493a94063a9a097a6946493a091b4816390a940b1a56094a174a074a190a097a940a6976497a09764936390a940b087a087a89376926072b781719092709740)) = box28422_13_gram34_run0 := by decide +kernel

private def box28422_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram34_run0.bind (run row28422Orientation.signs 32 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a694))).map Grid.toRows)
private def box28422_13_gram34_run32 : Option (Grid 12) := box28422_13_gram34_run32Rows.map Grid.ofRows
private theorem box28422_13_gram34_run32_eq : (box28422_13_gram34_run0.bind (run row28422Orientation.signs 32 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a694)) = box28422_13_gram34_run32 := by decide +kernel

private def box28422_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram34_run32.bind (run row28422Orientation.signs 32 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9))).map Grid.toRows)
private def box28422_13_gram34_run64 : Option (Grid 12) := box28422_13_gram34_run64Rows.map Grid.ofRows
private theorem box28422_13_gram34_run64_eq : (box28422_13_gram34_run32.bind (run row28422Orientation.signs 32 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9)) = box28422_13_gram34_run64 := by decide +kernel

private def box28422_13_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram34_run64.bind (run row28422Orientation.signs 9 0xa097b1a5ba51ba90a190a940b1a5b084b451))).map Grid.toRows)
private def box28422_13_gram34_run96 : Option (Grid 12) := box28422_13_gram34_run96Rows.map Grid.ofRows
private theorem box28422_13_gram34_run96_eq : (box28422_13_gram34_run64.bind (run row28422Orientation.signs 9 0xa097b1a5ba51ba90a190a940b1a5b084b451)) = box28422_13_gram34_run96 := by decide +kernel

private theorem box28422_13_gram34_run : box28422_13_gram32_right.bind (run row28422Orientation.signs 105 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a6946493a94063a9a097a6946493a091b4816390a940b1a56094a174a074a190a097a940a6976497a09764936390a940b087a087a89376926072b781719092709740) = box28422_13_gram34_run96 :=
  run_from_eq row28422Orientation.signs 32 73 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a6946493a94063a9a097a6946493a091b4816390a940b1a56094a174a074a190a097a940a6976497a09764936390a940b087a087a89376926072b781719092709740 box28422_13_gram34_run0_eq (run_from_eq row28422Orientation.signs 32 41 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a694 box28422_13_gram34_run32_eq (run_from_eq row28422Orientation.signs 32 9 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9 box28422_13_gram34_run64_eq (box28422_13_gram34_run96_eq)))

private def box28422_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram34_run96 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box28422_13_gram34_left : Option (Grid 12) := box28422_13_gram34_leftRows.map Grid.ofRows
private theorem box28422_13_gram34_left_eq : splitChild? row28422Orientation.signs box28422_13_gram34_run96 0 0 4 7 (-95661427252296) false = box28422_13_gram34_left := by decide +kernel

private def box28422_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_13_gram34_run96 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box28422_13_gram34_right : Option (Grid 12) := box28422_13_gram34_rightRows.map Grid.ofRows
private theorem box28422_13_gram34_right_eq : splitChild? row28422Orientation.signs box28422_13_gram34_run96 0 0 4 7 (-95661427252296) true = box28422_13_gram34_right := by decide +kernel

private def box28422_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram34_left.bind (run row28422Orientation.signs 30 0x73a973b8b3a597b153a1ba91b791b981b7819871ba51b921a19071902190a9409740a340a097b2969276b1a597a471a470a4a074ba91ba51a190a940))).map Grid.toRows)
private def box28422_13_gram35_run0 : Option (Grid 12) := box28422_13_gram35_run0Rows.map Grid.ofRows
private theorem box28422_13_gram35_run0_eq : (box28422_13_gram34_left.bind (run row28422Orientation.signs 30 0x73a973b8b3a597b153a1ba91b791b981b7819871ba51b921a19071902190a9409740a340a097b2969276b1a597a471a470a4a074ba91ba51a190a940)) = box28422_13_gram35_run0 := by decide +kernel

private theorem box28422_13_gram35_run : box28422_13_gram34_left.bind (run row28422Orientation.signs 30 0x73a973b8b3a597b153a1ba91b791b981b7819871ba51b921a19071902190a9409740a340a097b2969276b1a597a471a470a4a074ba91ba51a190a940) = box28422_13_gram35_run0 :=
  box28422_13_gram35_run0_eq

def box28422_13_gram35 : Tree 12 := .close 30 0x73a973b8b3a597b153a1ba91b791b981b7819871ba51b921a19071902190a9409740a340a097b2969276b1a597a471a470a4a074ba91ba51a190a940
private theorem box28422_13_gram35_checked : box28422_13_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box28422_13_gram35_run (by decide +kernel)

private def box28422_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram34_right.bind (run row28422Orientation.signs 3 0x807480438471))).map Grid.toRows)
private def box28422_13_gram36_run0 : Option (Grid 12) := box28422_13_gram36_run0Rows.map Grid.ofRows
private theorem box28422_13_gram36_run0_eq : (box28422_13_gram34_right.bind (run row28422Orientation.signs 3 0x807480438471)) = box28422_13_gram36_run0 := by decide +kernel

private theorem box28422_13_gram36_run : box28422_13_gram34_right.bind (run row28422Orientation.signs 3 0x807480438471) = box28422_13_gram36_run0 :=
  box28422_13_gram36_run0_eq

def box28422_13_gram36 : Tree 12 := .close 3 0x807480438471
private theorem box28422_13_gram36_checked : box28422_13_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram36_run (by decide +kernel)

def box28422_13_gram34 : Tree 12 := .split 105 0xa097b1a5ba51ba90a190a940b1a5b084b451ba90a097b496b1a5b0846493b06254a1b971b451ba90a190a94063a960a96497a097b496b1a5a694b0846493b06254a1b971b451ba90a190a940762063a960a9a6976497a097b496b1a5a694b0846493b06254a1b451b9a0ba90a190a940762063a960a9a6976497a097a6946493b06254a1a190a940762063a960a9a097a6946493a94063a9a097a6946493a091b4816390a940b1a56094a174a074a190a097a940a6976497a09764936390a940b087a087a89376926072b781719092709740 4 7 (-95661427252296) box28422_13_gram35 box28422_13_gram36
private theorem box28422_13_gram34_checked : box28422_13_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box28422_13_gram34_run box28422_13_gram34_left_eq box28422_13_gram34_right_eq box28422_13_gram35_checked box28422_13_gram36_checked

def box28422_13_gram32 : Tree 12 := .split 3 0xa97497a49740 0 7 (140980850685605) box28422_13_gram33 box28422_13_gram34
private theorem box28422_13_gram32_checked : box28422_13_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram32_run box28422_13_gram32_left_eq box28422_13_gram32_right_eq box28422_13_gram33_checked box28422_13_gram34_checked

private def box28422_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_13_gram31_right.bind (run row28422Orientation.signs 2 0x70848074))).map Grid.toRows)
private def box28422_13_gram37_run0 : Option (Grid 12) := box28422_13_gram37_run0Rows.map Grid.ofRows
private theorem box28422_13_gram37_run0_eq : (box28422_13_gram31_right.bind (run row28422Orientation.signs 2 0x70848074)) = box28422_13_gram37_run0 := by decide +kernel

private theorem box28422_13_gram37_run : box28422_13_gram31_right.bind (run row28422Orientation.signs 2 0x70848074) = box28422_13_gram37_run0 :=
  box28422_13_gram37_run0_eq

def box28422_13_gram37 : Tree 12 := .close 2 0x70848074
private theorem box28422_13_gram37_checked : box28422_13_gram37.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box28422_13_gram37_run (by decide +kernel)

def box28422_13_gram31 : Tree 12 := .split 2 0x97817190 4 7 (-73001715535640) box28422_13_gram32 box28422_13_gram37
theorem box28422_13_gram31_checked : box28422_13_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box28422_13_gram31_run box28422_13_gram31_left_eq box28422_13_gram31_right_eq box28422_13_gram32_checked box28422_13_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
