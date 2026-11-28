module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

/-! # Gram checks for row 27704 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_13_gram24_run0 : Option (Grid 12) := box27704_13_gram24_run0Rows.map Grid.ofRows
private theorem box27704_13_gram24_run0_eq : (box27704_13_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_13_gram24_run0 := by decide +kernel

private theorem box27704_13_gram24_run : box27704_13_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_13_gram24_run0 :=
  box27704_13_gram24_run0_eq

private def box27704_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram24_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box27704_13_gram24_left : Option (Grid 12) := box27704_13_gram24_leftRows.map Grid.ofRows
private theorem box27704_13_gram24_left_eq : splitChild? row27704Orientation.signs box27704_13_gram24_run0 0 0 2 3 (59646916486862) false = box27704_13_gram24_left := by decide +kernel

private def box27704_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram24_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box27704_13_gram24_right : Option (Grid 12) := box27704_13_gram24_rightRows.map Grid.ofRows
private theorem box27704_13_gram24_right_eq : splitChild? row27704Orientation.signs box27704_13_gram24_run0 0 0 2 3 (59646916486862) true = box27704_13_gram24_right := by decide +kernel

private def box27704_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram24_left.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_13_gram25_run0 : Option (Grid 12) := box27704_13_gram25_run0Rows.map Grid.ofRows
private theorem box27704_13_gram25_run0_eq : (box27704_13_gram24_left.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_13_gram25_run0 := by decide +kernel

private theorem box27704_13_gram25_run : box27704_13_gram24_left.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_13_gram25_run0 :=
  box27704_13_gram25_run0_eq

private def box27704_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram25_run0 0 0 0 8 (98162346027132) false).map Grid.toRows)
private def box27704_13_gram25_left : Option (Grid 12) := box27704_13_gram25_leftRows.map Grid.ofRows
private theorem box27704_13_gram25_left_eq : splitChild? row27704Orientation.signs box27704_13_gram25_run0 0 0 0 8 (98162346027132) false = box27704_13_gram25_left := by decide +kernel

private def box27704_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram25_run0 0 0 0 8 (98162346027132) true).map Grid.toRows)
private def box27704_13_gram25_right : Option (Grid 12) := box27704_13_gram25_rightRows.map Grid.ofRows
private theorem box27704_13_gram25_right_eq : splitChild? row27704Orientation.signs box27704_13_gram25_run0 0 0 0 8 (98162346027132) true = box27704_13_gram25_right := by decide +kernel

private def box27704_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram25_left.bind (run row27704Orientation.signs 12 0x8490b4814081849040818490a28790834081874182308130))).map Grid.toRows)
private def box27704_13_gram26_run0 : Option (Grid 12) := box27704_13_gram26_run0Rows.map Grid.ofRows
private theorem box27704_13_gram26_run0_eq : (box27704_13_gram25_left.bind (run row27704Orientation.signs 12 0x8490b4814081849040818490a28790834081874182308130)) = box27704_13_gram26_run0 := by decide +kernel

private theorem box27704_13_gram26_run : box27704_13_gram25_left.bind (run row27704Orientation.signs 12 0x8490b4814081849040818490a28790834081874182308130) = box27704_13_gram26_run0 :=
  box27704_13_gram26_run0_eq

private def box27704_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram26_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box27704_13_gram26_left : Option (Grid 12) := box27704_13_gram26_leftRows.map Grid.ofRows
private theorem box27704_13_gram26_left_eq : splitChild? row27704Orientation.signs box27704_13_gram26_run0 0 0 2 3 (43664604294595) false = box27704_13_gram26_left := by decide +kernel

private def box27704_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram26_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box27704_13_gram26_right : Option (Grid 12) := box27704_13_gram26_rightRows.map Grid.ofRows
private theorem box27704_13_gram26_right_eq : splitChild? row27704Orientation.signs box27704_13_gram26_run0 0 0 2 3 (43664604294595) true = box27704_13_gram26_right := by decide +kernel

private def box27704_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram26_left.bind (run row27704Orientation.signs 20 0xa1b5ba3254a1a481a381a1b5ba32a381a1b5ba32a381a1b5ba32b132b032a032a287b26382302130))).map Grid.toRows)
private def box27704_13_gram27_run0 : Option (Grid 12) := box27704_13_gram27_run0Rows.map Grid.ofRows
private theorem box27704_13_gram27_run0_eq : (box27704_13_gram26_left.bind (run row27704Orientation.signs 20 0xa1b5ba3254a1a481a381a1b5ba32a381a1b5ba32a381a1b5ba32b132b032a032a287b26382302130)) = box27704_13_gram27_run0 := by decide +kernel

private theorem box27704_13_gram27_run : box27704_13_gram26_left.bind (run row27704Orientation.signs 20 0xa1b5ba3254a1a481a381a1b5ba32a381a1b5ba32a381a1b5ba32b132b032a032a287b26382302130) = box27704_13_gram27_run0 :=
  box27704_13_gram27_run0_eq

private def box27704_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram27_run0 0 0 0 8 (87082582046288) false).map Grid.toRows)
private def box27704_13_gram27_left : Option (Grid 12) := box27704_13_gram27_leftRows.map Grid.ofRows
private theorem box27704_13_gram27_left_eq : splitChild? row27704Orientation.signs box27704_13_gram27_run0 0 0 0 8 (87082582046288) false = box27704_13_gram27_left := by decide +kernel

private def box27704_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram27_run0 0 0 0 8 (87082582046288) true).map Grid.toRows)
private def box27704_13_gram27_right : Option (Grid 12) := box27704_13_gram27_rightRows.map Grid.ofRows
private theorem box27704_13_gram27_right_eq : splitChild? row27704Orientation.signs box27704_13_gram27_run0 0 0 0 8 (87082582046288) true = box27704_13_gram27_right := by decide +kernel

private def box27704_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram27_left.bind (run row27704Orientation.signs 32 0x905495b354b3b493b983b96353b2b3525281b45195418541534154b052b08490b98043809180b9404310b0a850a89083b482ba32a3814281a0814081b4518541849082308130))).map Grid.toRows)
private def box27704_13_gram28_run0 : Option (Grid 12) := box27704_13_gram28_run0Rows.map Grid.ofRows
private theorem box27704_13_gram28_run0_eq : (box27704_13_gram27_left.bind (run row27704Orientation.signs 32 0x905495b354b3b493b983b96353b2b3525281b45195418541534154b052b08490b98043809180b9404310b0a850a89083b482ba32a3814281a0814081b4518541849082308130)) = box27704_13_gram28_run0 := by decide +kernel

private def box27704_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram28_run0.bind (run row27704Orientation.signs 3 0x905495b354b3))).map Grid.toRows)
private def box27704_13_gram28_run32 : Option (Grid 12) := box27704_13_gram28_run32Rows.map Grid.ofRows
private theorem box27704_13_gram28_run32_eq : (box27704_13_gram28_run0.bind (run row27704Orientation.signs 3 0x905495b354b3)) = box27704_13_gram28_run32 := by decide +kernel

private theorem box27704_13_gram28_run : box27704_13_gram27_left.bind (run row27704Orientation.signs 35 0x905495b354b3b493b983b96353b2b3525281b45195418541534154b052b08490b98043809180b9404310b0a850a89083b482ba32a3814281a0814081b4518541849082308130) = box27704_13_gram28_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0x905495b354b3b493b983b96353b2b3525281b45195418541534154b052b08490b98043809180b9404310b0a850a89083b482ba32a3814281a0814081b4518541849082308130 box27704_13_gram28_run0_eq (box27704_13_gram28_run32_eq)

def box27704_13_gram28 : Tree 12 := .close 35 0x905495b354b3b493b983b96353b2b3525281b45195418541534154b052b08490b98043809180b9404310b0a850a89083b482ba32a3814281a0814081b4518541849082308130
private theorem box27704_13_gram28_checked : box27704_13_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram28_run (by decide +kernel)

private def box27704_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram27_right.bind (run row27704Orientation.signs 27 0x52b852a8a28782b552b3528187418541534154b052b084904380b0a850a89083b482ba32a3814281a0814081b4518541849082308130))).map Grid.toRows)
private def box27704_13_gram29_run0 : Option (Grid 12) := box27704_13_gram29_run0Rows.map Grid.ofRows
private theorem box27704_13_gram29_run0_eq : (box27704_13_gram27_right.bind (run row27704Orientation.signs 27 0x52b852a8a28782b552b3528187418541534154b052b084904380b0a850a89083b482ba32a3814281a0814081b4518541849082308130)) = box27704_13_gram29_run0 := by decide +kernel

private theorem box27704_13_gram29_run : box27704_13_gram27_right.bind (run row27704Orientation.signs 27 0x52b852a8a28782b552b3528187418541534154b052b084904380b0a850a89083b482ba32a3814281a0814081b4518541849082308130) = box27704_13_gram29_run0 :=
  box27704_13_gram29_run0_eq

def box27704_13_gram29 : Tree 12 := .close 27 0x52b852a8a28782b552b3528187418541534154b052b084904380b0a850a89083b482ba32a3814281a0814081b4518541849082308130
private theorem box27704_13_gram29_checked : box27704_13_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram29_run (by decide +kernel)

def box27704_13_gram27 : Tree 12 := .split 20 0xa1b5ba3254a1a481a381a1b5ba32a381a1b5ba32a381a1b5ba32b132b032a032a287b26382302130 0 8 (87082582046288) box27704_13_gram28 box27704_13_gram29
private theorem box27704_13_gram27_checked : box27704_13_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram27_run box27704_13_gram27_left_eq box27704_13_gram27_right_eq box27704_13_gram28_checked box27704_13_gram29_checked

private def box27704_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram26_right.bind (run row27704Orientation.signs 27 0xa184a182a47282a1a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_13_gram30_run0 : Option (Grid 12) := box27704_13_gram30_run0Rows.map Grid.ofRows
private theorem box27704_13_gram30_run0_eq : (box27704_13_gram26_right.bind (run row27704Orientation.signs 27 0xa184a182a47282a1a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130)) = box27704_13_gram30_run0 := by decide +kernel

private theorem box27704_13_gram30_run : box27704_13_gram26_right.bind (run row27704Orientation.signs 27 0xa184a182a47282a1a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130) = box27704_13_gram30_run0 :=
  box27704_13_gram30_run0_eq

def box27704_13_gram30 : Tree 12 := .close 27 0xa184a182a47282a1a28142a7a1b5a274a472a481a281ba2142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_13_gram30_checked : box27704_13_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram30_run (by decide +kernel)

def box27704_13_gram26 : Tree 12 := .split 12 0x8490b4814081849040818490a28790834081874182308130 2 3 (43664604294595) box27704_13_gram27 box27704_13_gram30
private theorem box27704_13_gram26_checked : box27704_13_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram26_run box27704_13_gram26_left_eq box27704_13_gram26_right_eq box27704_13_gram27_checked box27704_13_gram30_checked

private def box27704_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram25_right.bind (run row27704Orientation.signs 3 0xa08390838130))).map Grid.toRows)
private def box27704_13_gram31_run0 : Option (Grid 12) := box27704_13_gram31_run0Rows.map Grid.ofRows
private theorem box27704_13_gram31_run0_eq : (box27704_13_gram25_right.bind (run row27704Orientation.signs 3 0xa08390838130)) = box27704_13_gram31_run0 := by decide +kernel

private theorem box27704_13_gram31_run : box27704_13_gram25_right.bind (run row27704Orientation.signs 3 0xa08390838130) = box27704_13_gram31_run0 :=
  box27704_13_gram31_run0_eq

private def box27704_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram31_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box27704_13_gram31_left : Option (Grid 12) := box27704_13_gram31_leftRows.map Grid.ofRows
private theorem box27704_13_gram31_left_eq : splitChild? row27704Orientation.signs box27704_13_gram31_run0 0 0 2 3 (43664604294595) false = box27704_13_gram31_left := by decide +kernel

private def box27704_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram31_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box27704_13_gram31_right : Option (Grid 12) := box27704_13_gram31_rightRows.map Grid.ofRows
private theorem box27704_13_gram31_right_eq : splitChild? row27704Orientation.signs box27704_13_gram31_run0 0 0 2 3 (43664604294595) true = box27704_13_gram31_right := by decide +kernel

private def box27704_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram31_left.bind (run row27704Orientation.signs 10 0xa1b5ba81b132b032b781b2637182b13282302130))).map Grid.toRows)
private def box27704_13_gram32_run0 : Option (Grid 12) := box27704_13_gram32_run0Rows.map Grid.ofRows
private theorem box27704_13_gram32_run0_eq : (box27704_13_gram31_left.bind (run row27704Orientation.signs 10 0xa1b5ba81b132b032b781b2637182b13282302130)) = box27704_13_gram32_run0 := by decide +kernel

private theorem box27704_13_gram32_run : box27704_13_gram31_left.bind (run row27704Orientation.signs 10 0xa1b5ba81b132b032b781b2637182b13282302130) = box27704_13_gram32_run0 :=
  box27704_13_gram32_run0_eq

private def box27704_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram32_run0 0 0 0 8 (109242110007976) false).map Grid.toRows)
private def box27704_13_gram32_left : Option (Grid 12) := box27704_13_gram32_leftRows.map Grid.ofRows
private theorem box27704_13_gram32_left_eq : splitChild? row27704Orientation.signs box27704_13_gram32_run0 0 0 0 8 (109242110007976) false = box27704_13_gram32_left := by decide +kernel

private def box27704_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram32_run0 0 0 0 8 (109242110007976) true).map Grid.toRows)
private def box27704_13_gram32_right : Option (Grid 12) := box27704_13_gram32_rightRows.map Grid.ofRows
private theorem box27704_13_gram32_right_eq : splitChild? row27704Orientation.signs box27704_13_gram32_run0 0 0 0 8 (109242110007976) true = box27704_13_gram32_right := by decide +kernel

private def box27704_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram32_left.bind (run row27704Orientation.signs 32 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a0849050a9b0a842a7a1b571a4ba3254a1a481a3814281a08140818490a2b8a287a1b57094ba32a381408187418490a2b8a287a1b59083b18240818741849082308130))).map Grid.toRows)
private def box27704_13_gram33_run0 : Option (Grid 12) := box27704_13_gram33_run0Rows.map Grid.ofRows
private theorem box27704_13_gram33_run0_eq : (box27704_13_gram32_left.bind (run row27704Orientation.signs 32 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a0849050a9b0a842a7a1b571a4ba3254a1a481a3814281a08140818490a2b8a287a1b57094ba32a381408187418490a2b8a287a1b59083b18240818741849082308130)) = box27704_13_gram33_run0 := by decide +kernel

private def box27704_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram33_run0.bind (run row27704Orientation.signs 27 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a08490))).map Grid.toRows)
private def box27704_13_gram33_run32 : Option (Grid 12) := box27704_13_gram33_run32Rows.map Grid.ofRows
private theorem box27704_13_gram33_run32_eq : (box27704_13_gram33_run0.bind (run row27704Orientation.signs 27 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a08490)) = box27704_13_gram33_run32 := by decide +kernel

private theorem box27704_13_gram33_run : box27704_13_gram32_left.bind (run row27704Orientation.signs 59 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a0849050a9b0a842a7a1b571a4ba3254a1a481a3814281a08140818490a2b8a287a1b57094ba32a381408187418490a2b8a287a1b59083b18240818741849082308130) = box27704_13_gram33_run32 :=
  run_from_eq row27704Orientation.signs 32 27 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a0849050a9b0a842a7a1b571a4ba3254a1a481a3814281a08140818490a2b8a287a1b57094ba32a381408187418490a2b8a287a1b59083b18240818741849082308130 box27704_13_gram33_run0_eq (box27704_13_gram33_run32_eq)

def box27704_13_gram33 : Tree 12 := .close 59 0x42b7b7a5b4a5ba8585b2b732853275325281854154b08490738050a82184708452b3b482738287a1a0814081b451854152b087a0849050a9b0a842a7a1b571a4ba3254a1a481a3814281a08140818490a2b8a287a1b57094ba32a381408187418490a2b8a287a1b59083b18240818741849082308130
private theorem box27704_13_gram33_checked : box27704_13_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram33_run (by decide +kernel)

private def box27704_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram32_right.bind (run row27704Orientation.signs 32 0x8541549050329541952152b352b050a9b0a8ba3254a1a981a481a381a081951050a9a2b8a1b5ba32a380a2b8a287a08187418490a1b5ba81408195318490918092309083b1827182a0914081918082308130))).map Grid.toRows)
private def box27704_13_gram34_run0 : Option (Grid 12) := box27704_13_gram34_run0Rows.map Grid.ofRows
private theorem box27704_13_gram34_run0_eq : (box27704_13_gram32_right.bind (run row27704Orientation.signs 32 0x8541549050329541952152b352b050a9b0a8ba3254a1a981a481a381a081951050a9a2b8a1b5ba32a380a2b8a287a08187418490a1b5ba81408195318490918092309083b1827182a0914081918082308130)) = box27704_13_gram34_run0 := by decide +kernel

private def box27704_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram34_run0.bind (run row27704Orientation.signs 9 0x8541549050329541952152b352b050a9b0a8))).map Grid.toRows)
private def box27704_13_gram34_run32 : Option (Grid 12) := box27704_13_gram34_run32Rows.map Grid.ofRows
private theorem box27704_13_gram34_run32_eq : (box27704_13_gram34_run0.bind (run row27704Orientation.signs 9 0x8541549050329541952152b352b050a9b0a8)) = box27704_13_gram34_run32 := by decide +kernel

private theorem box27704_13_gram34_run : box27704_13_gram32_right.bind (run row27704Orientation.signs 41 0x8541549050329541952152b352b050a9b0a8ba3254a1a981a481a381a081951050a9a2b8a1b5ba32a380a2b8a287a08187418490a1b5ba81408195318490918092309083b1827182a0914081918082308130) = box27704_13_gram34_run32 :=
  run_from_eq row27704Orientation.signs 32 9 0x8541549050329541952152b352b050a9b0a8ba3254a1a981a481a381a081951050a9a2b8a1b5ba32a380a2b8a287a08187418490a1b5ba81408195318490918092309083b1827182a0914081918082308130 box27704_13_gram34_run0_eq (box27704_13_gram34_run32_eq)

private def box27704_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram34_run32 0 0 2 3 (35673448198461) false).map Grid.toRows)
private def box27704_13_gram34_left : Option (Grid 12) := box27704_13_gram34_leftRows.map Grid.ofRows
private theorem box27704_13_gram34_left_eq : splitChild? row27704Orientation.signs box27704_13_gram34_run32 0 0 2 3 (35673448198461) false = box27704_13_gram34_left := by decide +kernel

private def box27704_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram34_run32 0 0 2 3 (35673448198461) true).map Grid.toRows)
private def box27704_13_gram34_right : Option (Grid 12) := box27704_13_gram34_rightRows.map Grid.ofRows
private theorem box27704_13_gram34_right_eq : splitChild? row27704Orientation.signs box27704_13_gram34_run32 0 0 2 3 (35673448198461) true = box27704_13_gram34_right := by decide +kernel

private def box27704_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram34_left.bind (run row27704Orientation.signs 11 0x42a7a2b5ba8552b3b26385b2b3824281823052302130))).map Grid.toRows)
private def box27704_13_gram35_run0 : Option (Grid 12) := box27704_13_gram35_run0Rows.map Grid.ofRows
private theorem box27704_13_gram35_run0_eq : (box27704_13_gram34_left.bind (run row27704Orientation.signs 11 0x42a7a2b5ba8552b3b26385b2b3824281823052302130)) = box27704_13_gram35_run0 := by decide +kernel

private theorem box27704_13_gram35_run : box27704_13_gram34_left.bind (run row27704Orientation.signs 11 0x42a7a2b5ba8552b3b26385b2b3824281823052302130) = box27704_13_gram35_run0 :=
  box27704_13_gram35_run0_eq

def box27704_13_gram35 : Tree 12 := .close 11 0x42a7a2b5ba8552b3b26385b2b3824281823052302130
private theorem box27704_13_gram35_checked : box27704_13_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram35_run (by decide +kernel)

private def box27704_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram34_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130))).map Grid.toRows)
private def box27704_13_gram36_run0 : Option (Grid 12) := box27704_13_gram36_run0Rows.map Grid.ofRows
private theorem box27704_13_gram36_run0_eq : (box27704_13_gram34_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130)) = box27704_13_gram36_run0 := by decide +kernel

private theorem box27704_13_gram36_run : box27704_13_gram34_right.bind (run row27704Orientation.signs 5 0x42a7a281428182302130) = box27704_13_gram36_run0 :=
  box27704_13_gram36_run0_eq

def box27704_13_gram36 : Tree 12 := .close 5 0x42a7a281428182302130
private theorem box27704_13_gram36_checked : box27704_13_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram36_run (by decide +kernel)

def box27704_13_gram34 : Tree 12 := .split 41 0x8541549050329541952152b352b050a9b0a8ba3254a1a981a481a381a081951050a9a2b8a1b5ba32a380a2b8a287a08187418490a1b5ba81408195318490918092309083b1827182a0914081918082308130 2 3 (35673448198461) box27704_13_gram35 box27704_13_gram36
private theorem box27704_13_gram34_checked : box27704_13_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram34_run box27704_13_gram34_left_eq box27704_13_gram34_right_eq box27704_13_gram35_checked box27704_13_gram36_checked

def box27704_13_gram32 : Tree 12 := .split 10 0xa1b5ba81b132b032b781b2637182b13282302130 0 8 (109242110007976) box27704_13_gram33 box27704_13_gram34
private theorem box27704_13_gram32_checked : box27704_13_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram32_run box27704_13_gram32_left_eq box27704_13_gram32_right_eq box27704_13_gram33_checked box27704_13_gram34_checked

private def box27704_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram31_right.bind (run row27704Orientation.signs 24 0x42a882a742a7a274a4728742a2818241842142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130))).map Grid.toRows)
private def box27704_13_gram37_run0 : Option (Grid 12) := box27704_13_gram37_run0Rows.map Grid.ofRows
private theorem box27704_13_gram37_run0_eq : (box27704_13_gram31_right.bind (run row27704Orientation.signs 24 0x42a882a742a7a274a4728742a2818241842142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130)) = box27704_13_gram37_run0 := by decide +kernel

private theorem box27704_13_gram37_run : box27704_13_gram31_right.bind (run row27704Orientation.signs 24 0x42a882a742a7a274a4728742a2818241842142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130) = box27704_13_gram37_run0 :=
  box27704_13_gram37_run0_eq

def box27704_13_gram37 : Tree 12 := .close 24 0x42a882a742a7a274a4728742a2818241842142a7a1b5a274a472ba81a481a281a1b5b132ba81b263b132428182302130
private theorem box27704_13_gram37_checked : box27704_13_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram37_run (by decide +kernel)

def box27704_13_gram31 : Tree 12 := .split 3 0xa08390838130 2 3 (43664604294595) box27704_13_gram32 box27704_13_gram37
private theorem box27704_13_gram31_checked : box27704_13_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram31_run box27704_13_gram31_left_eq box27704_13_gram31_right_eq box27704_13_gram32_checked box27704_13_gram37_checked

def box27704_13_gram25 : Tree 12 := .split 3 0xb132b2632130 0 8 (98162346027132) box27704_13_gram26 box27704_13_gram31
private theorem box27704_13_gram25_checked : box27704_13_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram25_run box27704_13_gram25_left_eq box27704_13_gram25_right_eq box27704_13_gram26_checked box27704_13_gram31_checked

private theorem box27704_13_gram38_run : box27704_13_gram24_right.bind (run row27704Orientation.signs 0 0x0) = box27704_13_gram24_right :=
  run_from_zero row27704Orientation.signs 0 box27704_13_gram24_right

private def box27704_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram24_right 0 0 0 8 (98162346027132) false).map Grid.toRows)
private def box27704_13_gram38_left : Option (Grid 12) := box27704_13_gram38_leftRows.map Grid.ofRows
private theorem box27704_13_gram38_left_eq : splitChild? row27704Orientation.signs box27704_13_gram24_right 0 0 0 8 (98162346027132) false = box27704_13_gram38_left := by decide +kernel

private def box27704_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram24_right 0 0 0 8 (98162346027132) true).map Grid.toRows)
private def box27704_13_gram38_right : Option (Grid 12) := box27704_13_gram38_rightRows.map Grid.ofRows
private theorem box27704_13_gram38_right_eq : splitChild? row27704Orientation.signs box27704_13_gram24_right 0 0 0 8 (98162346027132) true = box27704_13_gram38_right := by decide +kernel

private def box27704_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram38_left.bind (run row27704Orientation.signs 10 0x4081849040818490b29692839083408182308130))).map Grid.toRows)
private def box27704_13_gram39_run0 : Option (Grid 12) := box27704_13_gram39_run0Rows.map Grid.ofRows
private theorem box27704_13_gram39_run0_eq : (box27704_13_gram38_left.bind (run row27704Orientation.signs 10 0x4081849040818490b29692839083408182308130)) = box27704_13_gram39_run0 := by decide +kernel

private theorem box27704_13_gram39_run : box27704_13_gram38_left.bind (run row27704Orientation.signs 10 0x4081849040818490b29692839083408182308130) = box27704_13_gram39_run0 :=
  box27704_13_gram39_run0_eq

private def box27704_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram39_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box27704_13_gram39_left : Option (Grid 12) := box27704_13_gram39_leftRows.map Grid.ofRows
private theorem box27704_13_gram39_left_eq : splitChild? row27704Orientation.signs box27704_13_gram39_run0 0 0 2 3 (75629228679129) false = box27704_13_gram39_left := by decide +kernel

private def box27704_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram39_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box27704_13_gram39_right : Option (Grid 12) := box27704_13_gram39_rightRows.map Grid.ofRows
private theorem box27704_13_gram39_right_eq : splitChild? row27704Orientation.signs box27704_13_gram39_run0 0 0 2 3 (75629228679129) true = box27704_13_gram39_right := by decide +kernel

private def box27704_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram39_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_13_gram40_run0 : Option (Grid 12) := box27704_13_gram40_run0Rows.map Grid.ofRows
private theorem box27704_13_gram40_run0_eq : (box27704_13_gram39_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_13_gram40_run0 := by decide +kernel

private theorem box27704_13_gram40_run : box27704_13_gram39_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_13_gram40_run0 :=
  box27704_13_gram40_run0_eq

private def box27704_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram40_run0 0 0 0 8 (87082582046288) false).map Grid.toRows)
private def box27704_13_gram40_left : Option (Grid 12) := box27704_13_gram40_leftRows.map Grid.ofRows
private theorem box27704_13_gram40_left_eq : splitChild? row27704Orientation.signs box27704_13_gram40_run0 0 0 0 8 (87082582046288) false = box27704_13_gram40_left := by decide +kernel

private def box27704_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram40_run0 0 0 0 8 (87082582046288) true).map Grid.toRows)
private def box27704_13_gram40_right : Option (Grid 12) := box27704_13_gram40_rightRows.map Grid.ofRows
private theorem box27704_13_gram40_right_eq : splitChild? row27704Orientation.signs box27704_13_gram40_run0 0 0 0 8 (87082582046288) true = box27704_13_gram40_right := by decide +kernel

private def box27704_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram40_left.bind (run row27704Orientation.signs 7 0x42a7a481a2814281849082308130))).map Grid.toRows)
private def box27704_13_gram41_run0 : Option (Grid 12) := box27704_13_gram41_run0Rows.map Grid.ofRows
private theorem box27704_13_gram41_run0_eq : (box27704_13_gram40_left.bind (run row27704Orientation.signs 7 0x42a7a481a2814281849082308130)) = box27704_13_gram41_run0 := by decide +kernel

private theorem box27704_13_gram41_run : box27704_13_gram40_left.bind (run row27704Orientation.signs 7 0x42a7a481a2814281849082308130) = box27704_13_gram41_run0 :=
  box27704_13_gram41_run0_eq

def box27704_13_gram41 : Tree 12 := .close 7 0x42a7a481a2814281849082308130
private theorem box27704_13_gram41_checked : box27704_13_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram41_run (by decide +kernel)

private def box27704_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram40_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130))).map Grid.toRows)
private def box27704_13_gram42_run0 : Option (Grid 12) := box27704_13_gram42_run0Rows.map Grid.ofRows
private theorem box27704_13_gram42_run0_eq : (box27704_13_gram40_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130)) = box27704_13_gram42_run0 := by decide +kernel

private theorem box27704_13_gram42_run : box27704_13_gram40_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130) = box27704_13_gram42_run0 :=
  box27704_13_gram42_run0_eq

def box27704_13_gram42 : Tree 12 := .close 6 0x42a7a481a281428182308130
private theorem box27704_13_gram42_checked : box27704_13_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram42_run (by decide +kernel)

def box27704_13_gram40 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (87082582046288) box27704_13_gram41 box27704_13_gram42
private theorem box27704_13_gram40_checked : box27704_13_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram40_run box27704_13_gram40_left_eq box27704_13_gram40_right_eq box27704_13_gram41_checked box27704_13_gram42_checked

private def box27704_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram39_right.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b263b29692832130))).map Grid.toRows)
private def box27704_13_gram43_run0 : Option (Grid 12) := box27704_13_gram43_run0Rows.map Grid.ofRows
private theorem box27704_13_gram43_run0_eq : (box27704_13_gram39_right.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b263b29692832130)) = box27704_13_gram43_run0 := by decide +kernel

private theorem box27704_13_gram43_run : box27704_13_gram39_right.bind (run row27704Orientation.signs 7 0xa1b5ba81b132b263b29692832130) = box27704_13_gram43_run0 :=
  box27704_13_gram43_run0_eq

private def box27704_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram43_run0 0 0 0 8 (87082582046288) false).map Grid.toRows)
private def box27704_13_gram43_left : Option (Grid 12) := box27704_13_gram43_leftRows.map Grid.ofRows
private theorem box27704_13_gram43_left_eq : splitChild? row27704Orientation.signs box27704_13_gram43_run0 0 0 0 8 (87082582046288) false = box27704_13_gram43_left := by decide +kernel

private def box27704_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram43_run0 0 0 0 8 (87082582046288) true).map Grid.toRows)
private def box27704_13_gram43_right : Option (Grid 12) := box27704_13_gram43_rightRows.map Grid.ofRows
private theorem box27704_13_gram43_right_eq : splitChild? row27704Orientation.signs box27704_13_gram43_run0 0 0 0 8 (87082582046288) true = box27704_13_gram43_right := by decide +kernel

private def box27704_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram43_left.bind (run row27704Orientation.signs 32 0xa472a281a490a1b5a274a182a082ba32a490a274a382a082a4904280a274a0824081a4908490a4804280a27442814081a4908490a4809083a08140818490218082308130))).map Grid.toRows)
private def box27704_13_gram44_run0 : Option (Grid 12) := box27704_13_gram44_run0Rows.map Grid.ofRows
private theorem box27704_13_gram44_run0_eq : (box27704_13_gram43_left.bind (run row27704Orientation.signs 32 0xa472a281a490a1b5a274a182a082ba32a490a274a382a082a4904280a274a0824081a4908490a4804280a27442814081a4908490a4809083a08140818490218082308130)) = box27704_13_gram44_run0 := by decide +kernel

private def box27704_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram44_run0.bind (run row27704Orientation.signs 2 0xa472a281))).map Grid.toRows)
private def box27704_13_gram44_run32 : Option (Grid 12) := box27704_13_gram44_run32Rows.map Grid.ofRows
private theorem box27704_13_gram44_run32_eq : (box27704_13_gram44_run0.bind (run row27704Orientation.signs 2 0xa472a281)) = box27704_13_gram44_run32 := by decide +kernel

private theorem box27704_13_gram44_run : box27704_13_gram43_left.bind (run row27704Orientation.signs 34 0xa472a281a490a1b5a274a182a082ba32a490a274a382a082a4904280a274a0824081a4908490a4804280a27442814081a4908490a4809083a08140818490218082308130) = box27704_13_gram44_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0xa472a281a490a1b5a274a182a082ba32a490a274a382a082a4904280a274a0824081a4908490a4804280a27442814081a4908490a4809083a08140818490218082308130 box27704_13_gram44_run0_eq (box27704_13_gram44_run32_eq)

def box27704_13_gram44 : Tree 12 := .close 34 0xa472a281a490a1b5a274a182a082ba32a490a274a382a082a4904280a274a0824081a4908490a4804280a27442814081a4908490a4809083a08140818490218082308130
private theorem box27704_13_gram44_checked : box27704_13_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram44_run (by decide +kernel)

private def box27704_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram43_right.bind (run row27704Orientation.signs 32 0xb2a3ba53a382ba32a290a297a097a274a382a082a49042809740a274a082a4908490a2747092a08242814081a4908490a4809740a274709270824081a49084909283a083908397424281a0814081849082308130))).map Grid.toRows)
private def box27704_13_gram45_run0 : Option (Grid 12) := box27704_13_gram45_run0Rows.map Grid.ofRows
private theorem box27704_13_gram45_run0_eq : (box27704_13_gram43_right.bind (run row27704Orientation.signs 32 0xb2a3ba53a382ba32a290a297a097a274a382a082a49042809740a274a082a4908490a2747092a08242814081a4908490a4809740a274709270824081a49084909283a083908397424281a0814081849082308130)) = box27704_13_gram45_run0 := by decide +kernel

private def box27704_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram45_run0.bind (run row27704Orientation.signs 10 0xb2a3ba53a382ba32a290a297a097a274a382a082))).map Grid.toRows)
private def box27704_13_gram45_run32 : Option (Grid 12) := box27704_13_gram45_run32Rows.map Grid.ofRows
private theorem box27704_13_gram45_run32_eq : (box27704_13_gram45_run0.bind (run row27704Orientation.signs 10 0xb2a3ba53a382ba32a290a297a097a274a382a082)) = box27704_13_gram45_run32 := by decide +kernel

private theorem box27704_13_gram45_run : box27704_13_gram43_right.bind (run row27704Orientation.signs 42 0xb2a3ba53a382ba32a290a297a097a274a382a082a49042809740a274a082a4908490a2747092a08242814081a4908490a4809740a274709270824081a49084909283a083908397424281a0814081849082308130) = box27704_13_gram45_run32 :=
  run_from_eq row27704Orientation.signs 32 10 0xb2a3ba53a382ba32a290a297a097a274a382a082a49042809740a274a082a4908490a2747092a08242814081a4908490a4809740a274709270824081a49084909283a083908397424281a0814081849082308130 box27704_13_gram45_run0_eq (box27704_13_gram45_run32_eq)

def box27704_13_gram45 : Tree 12 := .close 42 0xb2a3ba53a382ba32a290a297a097a274a382a082a49042809740a274a082a4908490a2747092a08242814081a4908490a4809740a274709270824081a49084909283a083908397424281a0814081849082308130
private theorem box27704_13_gram45_checked : box27704_13_gram45.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram45_run (by decide +kernel)

def box27704_13_gram43 : Tree 12 := .split 7 0xa1b5ba81b132b263b29692832130 0 8 (87082582046288) box27704_13_gram44 box27704_13_gram45
private theorem box27704_13_gram43_checked : box27704_13_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram43_run box27704_13_gram43_left_eq box27704_13_gram43_right_eq box27704_13_gram44_checked box27704_13_gram45_checked

def box27704_13_gram39 : Tree 12 := .split 10 0x4081849040818490b29692839083408182308130 2 3 (75629228679129) box27704_13_gram40 box27704_13_gram43
private theorem box27704_13_gram39_checked : box27704_13_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram39_run box27704_13_gram39_left_eq box27704_13_gram39_right_eq box27704_13_gram40_checked box27704_13_gram43_checked

private def box27704_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram38_right.bind (run row27704Orientation.signs 7 0x61949180b283a083908382308130))).map Grid.toRows)
private def box27704_13_gram46_run0 : Option (Grid 12) := box27704_13_gram46_run0Rows.map Grid.ofRows
private theorem box27704_13_gram46_run0_eq : (box27704_13_gram38_right.bind (run row27704Orientation.signs 7 0x61949180b283a083908382308130)) = box27704_13_gram46_run0 := by decide +kernel

private theorem box27704_13_gram46_run : box27704_13_gram38_right.bind (run row27704Orientation.signs 7 0x61949180b283a083908382308130) = box27704_13_gram46_run0 :=
  box27704_13_gram46_run0_eq

private def box27704_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram46_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box27704_13_gram46_left : Option (Grid 12) := box27704_13_gram46_leftRows.map Grid.ofRows
private theorem box27704_13_gram46_left_eq : splitChild? row27704Orientation.signs box27704_13_gram46_run0 0 0 2 3 (75629228679129) false = box27704_13_gram46_left := by decide +kernel

private def box27704_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram46_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box27704_13_gram46_right : Option (Grid 12) := box27704_13_gram46_rightRows.map Grid.ofRows
private theorem box27704_13_gram46_right_eq : splitChild? row27704Orientation.signs box27704_13_gram46_run0 0 0 2 3 (75629228679129) true = box27704_13_gram46_right := by decide +kernel

private def box27704_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram46_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_13_gram47_run0 : Option (Grid 12) := box27704_13_gram47_run0Rows.map Grid.ofRows
private theorem box27704_13_gram47_run0_eq : (box27704_13_gram46_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_13_gram47_run0 := by decide +kernel

private theorem box27704_13_gram47_run : box27704_13_gram46_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_13_gram47_run0 :=
  box27704_13_gram47_run0_eq

private def box27704_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram47_run0 0 0 0 8 (109242110007976) false).map Grid.toRows)
private def box27704_13_gram47_left : Option (Grid 12) := box27704_13_gram47_leftRows.map Grid.ofRows
private theorem box27704_13_gram47_left_eq : splitChild? row27704Orientation.signs box27704_13_gram47_run0 0 0 0 8 (109242110007976) false = box27704_13_gram47_left := by decide +kernel

private def box27704_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram47_run0 0 0 0 8 (109242110007976) true).map Grid.toRows)
private def box27704_13_gram47_right : Option (Grid 12) := box27704_13_gram47_rightRows.map Grid.ofRows
private theorem box27704_13_gram47_right_eq : splitChild? row27704Orientation.signs box27704_13_gram47_run0 0 0 0 8 (109242110007976) true = box27704_13_gram47_right := by decide +kernel

private def box27704_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram47_left.bind (run row27704Orientation.signs 12 0x92809240824042a79283a481a28142814081849082308130))).map Grid.toRows)
private def box27704_13_gram48_run0 : Option (Grid 12) := box27704_13_gram48_run0Rows.map Grid.ofRows
private theorem box27704_13_gram48_run0_eq : (box27704_13_gram47_left.bind (run row27704Orientation.signs 12 0x92809240824042a79283a481a28142814081849082308130)) = box27704_13_gram48_run0 := by decide +kernel

private theorem box27704_13_gram48_run : box27704_13_gram47_left.bind (run row27704Orientation.signs 12 0x92809240824042a79283a481a28142814081849082308130) = box27704_13_gram48_run0 :=
  box27704_13_gram48_run0_eq

def box27704_13_gram48 : Tree 12 := .close 12 0x92809240824042a79283a481a28142814081849082308130
private theorem box27704_13_gram48_checked : box27704_13_gram48.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram48_run (by decide +kernel)

private def box27704_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram47_right.bind (run row27704Orientation.signs 14 0xa274a482a472a281824042a7a274a472a481a2814281408182308130))).map Grid.toRows)
private def box27704_13_gram49_run0 : Option (Grid 12) := box27704_13_gram49_run0Rows.map Grid.ofRows
private theorem box27704_13_gram49_run0_eq : (box27704_13_gram47_right.bind (run row27704Orientation.signs 14 0xa274a482a472a281824042a7a274a472a481a2814281408182308130)) = box27704_13_gram49_run0 := by decide +kernel

private theorem box27704_13_gram49_run : box27704_13_gram47_right.bind (run row27704Orientation.signs 14 0xa274a482a472a281824042a7a274a472a481a2814281408182308130) = box27704_13_gram49_run0 :=
  box27704_13_gram49_run0_eq

def box27704_13_gram49 : Tree 12 := .close 14 0xa274a482a472a281824042a7a274a472a481a2814281408182308130
private theorem box27704_13_gram49_checked : box27704_13_gram49.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram49_run (by decide +kernel)

def box27704_13_gram47 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (109242110007976) box27704_13_gram48 box27704_13_gram49
private theorem box27704_13_gram47_checked : box27704_13_gram47.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram47_run box27704_13_gram47_left_eq box27704_13_gram47_right_eq box27704_13_gram48_checked box27704_13_gram49_checked

private def box27704_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram46_right.bind (run row27704Orientation.signs 9 0x6132619464818621b263a082613282302130))).map Grid.toRows)
private def box27704_13_gram50_run0 : Option (Grid 12) := box27704_13_gram50_run0Rows.map Grid.ofRows
private theorem box27704_13_gram50_run0_eq : (box27704_13_gram46_right.bind (run row27704Orientation.signs 9 0x6132619464818621b263a082613282302130)) = box27704_13_gram50_run0 := by decide +kernel

private theorem box27704_13_gram50_run : box27704_13_gram46_right.bind (run row27704Orientation.signs 9 0x6132619464818621b263a082613282302130) = box27704_13_gram50_run0 :=
  box27704_13_gram50_run0_eq

private def box27704_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram50_run0 0 0 0 8 (109242110007976) false).map Grid.toRows)
private def box27704_13_gram50_left : Option (Grid 12) := box27704_13_gram50_leftRows.map Grid.ofRows
private theorem box27704_13_gram50_left_eq : splitChild? row27704Orientation.signs box27704_13_gram50_run0 0 0 0 8 (109242110007976) false = box27704_13_gram50_left := by decide +kernel

private def box27704_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram50_run0 0 0 0 8 (109242110007976) true).map Grid.toRows)
private def box27704_13_gram50_right : Option (Grid 12) := box27704_13_gram50_rightRows.map Grid.ofRows
private theorem box27704_13_gram50_right_eq : splitChild? row27704Orientation.signs box27704_13_gram50_run0 0 0 0 8 (109242110007976) true = box27704_13_gram50_right := by decide +kernel

private def box27704_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram50_left.bind (run row27704Orientation.signs 32 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740a2747092a08242814081a49084909740b198a274709242814081a490849091809740b98692839083a08270829742428140818741923186218490a28082308130))).map Grid.toRows)
private def box27704_13_gram51_run0 : Option (Grid 12) := box27704_13_gram51_run0Rows.map Grid.ofRows
private theorem box27704_13_gram51_run0_eq : (box27704_13_gram50_left.bind (run row27704Orientation.signs 32 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740a2747092a08242814081a49084909740b198a274709242814081a490849091809740b98692839083a08270829742428140818741923186218490a28082308130)) = box27704_13_gram51_run0 := by decide +kernel

private def box27704_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram51_run0.bind (run row27704Orientation.signs 24 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740))).map Grid.toRows)
private def box27704_13_gram51_run32 : Option (Grid 12) := box27704_13_gram51_run32Rows.map Grid.ofRows
private theorem box27704_13_gram51_run32_eq : (box27704_13_gram51_run0.bind (run row27704Orientation.signs 24 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740)) = box27704_13_gram51_run32 := by decide +kernel

private theorem box27704_13_gram51_run : box27704_13_gram50_left.bind (run row27704Orientation.signs 56 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740a2747092a08242814081a49084909740b198a274709242814081a490849091809740b98692839083a08270829742428140818741923186218490a28082308130) = box27704_13_gram51_run32 :=
  run_from_eq row27704Orientation.signs 32 24 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740a2747092a08242814081a49084909740b198a274709242814081a490849091809740b98692839083a08270829742428140818741923186218490a28082308130 box27704_13_gram51_run0_eq (box27704_13_gram51_run32_eq)

def box27704_13_gram51 : Tree 12 := .close 56 0xba32ba51a190a380a297a097a1b5b1a5a274a182a082ba81a490a970974070a9a2747092a182a0824081a49084909740a2747092a08242814081a49084909740b198a274709242814081a490849091809740b98692839083a08270829742428140818741923186218490a28082308130
private theorem box27704_13_gram51_checked : box27704_13_gram51.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram51_run (by decide +kernel)

private def box27704_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram50_right.bind (run row27704Orientation.signs 31 0xa284a274a472a28142a7a1b5a274a472ba81a281a490b198a1b5a182a082ba81428140818490a2809180b198a0839083b982a182a2809280918082308130))).map Grid.toRows)
private def box27704_13_gram52_run0 : Option (Grid 12) := box27704_13_gram52_run0Rows.map Grid.ofRows
private theorem box27704_13_gram52_run0_eq : (box27704_13_gram50_right.bind (run row27704Orientation.signs 31 0xa284a274a472a28142a7a1b5a274a472ba81a281a490b198a1b5a182a082ba81428140818490a2809180b198a0839083b982a182a2809280918082308130)) = box27704_13_gram52_run0 := by decide +kernel

private theorem box27704_13_gram52_run : box27704_13_gram50_right.bind (run row27704Orientation.signs 31 0xa284a274a472a28142a7a1b5a274a472ba81a281a490b198a1b5a182a082ba81428140818490a2809180b198a0839083b982a182a2809280918082308130) = box27704_13_gram52_run0 :=
  box27704_13_gram52_run0_eq

def box27704_13_gram52 : Tree 12 := .close 31 0xa284a274a472a28142a7a1b5a274a472ba81a281a490b198a1b5a182a082ba81428140818490a2809180b198a0839083b982a182a2809280918082308130
private theorem box27704_13_gram52_checked : box27704_13_gram52.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram52_run (by decide +kernel)

def box27704_13_gram50 : Tree 12 := .split 9 0x6132619464818621b263a082613282302130 0 8 (109242110007976) box27704_13_gram51 box27704_13_gram52
private theorem box27704_13_gram50_checked : box27704_13_gram50.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram50_run box27704_13_gram50_left_eq box27704_13_gram50_right_eq box27704_13_gram51_checked box27704_13_gram52_checked

def box27704_13_gram46 : Tree 12 := .split 7 0x61949180b283a083908382308130 2 3 (75629228679129) box27704_13_gram47 box27704_13_gram50
private theorem box27704_13_gram46_checked : box27704_13_gram46.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram46_run box27704_13_gram46_left_eq box27704_13_gram46_right_eq box27704_13_gram47_checked box27704_13_gram50_checked

def box27704_13_gram38 : Tree 12 := .split 0 0x0 0 8 (98162346027132) box27704_13_gram39 box27704_13_gram46
private theorem box27704_13_gram38_checked : box27704_13_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram38_run box27704_13_gram38_left_eq box27704_13_gram38_right_eq box27704_13_gram39_checked box27704_13_gram46_checked

def box27704_13_gram24 : Tree 12 := .split 1 0xa083 2 3 (59646916486862) box27704_13_gram25 box27704_13_gram38
theorem box27704_13_gram24_checked : box27704_13_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram24_run box27704_13_gram24_left_eq box27704_13_gram24_right_eq box27704_13_gram25_checked box27704_13_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
