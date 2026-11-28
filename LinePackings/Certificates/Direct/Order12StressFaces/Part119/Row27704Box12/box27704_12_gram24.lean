module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box12.Bounds

/-! # Gram checks for row 27704 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
private def box27704_12_gram24_run0 : Option (Grid 12) := box27704_12_gram24_run0Rows.map Grid.ofRows
private theorem box27704_12_gram24_run0_eq : (box27704_12_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_12_gram24_run0 := by decide +kernel

private theorem box27704_12_gram24_run : box27704_12_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_12_gram24_run0 :=
  box27704_12_gram24_run0_eq

private def box27704_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram24_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box27704_12_gram24_left : Option (Grid 12) := box27704_12_gram24_leftRows.map Grid.ofRows
private theorem box27704_12_gram24_left_eq : splitChild? row27704Orientation.signs box27704_12_gram24_run0 0 0 2 3 (58688933198765) false = box27704_12_gram24_left := by decide +kernel

private def box27704_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram24_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box27704_12_gram24_right : Option (Grid 12) := box27704_12_gram24_rightRows.map Grid.ofRows
private theorem box27704_12_gram24_right_eq : splitChild? row27704Orientation.signs box27704_12_gram24_run0 0 0 2 3 (58688933198765) true = box27704_12_gram24_right := by decide +kernel

private def box27704_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram24_left.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_12_gram25_run0 : Option (Grid 12) := box27704_12_gram25_run0Rows.map Grid.ofRows
private theorem box27704_12_gram25_run0_eq : (box27704_12_gram24_left.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_12_gram25_run0 := by decide +kernel

private theorem box27704_12_gram25_run : box27704_12_gram24_left.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_12_gram25_run0 :=
  box27704_12_gram25_run0_eq

private def box27704_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram25_run0 0 0 0 8 (97379342164345) false).map Grid.toRows)
private def box27704_12_gram25_left : Option (Grid 12) := box27704_12_gram25_leftRows.map Grid.ofRows
private theorem box27704_12_gram25_left_eq : splitChild? row27704Orientation.signs box27704_12_gram25_run0 0 0 0 8 (97379342164345) false = box27704_12_gram25_left := by decide +kernel

private def box27704_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram25_run0 0 0 0 8 (97379342164345) true).map Grid.toRows)
private def box27704_12_gram25_right : Option (Grid 12) := box27704_12_gram25_rightRows.map Grid.ofRows
private theorem box27704_12_gram25_right_eq : splitChild? row27704Orientation.signs box27704_12_gram25_run0 0 0 0 8 (97379342164345) true = box27704_12_gram25_right := by decide +kernel

private def box27704_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram25_left.bind (run row27704Orientation.signs 14 0xb4818490438043104081849040818490408184909083408187418130))).map Grid.toRows)
private def box27704_12_gram26_run0 : Option (Grid 12) := box27704_12_gram26_run0Rows.map Grid.ofRows
private theorem box27704_12_gram26_run0_eq : (box27704_12_gram25_left.bind (run row27704Orientation.signs 14 0xb4818490438043104081849040818490408184909083408187418130)) = box27704_12_gram26_run0 := by decide +kernel

private theorem box27704_12_gram26_run : box27704_12_gram25_left.bind (run row27704Orientation.signs 14 0xb4818490438043104081849040818490408184909083408187418130) = box27704_12_gram26_run0 :=
  box27704_12_gram26_run0_eq

private def box27704_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram26_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box27704_12_gram26_left : Option (Grid 12) := box27704_12_gram26_leftRows.map Grid.ofRows
private theorem box27704_12_gram26_left_eq : splitChild? row27704Orientation.signs box27704_12_gram26_run0 0 0 2 3 (42638547341611) false = box27704_12_gram26_left := by decide +kernel

private def box27704_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram26_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box27704_12_gram26_right : Option (Grid 12) := box27704_12_gram26_rightRows.map Grid.ofRows
private theorem box27704_12_gram26_right_eq : splitChild? row27704Orientation.signs box27704_12_gram26_run0 0 0 2 3 (42638547341611) true = box27704_12_gram26_right := by decide +kernel

private def box27704_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram26_left.bind (run row27704Orientation.signs 32 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084b482ba3254a1a481a381b4518541a380a2b842a7a1b5ba3254a1a481a381a081a2b8a1b5ba32a381a1b5ba32b132b032a032a381a287a1b5b263b13282302130))).map Grid.toRows)
private def box27704_12_gram27_run0 : Option (Grid 12) := box27704_12_gram27_run0Rows.map Grid.ofRows
private theorem box27704_12_gram27_run0_eq : (box27704_12_gram26_left.bind (run row27704Orientation.signs 32 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084b482ba3254a1a481a381b4518541a380a2b842a7a1b5ba3254a1a481a381a081a2b8a1b5ba32a381a1b5ba32b132b032a032a381a287a1b5b263b13282302130)) = box27704_12_gram27_run0 := by decide +kernel

private def box27704_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram27_run0.bind (run row27704Orientation.signs 32 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084))).map Grid.toRows)
private def box27704_12_gram27_run32 : Option (Grid 12) := box27704_12_gram27_run32Rows.map Grid.ofRows
private theorem box27704_12_gram27_run32_eq : (box27704_12_gram27_run0.bind (run row27704Orientation.signs 32 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084)) = box27704_12_gram27_run32 := by decide +kernel

private theorem box27704_12_gram27_run : box27704_12_gram26_left.bind (run row27704Orientation.signs 64 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084b482ba3254a1a481a381b4518541a380a2b842a7a1b5ba3254a1a481a381a081a2b8a1b5ba32a381a1b5ba32b132b032a032a381a287a1b5b263b13282302130) = box27704_12_gram27_run32 :=
  run_from_eq row27704Orientation.signs 32 32 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084b482ba3254a1a481a381b4518541a380a2b842a7a1b5ba3254a1a481a381a081a2b8a1b5ba32a381a1b5ba32b132b032a032a381a287a1b5b263b13282302130 box27704_12_gram27_run0_eq (box27704_12_gram27_run32_eq)

def box27704_12_gram27 : Tree 12 := .close 64 0x40b550b4b054b482503252818541534154b0b45042a782b5b084b48250325281b45185418521a2b842a782b552b354a1a4815281854152b0a2b850a8a1b5b084b482ba3254a1a481a381b4518541a380a2b842a7a1b5ba3254a1a481a381a081a2b8a1b5ba32a381a1b5ba32b132b032a032a381a287a1b5b263b13282302130
private theorem box27704_12_gram27_checked : box27704_12_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram27_run (by decide +kernel)

private def box27704_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram26_right.bind (run row27704Orientation.signs 10 0x8421824042a7a481a281a1b5ba81b13282302130))).map Grid.toRows)
private def box27704_12_gram28_run0 : Option (Grid 12) := box27704_12_gram28_run0Rows.map Grid.ofRows
private theorem box27704_12_gram28_run0_eq : (box27704_12_gram26_right.bind (run row27704Orientation.signs 10 0x8421824042a7a481a281a1b5ba81b13282302130)) = box27704_12_gram28_run0 := by decide +kernel

private theorem box27704_12_gram28_run : box27704_12_gram26_right.bind (run row27704Orientation.signs 10 0x8421824042a7a481a281a1b5ba81b13282302130) = box27704_12_gram28_run0 :=
  box27704_12_gram28_run0_eq

def box27704_12_gram28 : Tree 12 := .close 10 0x8421824042a7a481a281a1b5ba81b13282302130
private theorem box27704_12_gram28_checked : box27704_12_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram28_run (by decide +kernel)

def box27704_12_gram26 : Tree 12 := .split 14 0xb4818490438043104081849040818490408184909083408187418130 2 3 (42638547341611) box27704_12_gram27 box27704_12_gram28
private theorem box27704_12_gram26_checked : box27704_12_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram26_run box27704_12_gram26_left_eq box27704_12_gram26_right_eq box27704_12_gram27_checked box27704_12_gram28_checked

private def box27704_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram25_right.bind (run row27704Orientation.signs 3 0x918090838130))).map Grid.toRows)
private def box27704_12_gram29_run0 : Option (Grid 12) := box27704_12_gram29_run0Rows.map Grid.ofRows
private theorem box27704_12_gram29_run0_eq : (box27704_12_gram25_right.bind (run row27704Orientation.signs 3 0x918090838130)) = box27704_12_gram29_run0 := by decide +kernel

private theorem box27704_12_gram29_run : box27704_12_gram25_right.bind (run row27704Orientation.signs 3 0x918090838130) = box27704_12_gram29_run0 :=
  box27704_12_gram29_run0_eq

private def box27704_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram29_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box27704_12_gram29_left : Option (Grid 12) := box27704_12_gram29_leftRows.map Grid.ofRows
private theorem box27704_12_gram29_left_eq : splitChild? row27704Orientation.signs box27704_12_gram29_run0 0 0 2 3 (42638547341611) false = box27704_12_gram29_left := by decide +kernel

private def box27704_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram29_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box27704_12_gram29_right : Option (Grid 12) := box27704_12_gram29_rightRows.map Grid.ofRows
private theorem box27704_12_gram29_right_eq : splitChild? row27704Orientation.signs box27704_12_gram29_run0 0 0 2 3 (42638547341611) true = box27704_12_gram29_right := by decide +kernel

private def box27704_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram29_left.bind (run row27704Orientation.signs 9 0xa091a1b5ba81b132b032b481b26352302130))).map Grid.toRows)
private def box27704_12_gram30_run0 : Option (Grid 12) := box27704_12_gram30_run0Rows.map Grid.ofRows
private theorem box27704_12_gram30_run0_eq : (box27704_12_gram29_left.bind (run row27704Orientation.signs 9 0xa091a1b5ba81b132b032b481b26352302130)) = box27704_12_gram30_run0 := by decide +kernel

private theorem box27704_12_gram30_run : box27704_12_gram29_left.bind (run row27704Orientation.signs 9 0xa091a1b5ba81b132b032b481b26352302130) = box27704_12_gram30_run0 :=
  box27704_12_gram30_run0_eq

private def box27704_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram30_run0 0 0 0 8 (108500462940774) false).map Grid.toRows)
private def box27704_12_gram30_left : Option (Grid 12) := box27704_12_gram30_leftRows.map Grid.ofRows
private theorem box27704_12_gram30_left_eq : splitChild? row27704Orientation.signs box27704_12_gram30_run0 0 0 0 8 (108500462940774) false = box27704_12_gram30_left := by decide +kernel

private def box27704_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram30_run0 0 0 0 8 (108500462940774) true).map Grid.toRows)
private def box27704_12_gram30_right : Option (Grid 12) := box27704_12_gram30_rightRows.map Grid.ofRows
private theorem box27704_12_gram30_right_eq : splitChild? row27704Orientation.signs box27704_12_gram30_run0 0 0 0 8 (108500462940774) true = box27704_12_gram30_right := by decide +kernel

private def box27704_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram30_left.bind (run row27704Orientation.signs 32 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0849043808240431050a9b0a842a754a1a4814281a08140818490a2b8a1b570949784ba3240818490a380a2b8a2879083b18271827082a0814081874182308130))).map Grid.toRows)
private def box27704_12_gram31_run0 : Option (Grid 12) := box27704_12_gram31_run0Rows.map Grid.ofRows
private theorem box27704_12_gram31_run0_eq : (box27704_12_gram30_left.bind (run row27704Orientation.signs 32 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0849043808240431050a9b0a842a754a1a4814281a08140818490a2b8a1b570949784ba3240818490a380a2b8a2879083b18271827082a0814081874182308130)) = box27704_12_gram31_run0 := by decide +kernel

private def box27704_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram31_run0.bind (run row27704Orientation.signs 13 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0))).map Grid.toRows)
private def box27704_12_gram31_run32 : Option (Grid 12) := box27704_12_gram31_run32Rows.map Grid.ofRows
private theorem box27704_12_gram31_run32_eq : (box27704_12_gram31_run0.bind (run row27704Orientation.signs 13 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0)) = box27704_12_gram31_run32 := by decide +kernel

private theorem box27704_12_gram31_run : box27704_12_gram30_left.bind (run row27704Orientation.signs 45 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0849043808240431050a9b0a842a754a1a4814281a08140818490a2b8a1b570949784ba3240818490a380a2b8a2879083b18271827082a0814081874182308130) = box27704_12_gram31_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0849043808240431050a9b0a842a754a1a4814281a08140818490a2b8a1b570949784ba3240818490a380a2b8a2879083b18271827082a0814081874182308130 box27704_12_gram31_run0_eq (box27704_12_gram31_run32_eq)

def box27704_12_gram31 : Tree 12 := .close 45 0x52b852a8a28782b552b3b263b38287a152818541534152b087a0849043808240431050a9b0a842a754a1a4814281a08140818490a2b8a1b570949784ba3240818490a380a2b8a2879083b18271827082a0814081874182308130
private theorem box27704_12_gram31_checked : box27704_12_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram31_run (by decide +kernel)

private def box27704_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram30_right.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a081408187418490a380a2b8a287a1b5b784b482ba324281a0814081874195318490a38091809230a2b8a287a1b590837382b18271827082a08140818741849082308130))).map Grid.toRows)
private def box27704_12_gram32_run0 : Option (Grid 12) := box27704_12_gram32_run0Rows.map Grid.ofRows
private theorem box27704_12_gram32_run0_eq : (box27704_12_gram30_right.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a081408187418490a380a2b8a287a1b5b784b482ba324281a0814081874195318490a38091809230a2b8a287a1b590837382b18271827082a08140818741849082308130)) = box27704_12_gram32_run0 := by decide +kernel

private def box27704_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram32_run0.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a0814081))).map Grid.toRows)
private def box27704_12_gram32_run32 : Option (Grid 12) := box27704_12_gram32_run32Rows.map Grid.ofRows
private theorem box27704_12_gram32_run32_eq : (box27704_12_gram32_run0.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a0814081)) = box27704_12_gram32_run32 := by decide +kernel

private def box27704_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram32_run32.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba32))).map Grid.toRows)
private def box27704_12_gram32_run64 : Option (Grid 12) := box27704_12_gram32_run64Rows.map Grid.ofRows
private theorem box27704_12_gram32_run64_eq : (box27704_12_gram32_run32.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba32)) = box27704_12_gram32_run64 := by decide +kernel

private def box27704_12_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram32_run64.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382))).map Grid.toRows)
private def box27704_12_gram32_run96 : Option (Grid 12) := box27704_12_gram32_run96Rows.map Grid.ofRows
private theorem box27704_12_gram32_run96_eq : (box27704_12_gram32_run64.bind (run row27704Orientation.signs 32 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382)) = box27704_12_gram32_run96 := by decide +kernel

private def box27704_12_gram32_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram32_run96.bind (run row27704Orientation.signs 4 0xb05450b354b2b482))).map Grid.toRows)
private def box27704_12_gram32_run128 : Option (Grid 12) := box27704_12_gram32_run128Rows.map Grid.ofRows
private theorem box27704_12_gram32_run128_eq : (box27704_12_gram32_run96.bind (run row27704Orientation.signs 4 0xb05450b354b2b482)) = box27704_12_gram32_run128 := by decide +kernel

private theorem box27704_12_gram32_run : box27704_12_gram30_right.bind (run row27704Orientation.signs 132 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a081408187418490a380a2b8a287a1b5b784b482ba324281a0814081874195318490a38091809230a2b8a287a1b590837382b18271827082a08140818741849082308130) = box27704_12_gram32_run128 :=
  run_from_eq row27704Orientation.signs 32 100 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a081408187418490a380a2b8a287a1b5b784b482ba324281a0814081874195318490a38091809230a2b8a287a1b590837382b18271827082a08140818741849082308130 box27704_12_gram32_run0_eq (run_from_eq row27704Orientation.signs 32 68 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a0814081 box27704_12_gram32_run32_eq (run_from_eq row27704Orientation.signs 32 36 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba32 box27704_12_gram32_run64_eq (run_from_eq row27704Orientation.signs 32 4 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382 box27704_12_gram32_run96_eq (box27704_12_gram32_run128_eq))))

def box27704_12_gram32 : Tree 12 := .close 132 0xb05450b354b2b482b382b07242817081827142b752a7a2872187b7a582b471848274b263b782b482b38271827082ba32753287a175a17381a28142a7a1b5718452b3b263b3827382b182ba3287a1a481a381a28187a08490a380b4508250b098a1b571a4ba32b732a481a381a081854154b0a490a380b950b450954073205410a2b8a1b5b482ba325032a381a0814081b4519521a380a2b8b0a842a7a287a1b57094978452b3ba3254a1a481a381a081874152b08490a38050a9a2b8b0a8a287a1b5ba32a081408187418490a380a2b8a287a1b5b784b482ba324281a0814081874195318490a38091809230a2b8a287a1b590837382b18271827082a08140818741849082308130
private theorem box27704_12_gram32_checked : box27704_12_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram32_run (by decide +kernel)

def box27704_12_gram30 : Tree 12 := .split 9 0xa091a1b5ba81b132b032b481b26352302130 0 8 (108500462940774) box27704_12_gram31 box27704_12_gram32
private theorem box27704_12_gram30_checked : box27704_12_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram30_run box27704_12_gram30_left_eq box27704_12_gram30_right_eq box27704_12_gram31_checked box27704_12_gram32_checked

private def box27704_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram29_right.bind (run row27704Orientation.signs 10 0x8421824042a7a481a281a1b5ba81b13282302130))).map Grid.toRows)
private def box27704_12_gram33_run0 : Option (Grid 12) := box27704_12_gram33_run0Rows.map Grid.ofRows
private theorem box27704_12_gram33_run0_eq : (box27704_12_gram29_right.bind (run row27704Orientation.signs 10 0x8421824042a7a481a281a1b5ba81b13282302130)) = box27704_12_gram33_run0 := by decide +kernel

private theorem box27704_12_gram33_run : box27704_12_gram29_right.bind (run row27704Orientation.signs 10 0x8421824042a7a481a281a1b5ba81b13282302130) = box27704_12_gram33_run0 :=
  box27704_12_gram33_run0_eq

def box27704_12_gram33 : Tree 12 := .close 10 0x8421824042a7a481a281a1b5ba81b13282302130
private theorem box27704_12_gram33_checked : box27704_12_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram33_run (by decide +kernel)

def box27704_12_gram29 : Tree 12 := .split 3 0x918090838130 2 3 (42638547341611) box27704_12_gram30 box27704_12_gram33
private theorem box27704_12_gram29_checked : box27704_12_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram29_run box27704_12_gram29_left_eq box27704_12_gram29_right_eq box27704_12_gram30_checked box27704_12_gram33_checked

def box27704_12_gram25 : Tree 12 := .split 3 0xb132b2632130 0 8 (97379342164345) box27704_12_gram26 box27704_12_gram29
private theorem box27704_12_gram25_checked : box27704_12_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram25_run box27704_12_gram25_left_eq box27704_12_gram25_right_eq box27704_12_gram26_checked box27704_12_gram29_checked

private theorem box27704_12_gram34_run : box27704_12_gram24_right.bind (run row27704Orientation.signs 0 0x0) = box27704_12_gram24_right :=
  run_from_zero row27704Orientation.signs 0 box27704_12_gram24_right

private def box27704_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram24_right 0 0 0 8 (97379342164345) false).map Grid.toRows)
private def box27704_12_gram34_left : Option (Grid 12) := box27704_12_gram34_leftRows.map Grid.ofRows
private theorem box27704_12_gram34_left_eq : splitChild? row27704Orientation.signs box27704_12_gram24_right 0 0 0 8 (97379342164345) false = box27704_12_gram34_left := by decide +kernel

private def box27704_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram24_right 0 0 0 8 (97379342164345) true).map Grid.toRows)
private def box27704_12_gram34_right : Option (Grid 12) := box27704_12_gram34_rightRows.map Grid.ofRows
private theorem box27704_12_gram34_right_eq : splitChild? row27704Orientation.signs box27704_12_gram24_right 0 0 0 8 (97379342164345) true = box27704_12_gram34_right := by decide +kernel

private def box27704_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram34_left.bind (run row27704Orientation.signs 12 0x4081849040818490b26340818490b2969283908382308130))).map Grid.toRows)
private def box27704_12_gram35_run0 : Option (Grid 12) := box27704_12_gram35_run0Rows.map Grid.ofRows
private theorem box27704_12_gram35_run0_eq : (box27704_12_gram34_left.bind (run row27704Orientation.signs 12 0x4081849040818490b26340818490b2969283908382308130)) = box27704_12_gram35_run0 := by decide +kernel

private theorem box27704_12_gram35_run : box27704_12_gram34_left.bind (run row27704Orientation.signs 12 0x4081849040818490b26340818490b2969283908382308130) = box27704_12_gram35_run0 :=
  box27704_12_gram35_run0_eq

private def box27704_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram35_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box27704_12_gram35_left : Option (Grid 12) := box27704_12_gram35_leftRows.map Grid.ofRows
private theorem box27704_12_gram35_left_eq : splitChild? row27704Orientation.signs box27704_12_gram35_run0 0 0 2 3 (74739319055918) false = box27704_12_gram35_left := by decide +kernel

private def box27704_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram35_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box27704_12_gram35_right : Option (Grid 12) := box27704_12_gram35_rightRows.map Grid.ofRows
private theorem box27704_12_gram35_right_eq : splitChild? row27704Orientation.signs box27704_12_gram35_run0 0 0 2 3 (74739319055918) true = box27704_12_gram35_right := by decide +kernel

private def box27704_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram35_left.bind (run row27704Orientation.signs 29 0xa084a082a472a032a2818241a32142a7a274a472a481a28142a7a1b5a274a472ba81a481a281a490a1b5b132ba81a081b263b132428182302130))).map Grid.toRows)
private def box27704_12_gram36_run0 : Option (Grid 12) := box27704_12_gram36_run0Rows.map Grid.ofRows
private theorem box27704_12_gram36_run0_eq : (box27704_12_gram35_left.bind (run row27704Orientation.signs 29 0xa084a082a472a032a2818241a32142a7a274a472a481a28142a7a1b5a274a472ba81a481a281a490a1b5b132ba81a081b263b132428182302130)) = box27704_12_gram36_run0 := by decide +kernel

private theorem box27704_12_gram36_run : box27704_12_gram35_left.bind (run row27704Orientation.signs 29 0xa084a082a472a032a2818241a32142a7a274a472a481a28142a7a1b5a274a472ba81a481a281a490a1b5b132ba81a081b263b132428182302130) = box27704_12_gram36_run0 :=
  box27704_12_gram36_run0_eq

def box27704_12_gram36 : Tree 12 := .close 29 0xa084a082a472a032a2818241a32142a7a274a472a481a28142a7a1b5a274a472ba81a481a281a490a1b5b132ba81a081b263b132428182302130
private theorem box27704_12_gram36_checked : box27704_12_gram36.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram36_run (by decide +kernel)

private def box27704_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram35_right.bind (run row27704Orientation.signs 7 0xa1b5ba819283b263b13282302130))).map Grid.toRows)
private def box27704_12_gram37_run0 : Option (Grid 12) := box27704_12_gram37_run0Rows.map Grid.ofRows
private theorem box27704_12_gram37_run0_eq : (box27704_12_gram35_right.bind (run row27704Orientation.signs 7 0xa1b5ba819283b263b13282302130)) = box27704_12_gram37_run0 := by decide +kernel

private theorem box27704_12_gram37_run : box27704_12_gram35_right.bind (run row27704Orientation.signs 7 0xa1b5ba819283b263b13282302130) = box27704_12_gram37_run0 :=
  box27704_12_gram37_run0_eq

private def box27704_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram37_run0 0 0 0 8 (86258221387915) false).map Grid.toRows)
private def box27704_12_gram37_left : Option (Grid 12) := box27704_12_gram37_leftRows.map Grid.ofRows
private theorem box27704_12_gram37_left_eq : splitChild? row27704Orientation.signs box27704_12_gram37_run0 0 0 0 8 (86258221387915) false = box27704_12_gram37_left := by decide +kernel

private def box27704_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram37_run0 0 0 0 8 (86258221387915) true).map Grid.toRows)
private def box27704_12_gram37_right : Option (Grid 12) := box27704_12_gram37_rightRows.map Grid.ofRows
private theorem box27704_12_gram37_right_eq : splitChild? row27704Orientation.signs box27704_12_gram37_run0 0 0 0 8 (86258221387915) true = box27704_12_gram37_right := by decide +kernel

private def box27704_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram37_left.bind (run row27704Orientation.signs 32 0xa472a2814281a49084904280a297a097a1b5a274a182a082ba814081a4908490a274a182a082a4909740a2747092a08242814081a4908490a4804280a28792839083708297428742b1324281a08140818741849082308130))).map Grid.toRows)
private def box27704_12_gram38_run0 : Option (Grid 12) := box27704_12_gram38_run0Rows.map Grid.ofRows
private theorem box27704_12_gram38_run0_eq : (box27704_12_gram37_left.bind (run row27704Orientation.signs 32 0xa472a2814281a49084904280a297a097a1b5a274a182a082ba814081a4908490a274a182a082a4909740a2747092a08242814081a4908490a4804280a28792839083708297428742b1324281a08140818741849082308130)) = box27704_12_gram38_run0 := by decide +kernel

private def box27704_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram38_run0.bind (run row27704Orientation.signs 12 0xa472a2814281a49084904280a297a097a1b5a274a182a082))).map Grid.toRows)
private def box27704_12_gram38_run32 : Option (Grid 12) := box27704_12_gram38_run32Rows.map Grid.ofRows
private theorem box27704_12_gram38_run32_eq : (box27704_12_gram38_run0.bind (run row27704Orientation.signs 12 0xa472a2814281a49084904280a297a097a1b5a274a182a082)) = box27704_12_gram38_run32 := by decide +kernel

private theorem box27704_12_gram38_run : box27704_12_gram37_left.bind (run row27704Orientation.signs 44 0xa472a2814281a49084904280a297a097a1b5a274a182a082ba814081a4908490a274a182a082a4909740a2747092a08242814081a4908490a4804280a28792839083708297428742b1324281a08140818741849082308130) = box27704_12_gram38_run32 :=
  run_from_eq row27704Orientation.signs 32 12 0xa472a2814281a49084904280a297a097a1b5a274a182a082ba814081a4908490a274a182a082a4909740a2747092a08242814081a4908490a4804280a28792839083708297428742b1324281a08140818741849082308130 box27704_12_gram38_run0_eq (box27704_12_gram38_run32_eq)

def box27704_12_gram38 : Tree 12 := .close 44 0xa472a2814281a49084904280a297a097a1b5a274a182a082ba814081a4908490a274a182a082a4909740a2747092a08242814081a4908490a4804280a28792839083708297428742b1324281a08140818741849082308130
private theorem box27704_12_gram38_checked : box27704_12_gram38.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram38_run (by decide +kernel)

private def box27704_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram37_right.bind (run row27704Orientation.signs 32 0xa472a281a490a290a297a097a1b5a274a082ba81a4909740a2747092a182a08242814081a4908490a4809740a2747092708242814081a49084909283a083908397424281a0814081849082308130))).map Grid.toRows)
private def box27704_12_gram39_run0 : Option (Grid 12) := box27704_12_gram39_run0Rows.map Grid.ofRows
private theorem box27704_12_gram39_run0_eq : (box27704_12_gram37_right.bind (run row27704Orientation.signs 32 0xa472a281a490a290a297a097a1b5a274a082ba81a4909740a2747092a182a08242814081a4908490a4809740a2747092708242814081a49084909283a083908397424281a0814081849082308130)) = box27704_12_gram39_run0 := by decide +kernel

private def box27704_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram39_run0.bind (run row27704Orientation.signs 7 0xa472a281a490a290a297a097a1b5))).map Grid.toRows)
private def box27704_12_gram39_run32 : Option (Grid 12) := box27704_12_gram39_run32Rows.map Grid.ofRows
private theorem box27704_12_gram39_run32_eq : (box27704_12_gram39_run0.bind (run row27704Orientation.signs 7 0xa472a281a490a290a297a097a1b5)) = box27704_12_gram39_run32 := by decide +kernel

private theorem box27704_12_gram39_run : box27704_12_gram37_right.bind (run row27704Orientation.signs 39 0xa472a281a490a290a297a097a1b5a274a082ba81a4909740a2747092a182a08242814081a4908490a4809740a2747092708242814081a49084909283a083908397424281a0814081849082308130) = box27704_12_gram39_run32 :=
  run_from_eq row27704Orientation.signs 32 7 0xa472a281a490a290a297a097a1b5a274a082ba81a4909740a2747092a182a08242814081a4908490a4809740a2747092708242814081a49084909283a083908397424281a0814081849082308130 box27704_12_gram39_run0_eq (box27704_12_gram39_run32_eq)

def box27704_12_gram39 : Tree 12 := .close 39 0xa472a281a490a290a297a097a1b5a274a082ba81a4909740a2747092a182a08242814081a4908490a4809740a2747092708242814081a49084909283a083908397424281a0814081849082308130
private theorem box27704_12_gram39_checked : box27704_12_gram39.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram39_run (by decide +kernel)

def box27704_12_gram37 : Tree 12 := .split 7 0xa1b5ba819283b263b13282302130 0 8 (86258221387915) box27704_12_gram38 box27704_12_gram39
private theorem box27704_12_gram37_checked : box27704_12_gram37.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram37_run box27704_12_gram37_left_eq box27704_12_gram37_right_eq box27704_12_gram38_checked box27704_12_gram39_checked

def box27704_12_gram35 : Tree 12 := .split 12 0x4081849040818490b26340818490b2969283908382308130 2 3 (74739319055918) box27704_12_gram36 box27704_12_gram37
private theorem box27704_12_gram35_checked : box27704_12_gram35.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27704_12_gram35_run box27704_12_gram35_left_eq box27704_12_gram35_right_eq box27704_12_gram36_checked box27704_12_gram37_checked

private def box27704_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram34_right.bind (run row27704Orientation.signs 5 0xb283a083908382308130))).map Grid.toRows)
private def box27704_12_gram40_run0 : Option (Grid 12) := box27704_12_gram40_run0Rows.map Grid.ofRows
private theorem box27704_12_gram40_run0_eq : (box27704_12_gram34_right.bind (run row27704Orientation.signs 5 0xb283a083908382308130)) = box27704_12_gram40_run0 := by decide +kernel

private theorem box27704_12_gram40_run : box27704_12_gram34_right.bind (run row27704Orientation.signs 5 0xb283a083908382308130) = box27704_12_gram40_run0 :=
  box27704_12_gram40_run0_eq

private def box27704_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram40_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box27704_12_gram40_left : Option (Grid 12) := box27704_12_gram40_leftRows.map Grid.ofRows
private theorem box27704_12_gram40_left_eq : splitChild? row27704Orientation.signs box27704_12_gram40_run0 0 0 2 3 (74739319055918) false = box27704_12_gram40_left := by decide +kernel

private def box27704_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram40_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box27704_12_gram40_right : Option (Grid 12) := box27704_12_gram40_rightRows.map Grid.ofRows
private theorem box27704_12_gram40_right_eq : splitChild? row27704Orientation.signs box27704_12_gram40_run0 0 0 2 3 (74739319055918) true = box27704_12_gram40_right := by decide +kernel

private def box27704_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram40_left.bind (run row27704Orientation.signs 26 0x20a882a780a4a094a284a274a082a4728742a28142818241849042a7a274a47242a7a481a281a1b5ba81b132b263428182302130))).map Grid.toRows)
private def box27704_12_gram41_run0 : Option (Grid 12) := box27704_12_gram41_run0Rows.map Grid.ofRows
private theorem box27704_12_gram41_run0_eq : (box27704_12_gram40_left.bind (run row27704Orientation.signs 26 0x20a882a780a4a094a284a274a082a4728742a28142818241849042a7a274a47242a7a481a281a1b5ba81b132b263428182302130)) = box27704_12_gram41_run0 := by decide +kernel

private theorem box27704_12_gram41_run : box27704_12_gram40_left.bind (run row27704Orientation.signs 26 0x20a882a780a4a094a284a274a082a4728742a28142818241849042a7a274a47242a7a481a281a1b5ba81b132b263428182302130) = box27704_12_gram41_run0 :=
  box27704_12_gram41_run0_eq

def box27704_12_gram41 : Tree 12 := .close 26 0x20a882a780a4a094a284a274a082a4728742a28142818241849042a7a274a47242a7a481a281a1b5ba81b132b263428182302130
private theorem box27704_12_gram41_checked : box27704_12_gram41.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram41_run (by decide +kernel)

private def box27704_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram40_right.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_12_gram42_run0 : Option (Grid 12) := box27704_12_gram42_run0Rows.map Grid.ofRows
private theorem box27704_12_gram42_run0_eq : (box27704_12_gram40_right.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_12_gram42_run0 := by decide +kernel

private theorem box27704_12_gram42_run : box27704_12_gram40_right.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_12_gram42_run0 :=
  box27704_12_gram42_run0_eq

private def box27704_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram42_run0 0 0 0 8 (108500462940774) false).map Grid.toRows)
private def box27704_12_gram42_left : Option (Grid 12) := box27704_12_gram42_leftRows.map Grid.ofRows
private theorem box27704_12_gram42_left_eq : splitChild? row27704Orientation.signs box27704_12_gram42_run0 0 0 0 8 (108500462940774) false = box27704_12_gram42_left := by decide +kernel

private def box27704_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_12_gram42_run0 0 0 0 8 (108500462940774) true).map Grid.toRows)
private def box27704_12_gram42_right : Option (Grid 12) := box27704_12_gram42_rightRows.map Grid.ofRows
private theorem box27704_12_gram42_right_eq : splitChild? row27704Orientation.signs box27704_12_gram42_run0 0 0 0 8 (108500462940774) true = box27704_12_gram42_right := by decide +kernel

private def box27704_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram42_left.bind (run row27704Orientation.signs 28 0x21a8a297a1b5a274ba81a49097407092a182a0829740a2747082428140818741a4908490928390837182a082408187418490a28082308130))).map Grid.toRows)
private def box27704_12_gram43_run0 : Option (Grid 12) := box27704_12_gram43_run0Rows.map Grid.ofRows
private theorem box27704_12_gram43_run0_eq : (box27704_12_gram42_left.bind (run row27704Orientation.signs 28 0x21a8a297a1b5a274ba81a49097407092a182a0829740a2747082428140818741a4908490928390837182a082408187418490a28082308130)) = box27704_12_gram43_run0 := by decide +kernel

private theorem box27704_12_gram43_run : box27704_12_gram42_left.bind (run row27704Orientation.signs 28 0x21a8a297a1b5a274ba81a49097407092a182a0829740a2747082428140818741a4908490928390837182a082408187418490a28082308130) = box27704_12_gram43_run0 :=
  box27704_12_gram43_run0_eq

def box27704_12_gram43 : Tree 12 := .close 28 0x21a8a297a1b5a274ba81a49097407092a182a0829740a2747082428140818741a4908490928390837182a082408187418490a28082308130
private theorem box27704_12_gram43_checked : box27704_12_gram43.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27704_12_gram43_run (by decide +kernel)

private def box27704_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram42_right.bind (run row27704Orientation.signs 32 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082ba81a490a2809740b1989283a0839083b982a182a082708297424281408187418490a2809280918082308130))).map Grid.toRows)
private def box27704_12_gram44_run0 : Option (Grid 12) := box27704_12_gram44_run0Rows.map Grid.ofRows
private theorem box27704_12_gram44_run0_eq : (box27704_12_gram42_right.bind (run row27704Orientation.signs 32 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082ba81a490a2809740b1989283a0839083b982a182a082708297424281408187418490a2809280918082308130)) = box27704_12_gram44_run0 := by decide +kernel

private def box27704_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_12_gram44_run0.bind (run row27704Orientation.signs 2 0xa297a274))).map Grid.toRows)
private def box27704_12_gram44_run32 : Option (Grid 12) := box27704_12_gram44_run32Rows.map Grid.ofRows
private theorem box27704_12_gram44_run32_eq : (box27704_12_gram44_run0.bind (run row27704Orientation.signs 2 0xa297a274)) = box27704_12_gram44_run32 := by decide +kernel

private theorem box27704_12_gram44_run : box27704_12_gram42_right.bind (run row27704Orientation.signs 34 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082ba81a490a2809740b1989283a0839083b982a182a082708297424281408187418490a2809280918082308130) = box27704_12_gram44_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082ba81a490a2809740b1989283a0839083b982a182a082708297424281408187418490a2809280918082308130 box27704_12_gram44_run0_eq (box27704_12_gram44_run32_eq)

def box27704_12_gram44 : Tree 12 := .close 34 0xa297a274a472a28197a0a490974042a7a1b5a2747092a082ba81a490a2809740b1989283a0839083b982a182a082708297424281408187418490a2809280918082308130
private theorem box27704_12_gram44_checked : box27704_12_gram44.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box27704_12_gram44_run (by decide +kernel)

def box27704_12_gram42 : Tree 12 := .split 3 0xb132b2632130 0 8 (108500462940774) box27704_12_gram43 box27704_12_gram44
private theorem box27704_12_gram42_checked : box27704_12_gram42.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram42_run box27704_12_gram42_left_eq box27704_12_gram42_right_eq box27704_12_gram43_checked box27704_12_gram44_checked

def box27704_12_gram40 : Tree 12 := .split 5 0xb283a083908382308130 2 3 (74739319055918) box27704_12_gram41 box27704_12_gram42
private theorem box27704_12_gram40_checked : box27704_12_gram40.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram40_run box27704_12_gram40_left_eq box27704_12_gram40_right_eq box27704_12_gram41_checked box27704_12_gram42_checked

def box27704_12_gram34 : Tree 12 := .split 0 0x0 0 8 (97379342164345) box27704_12_gram35 box27704_12_gram40
private theorem box27704_12_gram34_checked : box27704_12_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram34_run box27704_12_gram34_left_eq box27704_12_gram34_right_eq box27704_12_gram35_checked box27704_12_gram40_checked

def box27704_12_gram24 : Tree 12 := .split 1 0xa083 2 3 (58688933198765) box27704_12_gram25 box27704_12_gram34
theorem box27704_12_gram24_checked : box27704_12_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_12_gram24_run box27704_12_gram24_left_eq box27704_12_gram24_right_eq box27704_12_gram25_checked box27704_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
