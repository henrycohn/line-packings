module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram521_run : box17503_8_gram520_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram520_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram520_left

private def box17503_8_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram520_left 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram521_left : Option (Grid 11) := box17503_8_gram521_leftRows.map Grid.ofRows
private theorem box17503_8_gram521_left_eq : splitChild? row17503Orientation.signs box17503_8_gram520_left 0 0 8 10 (-122349429750259) false = box17503_8_gram521_left := by decide +kernel

private def box17503_8_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram520_left 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram521_right : Option (Grid 11) := box17503_8_gram521_rightRows.map Grid.ofRows
private theorem box17503_8_gram521_right_eq : splitChild? row17503Orientation.signs box17503_8_gram520_left 0 0 8 10 (-122349429750259) true = box17503_8_gram521_right := by decide +kernel

private def box17503_8_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram521_left.bind (run row17503Orientation.signs 6 0x408182a5a28591a484a1a981))).map Grid.toRows)
private def box17503_8_gram522_run0 : Option (Grid 11) := box17503_8_gram522_run0Rows.map Grid.ofRows
private theorem box17503_8_gram522_run0_eq : (box17503_8_gram521_left.bind (run row17503Orientation.signs 6 0x408182a5a28591a484a1a981)) = box17503_8_gram522_run0 := by decide +kernel

private theorem box17503_8_gram522_run : box17503_8_gram521_left.bind (run row17503Orientation.signs 6 0x408182a5a28591a484a1a981) = box17503_8_gram522_run0 :=
  box17503_8_gram522_run0_eq

private def box17503_8_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram522_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram522_left : Option (Grid 11) := box17503_8_gram522_leftRows.map Grid.ofRows
private theorem box17503_8_gram522_left_eq : splitChild? row17503Orientation.signs box17503_8_gram522_run0 0 0 1 8 (75712822480597) false = box17503_8_gram522_left := by decide +kernel

private def box17503_8_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram522_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram522_right : Option (Grid 11) := box17503_8_gram522_rightRows.map Grid.ofRows
private theorem box17503_8_gram522_right_eq : splitChild? row17503Orientation.signs box17503_8_gram522_run0 0 0 1 8 (75712822480597) true = box17503_8_gram522_right := by decide +kernel

private def box17503_8_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram522_left.bind (run row17503Orientation.signs 8 0x428092a44281a98042a19081421091a45183a980218053a884a1a3817081408190418031))).map Grid.toRows)
private def box17503_8_gram523_run0 : Option (Grid 11) := box17503_8_gram523_run0Rows.map Grid.ofRows
private theorem box17503_8_gram523_run0_eq : (box17503_8_gram522_left.bind (run row17503Orientation.signs 8 0x428092a44281a98042a19081421091a45183a980218053a884a1a3817081408190418031)) = box17503_8_gram523_run0 := by decide +kernel

private def box17503_8_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram523_run0.bind (run row17503Orientation.signs 8 0x428092a44281a98042a19081421091a45183a980))).map Grid.toRows)
private def box17503_8_gram523_run8 : Option (Grid 11) := box17503_8_gram523_run8Rows.map Grid.ofRows
private theorem box17503_8_gram523_run8_eq : (box17503_8_gram523_run0.bind (run row17503Orientation.signs 8 0x428092a44281a98042a19081421091a45183a980)) = box17503_8_gram523_run8 := by decide +kernel

private def box17503_8_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram523_run8.bind (run row17503Orientation.signs 2 0x428092a4))).map Grid.toRows)
private def box17503_8_gram523_run16 : Option (Grid 11) := box17503_8_gram523_run16Rows.map Grid.ofRows
private theorem box17503_8_gram523_run16_eq : (box17503_8_gram523_run8.bind (run row17503Orientation.signs 2 0x428092a4)) = box17503_8_gram523_run16 := by decide +kernel

private theorem box17503_8_gram523_run : box17503_8_gram522_left.bind (run row17503Orientation.signs 18 0x428092a44281a98042a19081421091a45183a980218053a884a1a3817081408190418031) = box17503_8_gram523_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x428092a44281a98042a19081421091a45183a980218053a884a1a3817081408190418031 box17503_8_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x428092a44281a98042a19081421091a45183a980 box17503_8_gram523_run8_eq (box17503_8_gram523_run16_eq))

private def box17503_8_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram523_run16 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram523_left : Option (Grid 11) := box17503_8_gram523_leftRows.map Grid.ofRows
private theorem box17503_8_gram523_left_eq : splitChild? row17503Orientation.signs box17503_8_gram523_run16 0 0 1 10 (160217974637284) false = box17503_8_gram523_left := by decide +kernel

private def box17503_8_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram523_run16 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram523_right : Option (Grid 11) := box17503_8_gram523_rightRows.map Grid.ofRows
private theorem box17503_8_gram523_right_eq : splitChild? row17503Orientation.signs box17503_8_gram523_run16 0 0 1 10 (160217974637284) true = box17503_8_gram523_right := by decide +kernel

private def box17503_8_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram523_left.bind (run row17503Orientation.signs 8 0xa940a920a285908490529281408184a082a0958050a8a285825484a154a1a081a041))).map Grid.toRows)
private def box17503_8_gram524_run0 : Option (Grid 11) := box17503_8_gram524_run0Rows.map Grid.ofRows
private theorem box17503_8_gram524_run0_eq : (box17503_8_gram523_left.bind (run row17503Orientation.signs 8 0xa940a920a285908490529281408184a082a0958050a8a285825484a154a1a081a041)) = box17503_8_gram524_run0 := by decide +kernel

private def box17503_8_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram524_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490529281408184a082a0))).map Grid.toRows)
private def box17503_8_gram524_run8 : Option (Grid 11) := box17503_8_gram524_run8Rows.map Grid.ofRows
private theorem box17503_8_gram524_run8_eq : (box17503_8_gram524_run0.bind (run row17503Orientation.signs 8 0xa940a920a285908490529281408184a082a0)) = box17503_8_gram524_run8 := by decide +kernel

private def box17503_8_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram524_run8.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_8_gram524_run16 : Option (Grid 11) := box17503_8_gram524_run16Rows.map Grid.ofRows
private theorem box17503_8_gram524_run16_eq : (box17503_8_gram524_run8.bind (run row17503Orientation.signs 1 0xa940)) = box17503_8_gram524_run16 := by decide +kernel

private theorem box17503_8_gram524_run : box17503_8_gram523_left.bind (run row17503Orientation.signs 17 0xa940a920a285908490529281408184a082a0958050a8a285825484a154a1a081a041) = box17503_8_gram524_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa940a920a285908490529281408184a082a0958050a8a285825484a154a1a081a041 box17503_8_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a285908490529281408184a082a0 box17503_8_gram524_run8_eq (box17503_8_gram524_run16_eq))

def box17503_8_gram524 : Tree 11 := .close 17 0xa940a920a285908490529281408184a082a0958050a8a285825484a154a1a081a041
private theorem box17503_8_gram524_checked : box17503_8_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram523_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram524_run (by decide +kernel)

private def box17503_8_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram523_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1408184a091802180a940a920a285905292819081408184a082a0958050a891a4a081a071a041))).map Grid.toRows)
private def box17503_8_gram525_run0 : Option (Grid 11) := box17503_8_gram525_run0Rows.map Grid.ofRows
private theorem box17503_8_gram525_run0_eq : (box17503_8_gram523_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1408184a091802180a940a920a285905292819081408184a082a0958050a891a4a081a071a041)) = box17503_8_gram525_run0 := by decide +kernel

private def box17503_8_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram525_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1408184a091802180a940a920a2859052928190814081))).map Grid.toRows)
private def box17503_8_gram525_run8 : Option (Grid 11) := box17503_8_gram525_run8Rows.map Grid.ofRows
private theorem box17503_8_gram525_run8_eq : (box17503_8_gram525_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1408184a091802180a940a920a2859052928190814081)) = box17503_8_gram525_run8 := by decide +kernel

private def box17503_8_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram525_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1408184a09180))).map Grid.toRows)
private def box17503_8_gram525_run16 : Option (Grid 11) := box17503_8_gram525_run16Rows.map Grid.ofRows
private theorem box17503_8_gram525_run16_eq : (box17503_8_gram525_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1408184a09180)) = box17503_8_gram525_run16 := by decide +kernel

private theorem box17503_8_gram525_run : box17503_8_gram523_right.bind (run row17503Orientation.signs 24 0x809490a2a092905292a1408184a091802180a940a920a285905292819081408184a082a0958050a891a4a081a071a041) = box17503_8_gram525_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x809490a2a092905292a1408184a091802180a940a920a285905292819081408184a082a0958050a891a4a081a071a041 box17503_8_gram525_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a092905292a1408184a091802180a940a920a2859052928190814081 box17503_8_gram525_run8_eq (box17503_8_gram525_run16_eq))

def box17503_8_gram525 : Tree 11 := .close 24 0x809490a2a092905292a1408184a091802180a940a920a285905292819081408184a082a0958050a891a4a081a071a041
private theorem box17503_8_gram525_checked : box17503_8_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram523_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram525_run (by decide +kernel)

def box17503_8_gram523 : Tree 11 := .split 18 0x428092a44281a98042a19081421091a45183a980218053a884a1a3817081408190418031 1 10 (160217974637284) box17503_8_gram524 box17503_8_gram525
private theorem box17503_8_gram523_checked : box17503_8_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram522_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram523_run box17503_8_gram523_left_eq box17503_8_gram523_right_eq box17503_8_gram524_checked box17503_8_gram525_checked

private def box17503_8_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram522_right.bind (run row17503Orientation.signs 8 0xa98053a8a28551a490818231a32132102180a28582314210321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_8_gram526_run0 : Option (Grid 11) := box17503_8_gram526_run0Rows.map Grid.ofRows
private theorem box17503_8_gram526_run0_eq : (box17503_8_gram522_right.bind (run row17503Orientation.signs 8 0xa98053a8a28551a490818231a32132102180a28582314210321040819041218091a484a1a98140818031)) = box17503_8_gram526_run0 := by decide +kernel

private def box17503_8_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram526_run0.bind (run row17503Orientation.signs 8 0xa98053a8a28551a490818231a32132102180a285823142103210))).map Grid.toRows)
private def box17503_8_gram526_run8 : Option (Grid 11) := box17503_8_gram526_run8Rows.map Grid.ofRows
private theorem box17503_8_gram526_run8_eq : (box17503_8_gram526_run0.bind (run row17503Orientation.signs 8 0xa98053a8a28551a490818231a32132102180a285823142103210)) = box17503_8_gram526_run8 := by decide +kernel

private def box17503_8_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram526_run8.bind (run row17503Orientation.signs 5 0xa98053a8a28551a49081))).map Grid.toRows)
private def box17503_8_gram526_run16 : Option (Grid 11) := box17503_8_gram526_run16Rows.map Grid.ofRows
private theorem box17503_8_gram526_run16_eq : (box17503_8_gram526_run8.bind (run row17503Orientation.signs 5 0xa98053a8a28551a49081)) = box17503_8_gram526_run16 := by decide +kernel

private theorem box17503_8_gram526_run : box17503_8_gram522_right.bind (run row17503Orientation.signs 21 0xa98053a8a28551a490818231a32132102180a28582314210321040819041218091a484a1a98140818031) = box17503_8_gram526_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa98053a8a28551a490818231a32132102180a28582314210321040819041218091a484a1a98140818031 box17503_8_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa98053a8a28551a490818231a32132102180a285823142103210 box17503_8_gram526_run8_eq (box17503_8_gram526_run16_eq))

private def box17503_8_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram526_run16 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram526_left : Option (Grid 11) := box17503_8_gram526_leftRows.map Grid.ofRows
private theorem box17503_8_gram526_left_eq : splitChild? row17503Orientation.signs box17503_8_gram526_run16 0 0 1 10 (160217974637284) false = box17503_8_gram526_left := by decide +kernel

private def box17503_8_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram526_run16 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram526_right : Option (Grid 11) := box17503_8_gram526_rightRows.map Grid.ofRows
private theorem box17503_8_gram526_right_eq : splitChild? row17503Orientation.signs box17503_8_gram526_run16 0 0 1 10 (160217974637284) true = box17503_8_gram526_right := by decide +kernel

private def box17503_8_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram526_left.bind (run row17503Orientation.signs 8 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a0958050a8a25392a1a081a0414081a32184a1))).map Grid.toRows)
private def box17503_8_gram527_run0 : Option (Grid 11) := box17503_8_gram527_run0Rows.map Grid.ofRows
private theorem box17503_8_gram527_run0_eq : (box17503_8_gram526_left.bind (run row17503Orientation.signs 8 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a0958050a8a25392a1a081a0414081a32184a1)) = box17503_8_gram527_run0 := by decide +kernel

private def box17503_8_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram527_run0.bind (run row17503Orientation.signs 8 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a09580))).map Grid.toRows)
private def box17503_8_gram527_run8 : Option (Grid 11) := box17503_8_gram527_run8Rows.map Grid.ofRows
private theorem box17503_8_gram527_run8_eq : (box17503_8_gram527_run0.bind (run row17503Orientation.signs 8 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a09580)) = box17503_8_gram527_run8 := by decide +kernel

private def box17503_8_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram527_run8.bind (run row17503Orientation.signs 8 0x429642a164906480608490a28692905292a1908182a09180))).map Grid.toRows)
private def box17503_8_gram527_run16 : Option (Grid 11) := box17503_8_gram527_run16Rows.map Grid.ofRows
private theorem box17503_8_gram527_run16_eq : (box17503_8_gram527_run8.bind (run row17503Orientation.signs 8 0x429642a164906480608490a28692905292a1908182a09180)) = box17503_8_gram527_run16 := by decide +kernel

private def box17503_8_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram527_run16.bind (run row17503Orientation.signs 4 0x429642a164906480))).map Grid.toRows)
private def box17503_8_gram527_run24 : Option (Grid 11) := box17503_8_gram527_run24Rows.map Grid.ofRows
private theorem box17503_8_gram527_run24_eq : (box17503_8_gram527_run16.bind (run row17503Orientation.signs 4 0x429642a164906480)) = box17503_8_gram527_run24 := by decide +kernel

private theorem box17503_8_gram527_run : box17503_8_gram526_left.bind (run row17503Orientation.signs 28 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a0958050a8a25392a1a081a0414081a32184a1) = box17503_8_gram527_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a0958050a8a25392a1a081a0414081a32184a1 box17503_8_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a09580 box17503_8_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x429642a164906480608490a28692905292a1908182a09180 box17503_8_gram527_run16_eq (box17503_8_gram527_run24_eq)))

def box17503_8_gram527 : Tree 11 := .close 28 0x429642a164906480608490a28692905292a1908182a091802180a28591a490526052928182a0958050a8a25392a1a081a0414081a32184a1
private theorem box17503_8_gram527_checked : box17503_8_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram526_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram527_run (by decide +kernel)

private def box17503_8_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram526_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a451a4a25384a154a1a0418231a3212180))).map Grid.toRows)
private def box17503_8_gram528_run0 : Option (Grid 11) := box17503_8_gram528_run0Rows.map Grid.ofRows
private theorem box17503_8_gram528_run0_eq : (box17503_8_gram526_right.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a451a4a25384a154a1a0418231a3212180)) = box17503_8_gram528_run0 := by decide +kernel

private def box17503_8_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a4))).map Grid.toRows)
private def box17503_8_gram528_run8 : Option (Grid 11) := box17503_8_gram528_run8Rows.map Grid.ofRows
private theorem box17503_8_gram528_run8_eq : (box17503_8_gram528_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a4)) = box17503_8_gram528_run8 := by decide +kernel

private def box17503_8_gram528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321))).map Grid.toRows)
private def box17503_8_gram528_run16 : Option (Grid 11) := box17503_8_gram528_run16Rows.map Grid.ofRows
private theorem box17503_8_gram528_run16_eq : (box17503_8_gram528_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321)) = box17503_8_gram528_run16 := by decide +kernel

private def box17503_8_gram528_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253))).map Grid.toRows)
private def box17503_8_gram528_run24 : Option (Grid 11) := box17503_8_gram528_run24Rows.map Grid.ofRows
private theorem box17503_8_gram528_run24_eq : (box17503_8_gram528_run16.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253)) = box17503_8_gram528_run24 := by decide +kernel

private def box17503_8_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321))).map Grid.toRows)
private def box17503_8_gram528_run32 : Option (Grid 11) := box17503_8_gram528_run32Rows.map Grid.ofRows
private theorem box17503_8_gram528_run32_eq : (box17503_8_gram528_run24.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321)) = box17503_8_gram528_run32 := by decide +kernel

private def box17503_8_gram528_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a8))).map Grid.toRows)
private def box17503_8_gram528_run40 : Option (Grid 11) := box17503_8_gram528_run40Rows.map Grid.ofRows
private theorem box17503_8_gram528_run40_eq : (box17503_8_gram528_run32.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a8)) = box17503_8_gram528_run40 := by decide +kernel

private def box17503_8_gram528_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run40.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1))).map Grid.toRows)
private def box17503_8_gram528_run48 : Option (Grid 11) := box17503_8_gram528_run48Rows.map Grid.ofRows
private theorem box17503_8_gram528_run48_eq : (box17503_8_gram528_run40.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1)) = box17503_8_gram528_run48 := by decide +kernel

private def box17503_8_gram528_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run48.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081))).map Grid.toRows)
private def box17503_8_gram528_run56 : Option (Grid 11) := box17503_8_gram528_run56Rows.map Grid.ofRows
private theorem box17503_8_gram528_run56_eq : (box17503_8_gram528_run48.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081)) = box17503_8_gram528_run56 := by decide +kernel

private def box17503_8_gram528_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run56.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180))).map Grid.toRows)
private def box17503_8_gram528_run64 : Option (Grid 11) := box17503_8_gram528_run64Rows.map Grid.ofRows
private theorem box17503_8_gram528_run64_eq : (box17503_8_gram528_run56.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180)) = box17503_8_gram528_run64 := by decide +kernel

private def box17503_8_gram528_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run64.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a4))).map Grid.toRows)
private def box17503_8_gram528_run72 : Option (Grid 11) := box17503_8_gram528_run72Rows.map Grid.ofRows
private theorem box17503_8_gram528_run72_eq : (box17503_8_gram528_run64.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a4)) = box17503_8_gram528_run72 := by decide +kernel

private def box17503_8_gram528_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run72.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1))).map Grid.toRows)
private def box17503_8_gram528_run80 : Option (Grid 11) := box17503_8_gram528_run80Rows.map Grid.ofRows
private theorem box17503_8_gram528_run80_eq : (box17503_8_gram528_run72.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1)) = box17503_8_gram528_run80 := by decide +kernel

private def box17503_8_gram528_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run80.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a3219180))).map Grid.toRows)
private def box17503_8_gram528_run88 : Option (Grid 11) := box17503_8_gram528_run88Rows.map Grid.ofRows
private theorem box17503_8_gram528_run88_eq : (box17503_8_gram528_run80.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a9418231a3219180)) = box17503_8_gram528_run88 := by decide +kernel

private def box17503_8_gram528_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram528_run88.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_8_gram528_run96 : Option (Grid 11) := box17503_8_gram528_run96Rows.map Grid.ofRows
private theorem box17503_8_gram528_run96_eq : (box17503_8_gram528_run88.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_8_gram528_run96 := by decide +kernel

private theorem box17503_8_gram528_run : box17503_8_gram526_right.bind (run row17503Orientation.signs 98 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a451a4a25384a154a1a0418231a3212180) = box17503_8_gram528_run96 :=
  run_from_eq row17503Orientation.signs 8 90 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a451a4a25384a154a1a0418231a3212180 box17503_8_gram528_run0_eq (run_from_eq row17503Orientation.signs 8 82 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a4 box17503_8_gram528_run8_eq (run_from_eq row17503Orientation.signs 8 74 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321 box17503_8_gram528_run16_eq (run_from_eq row17503Orientation.signs 8 66 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253 box17503_8_gram528_run24_eq (run_from_eq row17503Orientation.signs 8 58 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321 box17503_8_gram528_run32_eq (run_from_eq row17503Orientation.signs 8 50 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a8 box17503_8_gram528_run40_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1 box17503_8_gram528_run48_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081 box17503_8_gram528_run56_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180 box17503_8_gram528_run64_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a4 box17503_8_gram528_run72_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1 box17503_8_gram528_run80_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9a28591a49381a9418231a3219180 box17503_8_gram528_run88_eq (box17503_8_gram528_run96_eq))))))))))))

def box17503_8_gram528 : Tree 11 := .close 98 0x321032a921a9a28591a49381a9418231a32191802180321021a991a482a3a253905292a1a941a32191802180321053a850a891a482a3a253905292a1a941a041a3219180218091a495a382a3a253905292a14081a9419180321053a891a4a253905292a1a3218490a98091802180321053a850a891a482a3a253905292a19081a041a321a9802180321053a850a891a495a3a253504354a193814381908140818231a321a9802180321053a891a851a890a891a451a4a25384a154a1a0418231a3212180
private theorem box17503_8_gram528_checked : box17503_8_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram526_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram528_run (by decide +kernel)

def box17503_8_gram526 : Tree 11 := .split 21 0xa98053a8a28551a490818231a32132102180a28582314210321040819041218091a484a1a98140818031 1 10 (160217974637284) box17503_8_gram527 box17503_8_gram528
private theorem box17503_8_gram526_checked : box17503_8_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram522_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram526_run box17503_8_gram526_left_eq box17503_8_gram526_right_eq box17503_8_gram527_checked box17503_8_gram528_checked

def box17503_8_gram522 : Tree 11 := .split 6 0x408182a5a28591a484a1a981 1 8 (75712822480597) box17503_8_gram523 box17503_8_gram526
private theorem box17503_8_gram522_checked : box17503_8_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram521_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram522_run box17503_8_gram522_left_eq box17503_8_gram522_right_eq box17503_8_gram523_checked box17503_8_gram526_checked

private theorem box17503_8_gram529_run : box17503_8_gram521_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram521_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram521_right

private def box17503_8_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram521_right 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram529_left : Option (Grid 11) := box17503_8_gram529_leftRows.map Grid.ofRows
private theorem box17503_8_gram529_left_eq : splitChild? row17503Orientation.signs box17503_8_gram521_right 0 0 1 8 (75712822480597) false = box17503_8_gram529_left := by decide +kernel

private def box17503_8_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram521_right 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram529_right : Option (Grid 11) := box17503_8_gram529_rightRows.map Grid.ofRows
private theorem box17503_8_gram529_right_eq : splitChild? row17503Orientation.signs box17503_8_gram521_right 0 0 1 8 (75712822480597) true = box17503_8_gram529_right := by decide +kernel

private def box17503_8_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram529_left.bind (run row17503Orientation.signs 8 0x408184a090769781918460524081904184a0a98050a891a490a4a0817081408187318031))).map Grid.toRows)
private def box17503_8_gram530_run0 : Option (Grid 11) := box17503_8_gram530_run0Rows.map Grid.ofRows
private theorem box17503_8_gram530_run0_eq : (box17503_8_gram529_left.bind (run row17503Orientation.signs 8 0x408184a090769781918460524081904184a0a98050a891a490a4a0817081408187318031)) = box17503_8_gram530_run0 := by decide +kernel

private def box17503_8_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram530_run0.bind (run row17503Orientation.signs 8 0x408184a090769781918460524081904184a0a980))).map Grid.toRows)
private def box17503_8_gram530_run8 : Option (Grid 11) := box17503_8_gram530_run8Rows.map Grid.ofRows
private theorem box17503_8_gram530_run8_eq : (box17503_8_gram530_run0.bind (run row17503Orientation.signs 8 0x408184a090769781918460524081904184a0a980)) = box17503_8_gram530_run8 := by decide +kernel

private def box17503_8_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram530_run8.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_8_gram530_run16 : Option (Grid 11) := box17503_8_gram530_run16Rows.map Grid.ofRows
private theorem box17503_8_gram530_run16_eq : (box17503_8_gram530_run8.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_8_gram530_run16 := by decide +kernel

private theorem box17503_8_gram530_run : box17503_8_gram529_left.bind (run row17503Orientation.signs 18 0x408184a090769781918460524081904184a0a98050a891a490a4a0817081408187318031) = box17503_8_gram530_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x408184a090769781918460524081904184a0a98050a891a490a4a0817081408187318031 box17503_8_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x408184a090769781918460524081904184a0a980 box17503_8_gram530_run8_eq (box17503_8_gram530_run16_eq))

private def box17503_8_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram530_run16 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram530_left : Option (Grid 11) := box17503_8_gram530_leftRows.map Grid.ofRows
private theorem box17503_8_gram530_left_eq : splitChild? row17503Orientation.signs box17503_8_gram530_run16 0 0 8 10 (-109726581454584) false = box17503_8_gram530_left := by decide +kernel

private def box17503_8_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram530_run16 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram530_right : Option (Grid 11) := box17503_8_gram530_rightRows.map Grid.ofRows
private theorem box17503_8_gram530_right_eq : splitChild? row17503Orientation.signs box17503_8_gram530_run16 0 0 8 10 (-109726581454584) true = box17503_8_gram530_right := by decide +kernel

private def box17503_8_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram530_left.bind (run row17503Orientation.signs 8 0xa9212180a94021308210321021a9a2859184408184a082a0a250a94050a882a59084))).map Grid.toRows)
private def box17503_8_gram531_run0 : Option (Grid 11) := box17503_8_gram531_run0Rows.map Grid.ofRows
private theorem box17503_8_gram531_run0_eq : (box17503_8_gram530_left.bind (run row17503Orientation.signs 8 0xa9212180a94021308210321021a9a2859184408184a082a0a250a94050a882a59084)) = box17503_8_gram531_run0 := by decide +kernel

private def box17503_8_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram531_run0.bind (run row17503Orientation.signs 8 0xa9212180a94021308210321021a9a2859184))).map Grid.toRows)
private def box17503_8_gram531_run8 : Option (Grid 11) := box17503_8_gram531_run8Rows.map Grid.ofRows
private theorem box17503_8_gram531_run8_eq : (box17503_8_gram531_run0.bind (run row17503Orientation.signs 8 0xa9212180a94021308210321021a9a2859184)) = box17503_8_gram531_run8 := by decide +kernel

private def box17503_8_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram531_run8.bind (run row17503Orientation.signs 1 0xa921))).map Grid.toRows)
private def box17503_8_gram531_run16 : Option (Grid 11) := box17503_8_gram531_run16Rows.map Grid.ofRows
private theorem box17503_8_gram531_run16_eq : (box17503_8_gram531_run8.bind (run row17503Orientation.signs 1 0xa921)) = box17503_8_gram531_run16 := by decide +kernel

private theorem box17503_8_gram531_run : box17503_8_gram530_left.bind (run row17503Orientation.signs 17 0xa9212180a94021308210321021a9a2859184408184a082a0a250a94050a882a59084) = box17503_8_gram531_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa9212180a94021308210321021a9a2859184408184a082a0a250a94050a882a59084 box17503_8_gram531_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa9212180a94021308210321021a9a2859184 box17503_8_gram531_run8_eq (box17503_8_gram531_run16_eq))

def box17503_8_gram531 : Tree 11 := .close 17 0xa9212180a94021308210321021a9a2859184408184a082a0a250a94050a882a59084
private theorem box17503_8_gram531_checked : box17503_8_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram530_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram531_run (by decide +kernel)

private def box17503_8_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram530_right.bind (run row17503Orientation.signs 8 0x321032a921a9a285938491844381a34184a082a0a250a940431050a890844381a081408184a0))).map Grid.toRows)
private def box17503_8_gram532_run0 : Option (Grid 11) := box17503_8_gram532_run0Rows.map Grid.ofRows
private theorem box17503_8_gram532_run0_eq : (box17503_8_gram530_right.bind (run row17503Orientation.signs 8 0x321032a921a9a285938491844381a34184a082a0a250a940431050a890844381a081408184a0)) = box17503_8_gram532_run0 := by decide +kernel

private def box17503_8_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram532_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a285938491844381a34184a082a0a250))).map Grid.toRows)
private def box17503_8_gram532_run8 : Option (Grid 11) := box17503_8_gram532_run8Rows.map Grid.ofRows
private theorem box17503_8_gram532_run8_eq : (box17503_8_gram532_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a285938491844381a34184a082a0a250)) = box17503_8_gram532_run8 := by decide +kernel

private def box17503_8_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram532_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_8_gram532_run16 : Option (Grid 11) := box17503_8_gram532_run16Rows.map Grid.ofRows
private theorem box17503_8_gram532_run16_eq : (box17503_8_gram532_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_8_gram532_run16 := by decide +kernel

private theorem box17503_8_gram532_run : box17503_8_gram530_right.bind (run row17503Orientation.signs 19 0x321032a921a9a285938491844381a34184a082a0a250a940431050a890844381a081408184a0) = box17503_8_gram532_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a285938491844381a34184a082a0a250a940431050a890844381a081408184a0 box17503_8_gram532_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a285938491844381a34184a082a0a250 box17503_8_gram532_run8_eq (box17503_8_gram532_run16_eq))

def box17503_8_gram532 : Tree 11 := .close 19 0x321032a921a9a285938491844381a34184a082a0a250a940431050a890844381a081408184a0
private theorem box17503_8_gram532_checked : box17503_8_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram530_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram532_run (by decide +kernel)

def box17503_8_gram530 : Tree 11 := .split 18 0x408184a090769781918460524081904184a0a98050a891a490a4a0817081408187318031 8 10 (-109726581454584) box17503_8_gram531 box17503_8_gram532
private theorem box17503_8_gram530_checked : box17503_8_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram529_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram530_run box17503_8_gram530_left_eq box17503_8_gram530_right_eq box17503_8_gram531_checked box17503_8_gram532_checked

private def box17503_8_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram529_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031))).map Grid.toRows)
private def box17503_8_gram533_run0 : Option (Grid 11) := box17503_8_gram533_run0Rows.map Grid.ofRows
private theorem box17503_8_gram533_run0_eq : (box17503_8_gram529_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031)) = box17503_8_gram533_run0 := by decide +kernel

private theorem box17503_8_gram533_run : box17503_8_gram529_right.bind (run row17503Orientation.signs 7 0x904191a4a981408191a484a18031) = box17503_8_gram533_run0 :=
  box17503_8_gram533_run0_eq

private def box17503_8_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram533_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram533_left : Option (Grid 11) := box17503_8_gram533_leftRows.map Grid.ofRows
private theorem box17503_8_gram533_left_eq : splitChild? row17503Orientation.signs box17503_8_gram533_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram533_left := by decide +kernel

private def box17503_8_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram533_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram533_right : Option (Grid 11) := box17503_8_gram533_rightRows.map Grid.ofRows
private theorem box17503_8_gram533_right_eq : splitChild? row17503Orientation.signs box17503_8_gram533_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram533_right := by decide +kernel

private def box17503_8_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram533_left.bind (run row17503Orientation.signs 8 0x408184a0a081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_8_gram534_run0 : Option (Grid 11) := box17503_8_gram534_run0Rows.map Grid.ofRows
private theorem box17503_8_gram534_run0_eq : (box17503_8_gram533_left.bind (run row17503Orientation.signs 8 0x408184a0a081a041408182a5a28584a1)) = box17503_8_gram534_run0 := by decide +kernel

private theorem box17503_8_gram534_run : box17503_8_gram533_left.bind (run row17503Orientation.signs 8 0x408184a0a081a041408182a5a28584a1) = box17503_8_gram534_run0 :=
  box17503_8_gram534_run0_eq

private def box17503_8_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram534_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram534_left : Option (Grid 11) := box17503_8_gram534_leftRows.map Grid.ofRows
private theorem box17503_8_gram534_left_eq : splitChild? row17503Orientation.signs box17503_8_gram534_run0 0 0 1 10 (160217974637284) false = box17503_8_gram534_left := by decide +kernel

private def box17503_8_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram534_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram534_right : Option (Grid 11) := box17503_8_gram534_rightRows.map Grid.ofRows
private theorem box17503_8_gram534_right_eq : splitChild? row17503Orientation.signs box17503_8_gram534_run0 0 0 1 10 (160217974637284) true = box17503_8_gram534_right := by decide +kernel

private def box17503_8_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram534_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a081))).map Grid.toRows)
private def box17503_8_gram535_run0 : Option (Grid 11) := box17503_8_gram535_run0Rows.map Grid.ofRows
private theorem box17503_8_gram535_run0_eq : (box17503_8_gram534_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a081)) = box17503_8_gram535_run0 := by decide +kernel

private def box17503_8_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram535_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a9809580))).map Grid.toRows)
private def box17503_8_gram535_run8 : Option (Grid 11) := box17503_8_gram535_run8Rows.map Grid.ofRows
private theorem box17503_8_gram535_run8_eq : (box17503_8_gram535_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a9809580)) = box17503_8_gram535_run8 := by decide +kernel

private theorem box17503_8_gram535_run : box17503_8_gram534_left.bind (run row17503Orientation.signs 15 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a081) = box17503_8_gram535_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a081 box17503_8_gram535_run0_eq (box17503_8_gram535_run8_eq)

def box17503_8_gram535 : Tree 11 := .close 15 0x809490a2905292a121a0a9809580a28591849084408184a082a050a8a081
private theorem box17503_8_gram535_checked : box17503_8_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram535_run (by decide +kernel)

private def box17503_8_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram534_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98095802180a285908182a021a0a28591a482a0a98050a8a041))).map Grid.toRows)
private def box17503_8_gram536_run0 : Option (Grid 11) := box17503_8_gram536_run0Rows.map Grid.ofRows
private theorem box17503_8_gram536_run0_eq : (box17503_8_gram534_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98095802180a285908182a021a0a28591a482a0a98050a8a041)) = box17503_8_gram536_run0 := by decide +kernel

private def box17503_8_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram536_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98095802180a2859081))).map Grid.toRows)
private def box17503_8_gram536_run8 : Option (Grid 11) := box17503_8_gram536_run8Rows.map Grid.ofRows
private theorem box17503_8_gram536_run8_eq : (box17503_8_gram536_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98095802180a2859081)) = box17503_8_gram536_run8 := by decide +kernel

private def box17503_8_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram536_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_8_gram536_run16 : Option (Grid 11) := box17503_8_gram536_run16Rows.map Grid.ofRows
private theorem box17503_8_gram536_run16_eq : (box17503_8_gram536_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_8_gram536_run16 := by decide +kernel

private theorem box17503_8_gram536_run : box17503_8_gram534_right.bind (run row17503Orientation.signs 17 0x809490a2905292a1a98095802180a285908182a021a0a28591a482a0a98050a8a041) = box17503_8_gram536_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a98095802180a285908182a021a0a28591a482a0a98050a8a041 box17503_8_gram536_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a98095802180a2859081 box17503_8_gram536_run8_eq (box17503_8_gram536_run16_eq))

def box17503_8_gram536 : Tree 11 := .close 17 0x809490a2905292a1a98095802180a285908182a021a0a28591a482a0a98050a8a041
private theorem box17503_8_gram536_checked : box17503_8_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram534_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram536_run (by decide +kernel)

def box17503_8_gram534 : Tree 11 := .split 8 0x408184a0a081a041408182a5a28584a1 1 10 (160217974637284) box17503_8_gram535 box17503_8_gram536
private theorem box17503_8_gram534_checked : box17503_8_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram534_run box17503_8_gram534_left_eq box17503_8_gram534_right_eq box17503_8_gram535_checked box17503_8_gram536_checked

private def box17503_8_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram533_right.bind (run row17503Orientation.signs 5 0x90814081918484a0a081))).map Grid.toRows)
private def box17503_8_gram537_run0 : Option (Grid 11) := box17503_8_gram537_run0Rows.map Grid.ofRows
private theorem box17503_8_gram537_run0_eq : (box17503_8_gram533_right.bind (run row17503Orientation.signs 5 0x90814081918484a0a081)) = box17503_8_gram537_run0 := by decide +kernel

private theorem box17503_8_gram537_run : box17503_8_gram533_right.bind (run row17503Orientation.signs 5 0x90814081918484a0a081) = box17503_8_gram537_run0 :=
  box17503_8_gram537_run0_eq

private def box17503_8_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram537_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram537_left : Option (Grid 11) := box17503_8_gram537_leftRows.map Grid.ofRows
private theorem box17503_8_gram537_left_eq : splitChild? row17503Orientation.signs box17503_8_gram537_run0 0 0 1 10 (160217974637284) false = box17503_8_gram537_left := by decide +kernel

private def box17503_8_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram537_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram537_right : Option (Grid 11) := box17503_8_gram537_rightRows.map Grid.ofRows
private theorem box17503_8_gram537_right_eq : splitChild? row17503Orientation.signs box17503_8_gram537_run0 0 0 1 10 (160217974637284) true = box17503_8_gram537_right := by decide +kernel

private def box17503_8_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram537_left.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958021a9a28591849084408184a082a0a980a25050a8a081))).map Grid.toRows)
private def box17503_8_gram538_run0 : Option (Grid 11) := box17503_8_gram538_run0Rows.map Grid.ofRows
private theorem box17503_8_gram538_run0_eq : (box17503_8_gram537_left.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958021a9a28591849084408184a082a0a980a25050a8a081)) = box17503_8_gram538_run0 := by decide +kernel

private def box17503_8_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram538_run0.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958021a9a2859184))).map Grid.toRows)
private def box17503_8_gram538_run8 : Option (Grid 11) := box17503_8_gram538_run8Rows.map Grid.ofRows
private theorem box17503_8_gram538_run8_eq : (box17503_8_gram538_run0.bind (run row17503Orientation.signs 8 0x50929582905292a182a021a0a980958021a9a2859184)) = box17503_8_gram538_run8 := by decide +kernel

private def box17503_8_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram538_run8.bind (run row17503Orientation.signs 3 0x509295829052))).map Grid.toRows)
private def box17503_8_gram538_run16 : Option (Grid 11) := box17503_8_gram538_run16Rows.map Grid.ofRows
private theorem box17503_8_gram538_run16_eq : (box17503_8_gram538_run8.bind (run row17503Orientation.signs 3 0x509295829052)) = box17503_8_gram538_run16 := by decide +kernel

private theorem box17503_8_gram538_run : box17503_8_gram537_left.bind (run row17503Orientation.signs 19 0x50929582905292a182a021a0a980958021a9a28591849084408184a082a0a980a25050a8a081) = box17503_8_gram538_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x50929582905292a182a021a0a980958021a9a28591849084408184a082a0a980a25050a8a081 box17503_8_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x50929582905292a182a021a0a980958021a9a2859184 box17503_8_gram538_run8_eq (box17503_8_gram538_run16_eq))

def box17503_8_gram538 : Tree 11 := .close 19 0x50929582905292a182a021a0a980958021a9a28591849084408184a082a0a980a25050a8a081
private theorem box17503_8_gram538_checked : box17503_8_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram537_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram538_run (by decide +kernel)

private def box17503_8_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram537_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a9809580a25050a8a041))).map Grid.toRows)
private def box17503_8_gram539_run0 : Option (Grid 11) := box17503_8_gram539_run0Rows.map Grid.ofRows
private theorem box17503_8_gram539_run0_eq : (box17503_8_gram537_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a9809580a25050a8a041)) = box17503_8_gram539_run0 := by decide +kernel

private def box17503_8_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram539_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_8_gram539_run8 : Option (Grid 11) := box17503_8_gram539_run8Rows.map Grid.ofRows
private theorem box17503_8_gram539_run8_eq : (box17503_8_gram539_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_8_gram539_run8 := by decide +kernel

private theorem box17503_8_gram539_run : box17503_8_gram537_right.bind (run row17503Orientation.signs 12 0x809490a2905292a121a0a28582a0a9809580a25050a8a041) = box17503_8_gram539_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a28582a0a9809580a25050a8a041 box17503_8_gram539_run0_eq (box17503_8_gram539_run8_eq)

def box17503_8_gram539 : Tree 11 := .close 12 0x809490a2905292a121a0a28582a0a9809580a25050a8a041
private theorem box17503_8_gram539_checked : box17503_8_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram537_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram539_run (by decide +kernel)

def box17503_8_gram537 : Tree 11 := .split 5 0x90814081918484a0a081 1 10 (160217974637284) box17503_8_gram538 box17503_8_gram539
private theorem box17503_8_gram537_checked : box17503_8_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram537_run box17503_8_gram537_left_eq box17503_8_gram537_right_eq box17503_8_gram538_checked box17503_8_gram539_checked

def box17503_8_gram533 : Tree 11 := .split 7 0x904191a4a981408191a484a18031 8 10 (-109726581454584) box17503_8_gram534 box17503_8_gram537
private theorem box17503_8_gram533_checked : box17503_8_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram529_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram533_run box17503_8_gram533_left_eq box17503_8_gram533_right_eq box17503_8_gram534_checked box17503_8_gram537_checked

def box17503_8_gram529 : Tree 11 := .split 0 0x0 1 8 (75712822480597) box17503_8_gram530 box17503_8_gram533
private theorem box17503_8_gram529_checked : box17503_8_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram521_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram529_run box17503_8_gram529_left_eq box17503_8_gram529_right_eq box17503_8_gram530_checked box17503_8_gram533_checked

def box17503_8_gram521 : Tree 11 := .split 0 0x0 8 10 (-122349429750259) box17503_8_gram522 box17503_8_gram529
theorem box17503_8_gram521_checked : box17503_8_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram520_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram521_run box17503_8_gram521_left_eq box17503_8_gram521_right_eq box17503_8_gram522_checked box17503_8_gram529_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
