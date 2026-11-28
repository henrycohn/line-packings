module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram442_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram454_run0 : Option (Grid 11) := box17503_6_gram454_run0Rows.map Grid.ofRows
private theorem box17503_6_gram454_run0_eq : (box17503_6_gram442_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram454_run0 := by decide +kernel

private theorem box17503_6_gram454_run : box17503_6_gram442_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram454_run0 :=
  box17503_6_gram454_run0_eq

private def box17503_6_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram454_run0 0 0 1 10 (171787356780042) false).map Grid.toRows)
private def box17503_6_gram454_left : Option (Grid 11) := box17503_6_gram454_leftRows.map Grid.ofRows
private theorem box17503_6_gram454_left_eq : splitChild? row17503Orientation.signs box17503_6_gram454_run0 0 0 1 10 (171787356780042) false = box17503_6_gram454_left := by decide +kernel

private def box17503_6_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram454_run0 0 0 1 10 (171787356780042) true).map Grid.toRows)
private def box17503_6_gram454_right : Option (Grid 11) := box17503_6_gram454_rightRows.map Grid.ofRows
private theorem box17503_6_gram454_right_eq : splitChild? row17503Orientation.signs box17503_6_gram454_run0 0 0 1 10 (171787356780042) true = box17503_6_gram454_right := by decide +kernel

private def box17503_6_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram454_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_6_gram455_run0 : Option (Grid 11) := box17503_6_gram455_run0Rows.map Grid.ofRows
private theorem box17503_6_gram455_run0_eq : (box17503_6_gram454_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_6_gram455_run0 := by decide +kernel

private theorem box17503_6_gram455_run : box17503_6_gram454_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_6_gram455_run0 :=
  box17503_6_gram455_run0_eq

private def box17503_6_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram455_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram455_left : Option (Grid 11) := box17503_6_gram455_leftRows.map Grid.ofRows
private theorem box17503_6_gram455_left_eq : splitChild? row17503Orientation.signs box17503_6_gram455_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram455_left := by decide +kernel

private def box17503_6_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram455_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram455_right : Option (Grid 11) := box17503_6_gram455_rightRows.map Grid.ofRows
private theorem box17503_6_gram455_right_eq : splitChild? row17503Orientation.signs box17503_6_gram455_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram455_right := by decide +kernel

private def box17503_6_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram455_left.bind (run row17503Orientation.signs 7 0x91a4a981408182a5a28591a484a1))).map Grid.toRows)
private def box17503_6_gram456_run0 : Option (Grid 11) := box17503_6_gram456_run0Rows.map Grid.ofRows
private theorem box17503_6_gram456_run0_eq : (box17503_6_gram455_left.bind (run row17503Orientation.signs 7 0x91a4a981408182a5a28591a484a1)) = box17503_6_gram456_run0 := by decide +kernel

private theorem box17503_6_gram456_run : box17503_6_gram455_left.bind (run row17503Orientation.signs 7 0x91a4a981408182a5a28591a484a1) = box17503_6_gram456_run0 :=
  box17503_6_gram456_run0_eq

private def box17503_6_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram456_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram456_left : Option (Grid 11) := box17503_6_gram456_leftRows.map Grid.ofRows
private theorem box17503_6_gram456_left_eq : splitChild? row17503Orientation.signs box17503_6_gram456_run0 0 0 1 8 (74008417333978) false = box17503_6_gram456_left := by decide +kernel

private def box17503_6_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram456_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram456_right : Option (Grid 11) := box17503_6_gram456_rightRows.map Grid.ofRows
private theorem box17503_6_gram456_right_eq : splitChild? row17503Orientation.signs box17503_6_gram456_run0 0 0 1 8 (74008417333978) true = box17503_6_gram456_right := by decide +kernel

private def box17503_6_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram456_left.bind (run row17503Orientation.signs 8 0x428092a491a4428142a1a980421051834081218053a884a1a381908190418031))).map Grid.toRows)
private def box17503_6_gram457_run0 : Option (Grid 11) := box17503_6_gram457_run0Rows.map Grid.ofRows
private theorem box17503_6_gram457_run0_eq : (box17503_6_gram456_left.bind (run row17503Orientation.signs 8 0x428092a491a4428142a1a980421051834081218053a884a1a381908190418031)) = box17503_6_gram457_run0 := by decide +kernel

private def box17503_6_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram457_run0.bind (run row17503Orientation.signs 8 0x428092a491a4428142a1a98042105183))).map Grid.toRows)
private def box17503_6_gram457_run8 : Option (Grid 11) := box17503_6_gram457_run8Rows.map Grid.ofRows
private theorem box17503_6_gram457_run8_eq : (box17503_6_gram457_run0.bind (run row17503Orientation.signs 8 0x428092a491a4428142a1a98042105183)) = box17503_6_gram457_run8 := by decide +kernel

private theorem box17503_6_gram457_run : box17503_6_gram456_left.bind (run row17503Orientation.signs 16 0x428092a491a4428142a1a980421051834081218053a884a1a381908190418031) = box17503_6_gram457_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x428092a491a4428142a1a980421051834081218053a884a1a381908190418031 box17503_6_gram457_run0_eq (box17503_6_gram457_run8_eq)

private def box17503_6_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram457_run8 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram457_left : Option (Grid 11) := box17503_6_gram457_leftRows.map Grid.ofRows
private theorem box17503_6_gram457_left_eq : splitChild? row17503Orientation.signs box17503_6_gram457_run8 0 0 1 10 (159067640473903) false = box17503_6_gram457_left := by decide +kernel

private def box17503_6_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram457_run8 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram457_right : Option (Grid 11) := box17503_6_gram457_rightRows.map Grid.ofRows
private theorem box17503_6_gram457_right_eq : splitChild? row17503Orientation.signs box17503_6_gram457_run8 0 0 1 10 (159067640473903) true = box17503_6_gram457_right := by decide +kernel

private def box17503_6_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram457_left.bind (run row17503Orientation.signs 8 0x812021989184928184a082a02180a285825484a154a140a1a081a041))).map Grid.toRows)
private def box17503_6_gram458_run0 : Option (Grid 11) := box17503_6_gram458_run0Rows.map Grid.ofRows
private theorem box17503_6_gram458_run0_eq : (box17503_6_gram457_left.bind (run row17503Orientation.signs 8 0x812021989184928184a082a02180a285825484a154a140a1a081a041)) = box17503_6_gram458_run0 := by decide +kernel

private def box17503_6_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram458_run0.bind (run row17503Orientation.signs 6 0x812021989184928184a082a0))).map Grid.toRows)
private def box17503_6_gram458_run8 : Option (Grid 11) := box17503_6_gram458_run8Rows.map Grid.ofRows
private theorem box17503_6_gram458_run8_eq : (box17503_6_gram458_run0.bind (run row17503Orientation.signs 6 0x812021989184928184a082a0)) = box17503_6_gram458_run8 := by decide +kernel

private theorem box17503_6_gram458_run : box17503_6_gram457_left.bind (run row17503Orientation.signs 14 0x812021989184928184a082a02180a285825484a154a140a1a081a041) = box17503_6_gram458_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x812021989184928184a082a02180a285825484a154a140a1a081a041 box17503_6_gram458_run0_eq (box17503_6_gram458_run8_eq)

def box17503_6_gram458 : Tree 11 := .close 14 0x812021989184928184a082a02180a285825484a154a140a1a081a041
private theorem box17503_6_gram458_checked : box17503_6_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram457_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram458_run (by decide +kernel)

private def box17503_6_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram457_right.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a4905292819081408184a082a0a980958050a891a4a081a041))).map Grid.toRows)
private def box17503_6_gram459_run0 : Option (Grid 11) := box17503_6_gram459_run0Rows.map Grid.ofRows
private theorem box17503_6_gram459_run0_eq : (box17503_6_gram457_right.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a4905292819081408184a082a0a980958050a891a4a081a041)) = box17503_6_gram459_run0 := by decide +kernel

private def box17503_6_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram459_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a49052928190814081))).map Grid.toRows)
private def box17503_6_gram459_run8 : Option (Grid 11) := box17503_6_gram459_run8Rows.map Grid.ofRows
private theorem box17503_6_gram459_run8_eq : (box17503_6_gram459_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a49052928190814081)) = box17503_6_gram459_run8 := by decide +kernel

private def box17503_6_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram459_run8.bind (run row17503Orientation.signs 3 0xa92191802180))).map Grid.toRows)
private def box17503_6_gram459_run16 : Option (Grid 11) := box17503_6_gram459_run16Rows.map Grid.ofRows
private theorem box17503_6_gram459_run16_eq : (box17503_6_gram459_run8.bind (run row17503Orientation.signs 3 0xa92191802180)) = box17503_6_gram459_run16 := by decide +kernel

private theorem box17503_6_gram459_run : box17503_6_gram457_right.bind (run row17503Orientation.signs 19 0xa92191802180a940a920a28591a4905292819081408184a082a0a980958050a891a4a081a041) = box17503_6_gram459_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa92191802180a940a920a28591a4905292819081408184a082a0a980958050a891a4a081a041 box17503_6_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa92191802180a940a920a28591a49052928190814081 box17503_6_gram459_run8_eq (box17503_6_gram459_run16_eq))

def box17503_6_gram459 : Tree 11 := .close 19 0xa92191802180a940a920a28591a4905292819081408184a082a0a980958050a891a4a081a041
private theorem box17503_6_gram459_checked : box17503_6_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram457_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram459_run (by decide +kernel)

def box17503_6_gram457 : Tree 11 := .split 16 0x428092a491a4428142a1a980421051834081218053a884a1a381908190418031 1 10 (159067640473903) box17503_6_gram458 box17503_6_gram459
private theorem box17503_6_gram457_checked : box17503_6_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram456_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram457_run box17503_6_gram457_left_eq box17503_6_gram457_right_eq box17503_6_gram458_checked box17503_6_gram459_checked

private def box17503_6_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram456_right.bind (run row17503Orientation.signs 8 0x823132102180a28590818231321040819041218091a484a1a98140818031))).map Grid.toRows)
private def box17503_6_gram460_run0 : Option (Grid 11) := box17503_6_gram460_run0Rows.map Grid.ofRows
private theorem box17503_6_gram460_run0_eq : (box17503_6_gram456_right.bind (run row17503Orientation.signs 8 0x823132102180a28590818231321040819041218091a484a1a98140818031)) = box17503_6_gram460_run0 := by decide +kernel

private def box17503_6_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram460_run0.bind (run row17503Orientation.signs 7 0x823132102180a285908182313210))).map Grid.toRows)
private def box17503_6_gram460_run8 : Option (Grid 11) := box17503_6_gram460_run8Rows.map Grid.ofRows
private theorem box17503_6_gram460_run8_eq : (box17503_6_gram460_run0.bind (run row17503Orientation.signs 7 0x823132102180a285908182313210)) = box17503_6_gram460_run8 := by decide +kernel

private theorem box17503_6_gram460_run : box17503_6_gram456_right.bind (run row17503Orientation.signs 15 0x823132102180a28590818231321040819041218091a484a1a98140818031) = box17503_6_gram460_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x823132102180a28590818231321040819041218091a484a1a98140818031 box17503_6_gram460_run0_eq (box17503_6_gram460_run8_eq)

private def box17503_6_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram460_run8 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram460_left : Option (Grid 11) := box17503_6_gram460_leftRows.map Grid.ofRows
private theorem box17503_6_gram460_left_eq : splitChild? row17503Orientation.signs box17503_6_gram460_run8 0 0 1 10 (159067640473903) false = box17503_6_gram460_left := by decide +kernel

private def box17503_6_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram460_run8 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram460_right : Option (Grid 11) := box17503_6_gram460_rightRows.map Grid.ofRows
private theorem box17503_6_gram460_right_eq : splitChild? row17503Orientation.signs box17503_6_gram460_run8 0 0 1 10 (159067640473903) true = box17503_6_gram460_right := by decide +kernel

private def box17503_6_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram460_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a28591a484a192a1a081a0418231a9802180))).map Grid.toRows)
private def box17503_6_gram461_run0 : Option (Grid 11) := box17503_6_gram461_run0Rows.map Grid.ofRows
private theorem box17503_6_gram461_run0_eq : (box17503_6_gram460_left.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a28591a484a192a1a081a0418231a9802180)) = box17503_6_gram461_run0 := by decide +kernel

private def box17503_6_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram461_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a285))).map Grid.toRows)
private def box17503_6_gram461_run8 : Option (Grid 11) := box17503_6_gram461_run8Rows.map Grid.ofRows
private theorem box17503_6_gram461_run8_eq : (box17503_6_gram461_run0.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a285)) = box17503_6_gram461_run8 := by decide +kernel

private def box17503_6_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram461_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a49052))).map Grid.toRows)
private def box17503_6_gram461_run16 : Option (Grid 11) := box17503_6_gram461_run16Rows.map Grid.ofRows
private theorem box17503_6_gram461_run16_eq : (box17503_6_gram461_run8.bind (run row17503Orientation.signs 8 0xa92191802180a940a920a28591a49052)) = box17503_6_gram461_run16 := by decide +kernel

private theorem box17503_6_gram461_run : box17503_6_gram460_left.bind (run row17503Orientation.signs 24 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a28591a484a192a1a081a0418231a9802180) = box17503_6_gram461_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a28591a484a192a1a081a0418231a9802180 box17503_6_gram461_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a285 box17503_6_gram461_run8_eq (box17503_6_gram461_run16_eq))

def box17503_6_gram461 : Tree 11 := .close 24 0xa92191802180a940a920a28591a4905292819081408182a0a980958050a8a28591a484a192a1a081a0418231a9802180
private theorem box17503_6_gram461_checked : box17503_6_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram460_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram461_run (by decide +kernel)

private def box17503_6_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram460_right.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a28591a451a484a154a1a041a321a9802180))).map Grid.toRows)
private def box17503_6_gram462_run0 : Option (Grid 11) := box17503_6_gram462_run0Rows.map Grid.ofRows
private theorem box17503_6_gram462_run0_eq : (box17503_6_gram460_right.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a28591a451a484a154a1a041a321a9802180)) = box17503_6_gram462_run0 := by decide +kernel

private def box17503_6_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run0.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a285))).map Grid.toRows)
private def box17503_6_gram462_run8 : Option (Grid 11) := box17503_6_gram462_run8Rows.map Grid.ofRows
private theorem box17503_6_gram462_run8_eq : (box17503_6_gram462_run0.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a285)) = box17503_6_gram462_run8 := by decide +kernel

private def box17503_6_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run8.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a19381438190814081))).map Grid.toRows)
private def box17503_6_gram462_run16 : Option (Grid 11) := box17503_6_gram462_run16Rows.map Grid.ofRows
private theorem box17503_6_gram462_run16_eq : (box17503_6_gram462_run8.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a19381438190814081)) = box17503_6_gram462_run16 := by decide +kernel

private def box17503_6_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run16.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a253))).map Grid.toRows)
private def box17503_6_gram462_run24 : Option (Grid 11) := box17503_6_gram462_run24Rows.map Grid.ofRows
private theorem box17503_6_gram462_run24_eq : (box17503_6_gram462_run16.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a253)) = box17503_6_gram462_run24 := by decide +kernel

private def box17503_6_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run24.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a2539052))).map Grid.toRows)
private def box17503_6_gram462_run32 : Option (Grid 11) := box17503_6_gram462_run32Rows.map Grid.ofRows
private theorem box17503_6_gram462_run32_eq : (box17503_6_gram462_run24.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a2539052)) = box17503_6_gram462_run32 := by decide +kernel

private def box17503_6_gram462_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run32.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a39052))).map Grid.toRows)
private def box17503_6_gram462_run40 : Option (Grid 11) := box17503_6_gram462_run40Rows.map Grid.ofRows
private theorem box17503_6_gram462_run40_eq : (box17503_6_gram462_run32.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a39052)) = box17503_6_gram462_run40 := by decide +kernel

private def box17503_6_gram462_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run40.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a49052))).map Grid.toRows)
private def box17503_6_gram462_run48 : Option (Grid 11) := box17503_6_gram462_run48Rows.map Grid.ofRows
private theorem box17503_6_gram462_run48_eq : (box17503_6_gram462_run40.bind (run row17503Orientation.signs 8 0x82919231823191802130321032a921a991a49052)) = box17503_6_gram462_run48 := by decide +kernel

private def box17503_6_gram462_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram462_run48.bind (run row17503Orientation.signs 2 0x82919231))).map Grid.toRows)
private def box17503_6_gram462_run56 : Option (Grid 11) := box17503_6_gram462_run56Rows.map Grid.ofRows
private theorem box17503_6_gram462_run56_eq : (box17503_6_gram462_run48.bind (run row17503Orientation.signs 2 0x82919231)) = box17503_6_gram462_run56 := by decide +kernel

private theorem box17503_6_gram462_run : box17503_6_gram460_right.bind (run row17503Orientation.signs 58 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a28591a451a484a154a1a041a321a9802180) = box17503_6_gram462_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a28591a451a484a154a1a041a321a9802180 box17503_6_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a285 box17503_6_gram462_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a19381438190814081 box17503_6_gram462_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a253 box17503_6_gram462_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a2539052 box17503_6_gram462_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a39052 box17503_6_gram462_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x82919231823191802130321032a921a991a49052 box17503_6_gram462_run48_eq (box17503_6_gram462_run56_eq)))))))

def box17503_6_gram462 : Tree 11 := .close 58 0x82919231823191802130321032a921a991a4905292a19381a941a321918091a495a3905292a1a9419180218050a891a4a253905292a1a041a98053a850a891a495a3a2535043906254a192a193814381908140818231a321a980321053a891a851a8a28591a451a484a154a1a041a321a9802180
private theorem box17503_6_gram462_checked : box17503_6_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram460_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram462_run (by decide +kernel)

def box17503_6_gram460 : Tree 11 := .split 15 0x823132102180a28590818231321040819041218091a484a1a98140818031 1 10 (159067640473903) box17503_6_gram461 box17503_6_gram462
private theorem box17503_6_gram460_checked : box17503_6_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram456_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram460_run box17503_6_gram460_left_eq box17503_6_gram460_right_eq box17503_6_gram461_checked box17503_6_gram462_checked

def box17503_6_gram456 : Tree 11 := .split 7 0x91a4a981408182a5a28591a484a1 1 8 (74008417333978) box17503_6_gram457 box17503_6_gram460
private theorem box17503_6_gram456_checked : box17503_6_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram456_run box17503_6_gram456_left_eq box17503_6_gram456_right_eq box17503_6_gram457_checked box17503_6_gram460_checked

private theorem box17503_6_gram463_run : box17503_6_gram455_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram455_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram455_right

private def box17503_6_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram455_right 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram463_left : Option (Grid 11) := box17503_6_gram463_leftRows.map Grid.ofRows
private theorem box17503_6_gram463_left_eq : splitChild? row17503Orientation.signs box17503_6_gram455_right 0 0 1 8 (74008417333978) false = box17503_6_gram463_left := by decide +kernel

private def box17503_6_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram455_right 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram463_right : Option (Grid 11) := box17503_6_gram463_rightRows.map Grid.ofRows
private theorem box17503_6_gram463_right_eq : splitChild? row17503Orientation.signs box17503_6_gram455_right 0 0 1 8 (74008417333978) true = box17503_6_gram463_right := by decide +kernel

private def box17503_6_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram463_left.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a25050a890a440a1a381a081708187318031))).map Grid.toRows)
private def box17503_6_gram464_run0 : Option (Grid 11) := box17503_6_gram464_run0Rows.map Grid.ofRows
private theorem box17503_6_gram464_run0_eq : (box17503_6_gram463_left.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a25050a890a440a1a381a081708187318031)) = box17503_6_gram464_run0 := by decide +kernel

private def box17503_6_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram464_run0.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a250))).map Grid.toRows)
private def box17503_6_gram464_run8 : Option (Grid 11) := box17503_6_gram464_run8Rows.map Grid.ofRows
private theorem box17503_6_gram464_run8_eq : (box17503_6_gram464_run0.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a250)) = box17503_6_gram464_run8 := by decide +kernel

private def box17503_6_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram464_run8.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084))).map Grid.toRows)
private def box17503_6_gram464_run16 : Option (Grid 11) := box17503_6_gram464_run16Rows.map Grid.ofRows
private theorem box17503_6_gram464_run16_eq : (box17503_6_gram464_run8.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084)) = box17503_6_gram464_run16 := by decide +kernel

private def box17503_6_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram464_run16.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a0))).map Grid.toRows)
private def box17503_6_gram464_run24 : Option (Grid 11) := box17503_6_gram464_run24Rows.map Grid.ofRows
private theorem box17503_6_gram464_run24_eq : (box17503_6_gram464_run16.bind (run row17503Orientation.signs 8 0xa0929052928190819271923182a032a0)) = box17503_6_gram464_run24 := by decide +kernel

private theorem box17503_6_gram464_run : box17503_6_gram463_left.bind (run row17503Orientation.signs 32 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a25050a890a440a1a381a081708187318031) = box17503_6_gram464_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a25050a890a440a1a381a081708187318031 box17503_6_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a250 box17503_6_gram464_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084 box17503_6_gram464_run16_eq (box17503_6_gram464_run24_eq)))

def box17503_6_gram464 : Tree 11 := .close 32 0xa0929052928190819271923182a032a021a09580a9409076a285938491849084605297814381408184a082a0a980a25050a890a440a1a381a081708187318031
private theorem box17503_6_gram464_checked : box17503_6_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram463_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram464_run (by decide +kernel)

private def box17503_6_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram463_right.bind (run row17503Orientation.signs 8 0x904191a4a981408191a484a1a9818031))).map Grid.toRows)
private def box17503_6_gram465_run0 : Option (Grid 11) := box17503_6_gram465_run0Rows.map Grid.ofRows
private theorem box17503_6_gram465_run0_eq : (box17503_6_gram463_right.bind (run row17503Orientation.signs 8 0x904191a4a981408191a484a1a9818031)) = box17503_6_gram465_run0 := by decide +kernel

private theorem box17503_6_gram465_run : box17503_6_gram463_right.bind (run row17503Orientation.signs 8 0x904191a4a981408191a484a1a9818031) = box17503_6_gram465_run0 :=
  box17503_6_gram465_run0_eq

private def box17503_6_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram465_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram465_left : Option (Grid 11) := box17503_6_gram465_leftRows.map Grid.ofRows
private theorem box17503_6_gram465_left_eq : splitChild? row17503Orientation.signs box17503_6_gram465_run0 0 0 1 10 (159067640473903) false = box17503_6_gram465_left := by decide +kernel

private def box17503_6_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram465_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram465_right : Option (Grid 11) := box17503_6_gram465_rightRows.map Grid.ofRows
private theorem box17503_6_gram465_right_eq : splitChild? row17503Orientation.signs box17503_6_gram465_run0 0 0 1 10 (159067640473903) true = box17503_6_gram465_right := by decide +kernel

private def box17503_6_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram465_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_6_gram466_run0 : Option (Grid 11) := box17503_6_gram466_run0Rows.map Grid.ofRows
private theorem box17503_6_gram466_run0_eq : (box17503_6_gram465_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_6_gram466_run0 := by decide +kernel

private theorem box17503_6_gram466_run : box17503_6_gram465_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_6_gram466_run0 :=
  box17503_6_gram466_run0_eq

private def box17503_6_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram466_run0 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram466_left : Option (Grid 11) := box17503_6_gram466_leftRows.map Grid.ofRows
private theorem box17503_6_gram466_left_eq : splitChild? row17503Orientation.signs box17503_6_gram466_run0 0 0 8 10 (-108188775249351) false = box17503_6_gram466_left := by decide +kernel

private def box17503_6_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram466_run0 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram466_right : Option (Grid 11) := box17503_6_gram466_rightRows.map Grid.ofRows
private theorem box17503_6_gram466_right_eq : splitChild? row17503Orientation.signs box17503_6_gram466_run0 0 0 8 10 (-108188775249351) true = box17503_6_gram466_right := by decide +kernel

private def box17503_6_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram466_left.bind (run row17503Orientation.signs 8 0x905292a1a9219580218021308210321021a9a28591849084408184a082a0a98050a882a5a2859084408184a0))).map Grid.toRows)
private def box17503_6_gram467_run0 : Option (Grid 11) := box17503_6_gram467_run0Rows.map Grid.ofRows
private theorem box17503_6_gram467_run0_eq : (box17503_6_gram466_left.bind (run row17503Orientation.signs 8 0x905292a1a9219580218021308210321021a9a28591849084408184a082a0a98050a882a5a2859084408184a0)) = box17503_6_gram467_run0 := by decide +kernel

private def box17503_6_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram467_run0.bind (run row17503Orientation.signs 8 0x905292a1a9219580218021308210321021a9a28591849084408184a0))).map Grid.toRows)
private def box17503_6_gram467_run8 : Option (Grid 11) := box17503_6_gram467_run8Rows.map Grid.ofRows
private theorem box17503_6_gram467_run8_eq : (box17503_6_gram467_run0.bind (run row17503Orientation.signs 8 0x905292a1a9219580218021308210321021a9a28591849084408184a0)) = box17503_6_gram467_run8 := by decide +kernel

private def box17503_6_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram467_run8.bind (run row17503Orientation.signs 6 0x905292a1a921958021802130))).map Grid.toRows)
private def box17503_6_gram467_run16 : Option (Grid 11) := box17503_6_gram467_run16Rows.map Grid.ofRows
private theorem box17503_6_gram467_run16_eq : (box17503_6_gram467_run8.bind (run row17503Orientation.signs 6 0x905292a1a921958021802130)) = box17503_6_gram467_run16 := by decide +kernel

private theorem box17503_6_gram467_run : box17503_6_gram466_left.bind (run row17503Orientation.signs 22 0x905292a1a9219580218021308210321021a9a28591849084408184a082a0a98050a882a5a2859084408184a0) = box17503_6_gram467_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a1a9219580218021308210321021a9a28591849084408184a082a0a98050a882a5a2859084408184a0 box17503_6_gram467_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a9219580218021308210321021a9a28591849084408184a0 box17503_6_gram467_run8_eq (box17503_6_gram467_run16_eq))

def box17503_6_gram467 : Tree 11 := .close 22 0x905292a1a9219580218021308210321021a9a28591849084408184a082a0a98050a882a5a2859084408184a0
private theorem box17503_6_gram467_checked : box17503_6_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram466_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram467_run (by decide +kernel)

private def box17503_6_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram466_right.bind (run row17503Orientation.signs 8 0xa291a98121a021a9a285918484a082a0a980a25050a89084a081408184a0))).map Grid.toRows)
private def box17503_6_gram468_run0 : Option (Grid 11) := box17503_6_gram468_run0Rows.map Grid.ofRows
private theorem box17503_6_gram468_run0_eq : (box17503_6_gram466_right.bind (run row17503Orientation.signs 8 0xa291a98121a021a9a285918484a082a0a980a25050a89084a081408184a0)) = box17503_6_gram468_run0 := by decide +kernel

private def box17503_6_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram468_run0.bind (run row17503Orientation.signs 7 0xa291a98121a021a9a285918484a0))).map Grid.toRows)
private def box17503_6_gram468_run8 : Option (Grid 11) := box17503_6_gram468_run8Rows.map Grid.ofRows
private theorem box17503_6_gram468_run8_eq : (box17503_6_gram468_run0.bind (run row17503Orientation.signs 7 0xa291a98121a021a9a285918484a0)) = box17503_6_gram468_run8 := by decide +kernel

private theorem box17503_6_gram468_run : box17503_6_gram466_right.bind (run row17503Orientation.signs 15 0xa291a98121a021a9a285918484a082a0a980a25050a89084a081408184a0) = box17503_6_gram468_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa291a98121a021a9a285918484a082a0a980a25050a89084a081408184a0 box17503_6_gram468_run0_eq (box17503_6_gram468_run8_eq)

def box17503_6_gram468 : Tree 11 := .close 15 0xa291a98121a021a9a285918484a082a0a980a25050a89084a081408184a0
private theorem box17503_6_gram468_checked : box17503_6_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram466_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram468_run (by decide +kernel)

def box17503_6_gram466 : Tree 11 := .split 1 0xa081 8 10 (-108188775249351) box17503_6_gram467 box17503_6_gram468
private theorem box17503_6_gram466_checked : box17503_6_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram465_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram466_run box17503_6_gram466_left_eq box17503_6_gram466_right_eq box17503_6_gram467_checked box17503_6_gram468_checked

private def box17503_6_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram465_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0a28591a482a0a980a25050a8a081a041))).map Grid.toRows)
private def box17503_6_gram469_run0 : Option (Grid 11) := box17503_6_gram469_run0Rows.map Grid.ofRows
private theorem box17503_6_gram469_run0_eq : (box17503_6_gram465_right.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0a28591a482a0a980a25050a8a081a041)) = box17503_6_gram469_run0 := by decide +kernel

private def box17503_6_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram469_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0))).map Grid.toRows)
private def box17503_6_gram469_run8 : Option (Grid 11) := box17503_6_gram469_run8Rows.map Grid.ofRows
private theorem box17503_6_gram469_run8_eq : (box17503_6_gram469_run0.bind (run row17503Orientation.signs 8 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0)) = box17503_6_gram469_run8 := by decide +kernel

private def box17503_6_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram469_run8.bind (run row17503Orientation.signs 5 0x90a2905292a19081a941))).map Grid.toRows)
private def box17503_6_gram469_run16 : Option (Grid 11) := box17503_6_gram469_run16Rows.map Grid.ofRows
private theorem box17503_6_gram469_run16_eq : (box17503_6_gram469_run8.bind (run row17503Orientation.signs 5 0x90a2905292a19081a941)) = box17503_6_gram469_run16 := by decide +kernel

private theorem box17503_6_gram469_run : box17503_6_gram465_right.bind (run row17503Orientation.signs 21 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0a28591a482a0a980a25050a8a081a041) = box17503_6_gram469_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0a28591a482a0a980a25050a8a081a041 box17503_6_gram469_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0 box17503_6_gram469_run8_eq (box17503_6_gram469_run16_eq))

def box17503_6_gram469 : Tree 11 := .close 21 0x90a2905292a19081a94191a491a221a0a9809580a285908182a0a28591a482a0a980a25050a8a081a041
private theorem box17503_6_gram469_checked : box17503_6_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram465_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram469_run (by decide +kernel)

def box17503_6_gram465 : Tree 11 := .split 8 0x904191a4a981408191a484a1a9818031 1 10 (159067640473903) box17503_6_gram466 box17503_6_gram469
private theorem box17503_6_gram465_checked : box17503_6_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram463_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram465_run box17503_6_gram465_left_eq box17503_6_gram465_right_eq box17503_6_gram466_checked box17503_6_gram469_checked

def box17503_6_gram463 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram464 box17503_6_gram465
private theorem box17503_6_gram463_checked : box17503_6_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram463_run box17503_6_gram463_left_eq box17503_6_gram463_right_eq box17503_6_gram464_checked box17503_6_gram465_checked

def box17503_6_gram455 : Tree 11 := .split 1 0x51a4 8 10 (-120908491555489) box17503_6_gram456 box17503_6_gram463
private theorem box17503_6_gram455_checked : box17503_6_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram454_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram455_run box17503_6_gram455_left_eq box17503_6_gram455_right_eq box17503_6_gram456_checked box17503_6_gram463_checked

private def box17503_6_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram454_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_6_gram470_run0 : Option (Grid 11) := box17503_6_gram470_run0Rows.map Grid.ofRows
private theorem box17503_6_gram470_run0_eq : (box17503_6_gram454_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_6_gram470_run0 := by decide +kernel

private theorem box17503_6_gram470_run : box17503_6_gram454_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_6_gram470_run0 :=
  box17503_6_gram470_run0_eq

private def box17503_6_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram470_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram470_left : Option (Grid 11) := box17503_6_gram470_leftRows.map Grid.ofRows
private theorem box17503_6_gram470_left_eq : splitChild? row17503Orientation.signs box17503_6_gram470_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram470_left := by decide +kernel

private def box17503_6_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram470_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram470_right : Option (Grid 11) := box17503_6_gram470_rightRows.map Grid.ofRows
private theorem box17503_6_gram470_right_eq : splitChild? row17503Orientation.signs box17503_6_gram470_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram470_right := by decide +kernel

private def box17503_6_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram470_left.bind (run row17503Orientation.signs 8 0x904191a4a981408182a5a28591a484a1))).map Grid.toRows)
private def box17503_6_gram471_run0 : Option (Grid 11) := box17503_6_gram471_run0Rows.map Grid.ofRows
private theorem box17503_6_gram471_run0_eq : (box17503_6_gram470_left.bind (run row17503Orientation.signs 8 0x904191a4a981408182a5a28591a484a1)) = box17503_6_gram471_run0 := by decide +kernel

private theorem box17503_6_gram471_run : box17503_6_gram470_left.bind (run row17503Orientation.signs 8 0x904191a4a981408182a5a28591a484a1) = box17503_6_gram471_run0 :=
  box17503_6_gram471_run0_eq

private def box17503_6_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram471_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram471_left : Option (Grid 11) := box17503_6_gram471_leftRows.map Grid.ofRows
private theorem box17503_6_gram471_left_eq : splitChild? row17503Orientation.signs box17503_6_gram471_run0 0 0 1 8 (74008417333978) false = box17503_6_gram471_left := by decide +kernel

private def box17503_6_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram471_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram471_right : Option (Grid 11) := box17503_6_gram471_rightRows.map Grid.ofRows
private theorem box17503_6_gram471_right_eq : splitChild? row17503Orientation.signs box17503_6_gram471_run0 0 0 1 8 (74008417333978) true = box17503_6_gram471_right := by decide +kernel

private def box17503_6_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram471_left.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a3212180321053a891a484a1a981a381708180312180))).map Grid.toRows)
private def box17503_6_gram472_run0 : Option (Grid 11) := box17503_6_gram472_run0Rows.map Grid.ofRows
private theorem box17503_6_gram472_run0_eq : (box17503_6_gram471_left.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a3212180321053a891a484a1a981a381708180312180)) = box17503_6_gram472_run0 := by decide +kernel

private def box17503_6_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run0.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a32121803210))).map Grid.toRows)
private def box17503_6_gram472_run8 : Option (Grid 11) := box17503_6_gram472_run8Rows.map Grid.ofRows
private theorem box17503_6_gram472_run8_eq : (box17503_6_gram472_run0.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a32121803210)) = box17503_6_gram472_run8 := by decide +kernel

private def box17503_6_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run8.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3))).map Grid.toRows)
private def box17503_6_gram472_run16 : Option (Grid 11) := box17503_6_gram472_run16Rows.map Grid.ofRows
private theorem box17503_6_gram472_run16_eq : (box17503_6_gram472_run8.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3)) = box17503_6_gram472_run16 := by decide +kernel

private def box17503_6_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run16.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a1))).map Grid.toRows)
private def box17503_6_gram472_run24 : Option (Grid 11) := box17503_6_gram472_run24Rows.map Grid.ofRows
private theorem box17503_6_gram472_run24_eq : (box17503_6_gram472_run16.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a1)) = box17503_6_gram472_run24 := by decide +kernel

private def box17503_6_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run24.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083))).map Grid.toRows)
private def box17503_6_gram472_run32 : Option (Grid 11) := box17503_6_gram472_run32Rows.map Grid.ofRows
private theorem box17503_6_gram472_run32_eq : (box17503_6_gram472_run24.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083)) = box17503_6_gram472_run32 := by decide +kernel

private def box17503_6_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run32.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a321))).map Grid.toRows)
private def box17503_6_gram472_run40 : Option (Grid 11) := box17503_6_gram472_run40Rows.map Grid.ofRows
private theorem box17503_6_gram472_run40_eq : (box17503_6_gram472_run32.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a321)) = box17503_6_gram472_run40 := by decide +kernel

private def box17503_6_gram472_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run40.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a9809180))).map Grid.toRows)
private def box17503_6_gram472_run48 : Option (Grid 11) := box17503_6_gram472_run48Rows.map Grid.ofRows
private theorem box17503_6_gram472_run48_eq : (box17503_6_gram472_run40.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a9809180)) = box17503_6_gram472_run48 := by decide +kernel

private def box17503_6_gram472_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run48.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a3))).map Grid.toRows)
private def box17503_6_gram472_run56 : Option (Grid 11) := box17503_6_gram472_run56Rows.map Grid.ofRows
private theorem box17503_6_gram472_run56_eq : (box17503_6_gram472_run48.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a3)) = box17503_6_gram472_run56 := by decide +kernel

private def box17503_6_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run56.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a94184909180))).map Grid.toRows)
private def box17503_6_gram472_run64 : Option (Grid 11) := box17503_6_gram472_run64Rows.map Grid.ofRows
private theorem box17503_6_gram472_run64_eq : (box17503_6_gram472_run56.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a94184909180)) = box17503_6_gram472_run64 := by decide +kernel

private def box17503_6_gram472_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run64.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a285))).map Grid.toRows)
private def box17503_6_gram472_run72 : Option (Grid 11) := box17503_6_gram472_run72Rows.map Grid.ofRows
private theorem box17503_6_gram472_run72_eq : (box17503_6_gram472_run64.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a285)) = box17503_6_gram472_run72 := by decide +kernel

private def box17503_6_gram472_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run72.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261))).map Grid.toRows)
private def box17503_6_gram472_run80 : Option (Grid 11) := box17503_6_gram472_run80Rows.map Grid.ofRows
private theorem box17503_6_gram472_run80_eq : (box17503_6_gram472_run72.bind (run row17503Orientation.signs 8 0x82919231829092809180218082103210219891a491a2905293819281908182717261)) = box17503_6_gram472_run80 := by decide +kernel

private def box17503_6_gram472_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run80.bind (run row17503Orientation.signs 8 0x829192318290928091802180821032102198))).map Grid.toRows)
private def box17503_6_gram472_run88 : Option (Grid 11) := box17503_6_gram472_run88Rows.map Grid.ofRows
private theorem box17503_6_gram472_run88_eq : (box17503_6_gram472_run80.bind (run row17503Orientation.signs 8 0x829192318290928091802180821032102198)) = box17503_6_gram472_run88 := by decide +kernel

private def box17503_6_gram472_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram472_run88.bind (run row17503Orientation.signs 1 0x8291))).map Grid.toRows)
private def box17503_6_gram472_run96 : Option (Grid 11) := box17503_6_gram472_run96Rows.map Grid.ofRows
private theorem box17503_6_gram472_run96_eq : (box17503_6_gram472_run88.bind (run row17503Orientation.signs 1 0x8291)) = box17503_6_gram472_run96 := by decide +kernel

private theorem box17503_6_gram472_run : box17503_6_gram471_left.bind (run row17503Orientation.signs 97 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a3212180321053a891a484a1a981a381708180312180) = box17503_6_gram472_run96 :=
  run_from_eq row17503Orientation.signs 8 89 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a3212180321053a891a484a1a981a381708180312180 box17503_6_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 81 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a32121803210 box17503_6_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 73 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3 box17503_6_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 65 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a1 box17503_6_gram472_run24_eq (run_from_eq row17503Orientation.signs 8 57 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083 box17503_6_gram472_run32_eq (run_from_eq row17503Orientation.signs 8 49 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a321 box17503_6_gram472_run40_eq (run_from_eq row17503Orientation.signs 8 41 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a9809180 box17503_6_gram472_run48_eq (run_from_eq row17503Orientation.signs 8 33 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a3 box17503_6_gram472_run56_eq (run_from_eq row17503Orientation.signs 8 25 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a94184909180 box17503_6_gram472_run64_eq (run_from_eq row17503Orientation.signs 8 17 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a285 box17503_6_gram472_run72_eq (run_from_eq row17503Orientation.signs 8 9 0x82919231829092809180218082103210219891a491a2905293819281908182717261 box17503_6_gram472_run80_eq (run_from_eq row17503Orientation.signs 8 1 0x829192318290928091802180821032102198 box17503_6_gram472_run88_eq (box17503_6_gram472_run96_eq))))))))))))

def box17503_6_gram472 : Tree 11 := .close 97 0x82919231829092809180218082103210219891a491a2905293819281908182717261a941918021808240612072964296a28591a46194905292814081a941849091802180642040818490428091a495a382a39052938192814081a3218490a98091802180321082a39052605292819081a3212180321050a8a28591a495a382a35083a253a3212180321053a882a3a25392a142a1a321a98021804210321053a882a3a253938190814081a071a3212180321053a891a484a1a981a381708180312180
private theorem box17503_6_gram472_checked : box17503_6_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram471_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram472_run (by decide +kernel)

private def box17503_6_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram471_right.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081a321218091a851a891a484a1a9818031))).map Grid.toRows)
private def box17503_6_gram473_run0 : Option (Grid 11) := box17503_6_gram473_run0Rows.map Grid.ofRows
private theorem box17503_6_gram473_run0_eq : (box17503_6_gram471_right.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081a321218091a851a891a484a1a9818031)) = box17503_6_gram473_run0 := by decide +kernel

private def box17503_6_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run0.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081))).map Grid.toRows)
private def box17503_6_gram473_run8 : Option (Grid 11) := box17503_6_gram473_run8Rows.map Grid.ofRows
private theorem box17503_6_gram473_run8_eq : (box17503_6_gram473_run0.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081)) = box17503_6_gram473_run8 := by decide +kernel

private def box17503_6_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run8.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231))).map Grid.toRows)
private def box17503_6_gram473_run16 : Option (Grid 11) := box17503_6_gram473_run16Rows.map Grid.ofRows
private theorem box17503_6_gram473_run16_eq : (box17503_6_gram473_run8.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231)) = box17503_6_gram473_run16 := by decide +kernel

private def box17503_6_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run16.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a321))).map Grid.toRows)
private def box17503_6_gram473_run24 : Option (Grid 11) := box17503_6_gram473_run24Rows.map Grid.ofRows
private theorem box17503_6_gram473_run24_eq : (box17503_6_gram473_run16.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a321)) = box17503_6_gram473_run24 := by decide +kernel

private def box17503_6_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run24.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180))).map Grid.toRows)
private def box17503_6_gram473_run32 : Option (Grid 11) := box17503_6_gram473_run32Rows.map Grid.ofRows
private theorem box17503_6_gram473_run32_eq : (box17503_6_gram473_run24.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180)) = box17503_6_gram473_run32 := by decide +kernel

private def box17503_6_gram473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run32.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8))).map Grid.toRows)
private def box17503_6_gram473_run40 : Option (Grid 11) := box17503_6_gram473_run40Rows.map Grid.ofRows
private theorem box17503_6_gram473_run40_eq : (box17503_6_gram473_run32.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8)) = box17503_6_gram473_run40 := by decide +kernel

private def box17503_6_gram473_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run40.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210))).map Grid.toRows)
private def box17503_6_gram473_run48 : Option (Grid 11) := box17503_6_gram473_run48Rows.map Grid.ofRows
private theorem box17503_6_gram473_run48_eq : (box17503_6_gram473_run40.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210)) = box17503_6_gram473_run48 := by decide +kernel

private def box17503_6_gram473_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run48.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a285))).map Grid.toRows)
private def box17503_6_gram473_run56 : Option (Grid 11) := box17503_6_gram473_run56Rows.map Grid.ofRows
private theorem box17503_6_gram473_run56_eq : (box17503_6_gram473_run48.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a285)) = box17503_6_gram473_run56 := by decide +kernel

private def box17503_6_gram473_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run56.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a3))).map Grid.toRows)
private def box17503_6_gram473_run64 : Option (Grid 11) := box17503_6_gram473_run64Rows.map Grid.ofRows
private theorem box17503_6_gram473_run64_eq : (box17503_6_gram473_run56.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a3)) = box17503_6_gram473_run64 := by decide +kernel

private def box17503_6_gram473_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run64.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281))).map Grid.toRows)
private def box17503_6_gram473_run72 : Option (Grid 11) := box17503_6_gram473_run72Rows.map Grid.ofRows
private theorem box17503_6_gram473_run72_eq : (box17503_6_gram473_run64.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281)) = box17503_6_gram473_run72 := by decide +kernel

private def box17503_6_gram473_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run72.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321))).map Grid.toRows)
private def box17503_6_gram473_run80 : Option (Grid 11) := box17503_6_gram473_run80Rows.map Grid.ofRows
private theorem box17503_6_gram473_run80_eq : (box17503_6_gram473_run72.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321)) = box17503_6_gram473_run80 := by decide +kernel

private def box17503_6_gram473_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run80.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a285))).map Grid.toRows)
private def box17503_6_gram473_run88 : Option (Grid 11) := box17503_6_gram473_run88Rows.map Grid.ofRows
private theorem box17503_6_gram473_run88_eq : (box17503_6_gram473_run80.bind (run row17503Orientation.signs 8 0xa28591a49052a941918091a492a382a390529381a94191802180a285)) = box17503_6_gram473_run88 := by decide +kernel

private def box17503_6_gram473_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_run88.bind (run row17503Orientation.signs 6 0xa28591a49052a941918091a4))).map Grid.toRows)
private def box17503_6_gram473_run96 : Option (Grid 11) := box17503_6_gram473_run96Rows.map Grid.ofRows
private theorem box17503_6_gram473_run96_eq : (box17503_6_gram473_run88.bind (run row17503Orientation.signs 6 0xa28591a49052a941918091a4)) = box17503_6_gram473_run96 := by decide +kernel

private theorem box17503_6_gram473_run : box17503_6_gram471_right.bind (run row17503Orientation.signs 102 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081a321218091a851a891a484a1a9818031) = box17503_6_gram473_run96 :=
  run_from_eq row17503Orientation.signs 8 94 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081a321218091a851a891a484a1a9818031 box17503_6_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 86 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081 box17503_6_gram473_run8_eq (run_from_eq row17503Orientation.signs 8 78 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231 box17503_6_gram473_run16_eq (run_from_eq row17503Orientation.signs 8 70 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a321 box17503_6_gram473_run24_eq (run_from_eq row17503Orientation.signs 8 62 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180 box17503_6_gram473_run32_eq (run_from_eq row17503Orientation.signs 8 54 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8 box17503_6_gram473_run40_eq (run_from_eq row17503Orientation.signs 8 46 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210 box17503_6_gram473_run48_eq (run_from_eq row17503Orientation.signs 8 38 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a285 box17503_6_gram473_run56_eq (run_from_eq row17503Orientation.signs 8 30 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a3 box17503_6_gram473_run64_eq (run_from_eq row17503Orientation.signs 8 22 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281 box17503_6_gram473_run72_eq (run_from_eq row17503Orientation.signs 8 14 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321 box17503_6_gram473_run80_eq (run_from_eq row17503Orientation.signs 8 6 0xa28591a49052a941918091a492a382a390529381a94191802180a285 box17503_6_gram473_run88_eq (box17503_6_gram473_run96_eq))))))))))))

private def box17503_6_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram473_run96 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram473_left : Option (Grid 11) := box17503_6_gram473_leftRows.map Grid.ofRows
private theorem box17503_6_gram473_left_eq : splitChild? row17503Orientation.signs box17503_6_gram473_run96 0 0 1 10 (184507073086180) false = box17503_6_gram473_left := by decide +kernel

private def box17503_6_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram473_run96 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram473_right : Option (Grid 11) := box17503_6_gram473_rightRows.map Grid.ofRows
private theorem box17503_6_gram473_right_eq : splitChild? row17503Orientation.signs box17503_6_gram473_run96 0 0 1 10 (184507073086180) true = box17503_6_gram473_right := by decide +kernel

private def box17503_6_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_left.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a393a2905292a19381a941a32191803210))).map Grid.toRows)
private def box17503_6_gram474_run0 : Option (Grid 11) := box17503_6_gram474_run0Rows.map Grid.ofRows
private theorem box17503_6_gram474_run0_eq : (box17503_6_gram473_left.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a393a2905292a19381a941a32191803210)) = box17503_6_gram474_run0 := by decide +kernel

private def box17503_6_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram474_run0.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3))).map Grid.toRows)
private def box17503_6_gram474_run8 : Option (Grid 11) := box17503_6_gram474_run8Rows.map Grid.ofRows
private theorem box17503_6_gram474_run8_eq : (box17503_6_gram474_run0.bind (run row17503Orientation.signs 8 0x9231932191802130321032a921a9a28591a482a3)) = box17503_6_gram474_run8 := by decide +kernel

private def box17503_6_gram474_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram474_run8.bind (run row17503Orientation.signs 2 0x92319321))).map Grid.toRows)
private def box17503_6_gram474_run16 : Option (Grid 11) := box17503_6_gram474_run16Rows.map Grid.ofRows
private theorem box17503_6_gram474_run16_eq : (box17503_6_gram474_run8.bind (run row17503Orientation.signs 2 0x92319321)) = box17503_6_gram474_run16 := by decide +kernel

private theorem box17503_6_gram474_run : box17503_6_gram473_left.bind (run row17503Orientation.signs 18 0x9231932191802130321032a921a9a28591a482a393a2905292a19381a941a32191803210) = box17503_6_gram474_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9231932191802130321032a921a9a28591a482a393a2905292a19381a941a32191803210 box17503_6_gram474_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9231932191802130321032a921a9a28591a482a3 box17503_6_gram474_run8_eq (box17503_6_gram474_run16_eq))

def box17503_6_gram474 : Tree 11 := .close 18 0x9231932191802130321032a921a9a28591a482a393a2905292a19381a941a32191803210
private theorem box17503_6_gram474_checked : box17503_6_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram474_run (by decide +kernel)

private def box17503_6_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram473_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a3219180))).map Grid.toRows)
private def box17503_6_gram475_run0 : Option (Grid 11) := box17503_6_gram475_run0Rows.map Grid.ofRows
private theorem box17503_6_gram475_run0_eq : (box17503_6_gram473_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a482a39381a941a3219180)) = box17503_6_gram475_run0 := by decide +kernel

private def box17503_6_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram475_run0.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_6_gram475_run8 : Option (Grid 11) := box17503_6_gram475_run8Rows.map Grid.ofRows
private theorem box17503_6_gram475_run8_eq : (box17503_6_gram475_run0.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_6_gram475_run8 := by decide +kernel

private theorem box17503_6_gram475_run : box17503_6_gram473_right.bind (run row17503Orientation.signs 10 0x312032a921a9a28591a482a39381a941a3219180) = box17503_6_gram475_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a28591a482a39381a941a3219180 box17503_6_gram475_run0_eq (box17503_6_gram475_run8_eq)

def box17503_6_gram475 : Tree 11 := .close 10 0x312032a921a9a28591a482a39381a941a3219180
private theorem box17503_6_gram475_checked : box17503_6_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram473_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram475_run (by decide +kernel)

def box17503_6_gram473 : Tree 11 := .split 102 0xa28591a49052a941918091a492a382a390529381a94191802180a28591a492a382a3905293819281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941a321918021803210a28591a482a390529281a941918021803210a28582a390529281a3212180321050a8a28591a482a3a2535043a321a9802180321053a854a382a3a25354a19081a3212180519891a495a382a3a25393819231a980321053a891a4a981938143819081a321218091a851a891a484a1a9818031 1 10 (184507073086180) box17503_6_gram474 box17503_6_gram475
private theorem box17503_6_gram473_checked : box17503_6_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram471_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram473_run box17503_6_gram473_left_eq box17503_6_gram473_right_eq box17503_6_gram474_checked box17503_6_gram475_checked

def box17503_6_gram471 : Tree 11 := .split 8 0x904191a4a981408182a5a28591a484a1 1 8 (74008417333978) box17503_6_gram472 box17503_6_gram473
private theorem box17503_6_gram471_checked : box17503_6_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram470_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram471_run box17503_6_gram471_left_eq box17503_6_gram471_right_eq box17503_6_gram472_checked box17503_6_gram473_checked

private theorem box17503_6_gram476_run : box17503_6_gram470_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram470_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram470_right

private def box17503_6_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram470_right 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram476_left : Option (Grid 11) := box17503_6_gram476_leftRows.map Grid.ofRows
private theorem box17503_6_gram476_left_eq : splitChild? row17503Orientation.signs box17503_6_gram470_right 0 0 1 8 (74008417333978) false = box17503_6_gram476_left := by decide +kernel

private def box17503_6_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram470_right 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram476_right : Option (Grid 11) := box17503_6_gram476_rightRows.map Grid.ofRows
private theorem box17503_6_gram476_right_eq : splitChild? row17503Orientation.signs box17503_6_gram470_right 0 0 1 8 (74008417333978) true = box17503_6_gram476_right := by decide +kernel

private def box17503_6_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram476_left.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a0718431431091a484a1a98197817081408187318031))).map Grid.toRows)
private def box17503_6_gram477_run0 : Option (Grid 11) := box17503_6_gram477_run0Rows.map Grid.ofRows
private theorem box17503_6_gram477_run0_eq : (box17503_6_gram476_left.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a0718431431091a484a1a98197817081408187318031)) = box17503_6_gram477_run0 := by decide +kernel

private def box17503_6_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_run0.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a07184314310))).map Grid.toRows)
private def box17503_6_gram477_run8 : Option (Grid 11) := box17503_6_gram477_run8Rows.map Grid.ofRows
private theorem box17503_6_gram477_run8_eq : (box17503_6_gram477_run0.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a07184314310)) = box17503_6_gram477_run8 := by decide +kernel

private def box17503_6_gram477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_run8.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a250))).map Grid.toRows)
private def box17503_6_gram477_run16 : Option (Grid 11) := box17503_6_gram477_run16Rows.map Grid.ofRows
private theorem box17503_6_gram477_run16_eq : (box17503_6_gram477_run8.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a250)) = box17503_6_gram477_run16 := by decide +kernel

private def box17503_6_gram477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_run16.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a980))).map Grid.toRows)
private def box17503_6_gram477_run24 : Option (Grid 11) := box17503_6_gram477_run24Rows.map Grid.ofRows
private theorem box17503_6_gram477_run24_eq : (box17503_6_gram477_run16.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a980)) = box17503_6_gram477_run24 := by decide +kernel

private def box17503_6_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_run24.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310))).map Grid.toRows)
private def box17503_6_gram477_run32 : Option (Grid 11) := box17503_6_gram477_run32Rows.map Grid.ofRows
private theorem box17503_6_gram477_run32_eq : (box17503_6_gram477_run24.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310)) = box17503_6_gram477_run32 := by decide +kernel

private def box17503_6_gram477_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_run32.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a980))).map Grid.toRows)
private def box17503_6_gram477_run40 : Option (Grid 11) := box17503_6_gram477_run40Rows.map Grid.ofRows
private theorem box17503_6_gram477_run40_eq : (box17503_6_gram477_run32.bind (run row17503Orientation.signs 8 0x907691a4978143814081843184a0a980)) = box17503_6_gram477_run40 := by decide +kernel

private theorem box17503_6_gram477_run : box17503_6_gram476_left.bind (run row17503Orientation.signs 48 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a0718431431091a484a1a98197817081408187318031) = box17503_6_gram477_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a0718431431091a484a1a98197817081408187318031 box17503_6_gram477_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a07184314310 box17503_6_gram477_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a250 box17503_6_gram477_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a980 box17503_6_gram477_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x907691a4978143814081843184a0a9804310321090814081843184a021804310 box17503_6_gram477_run32_eq (box17503_6_gram477_run40_eq)))))

private def box17503_6_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram477_run40 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram477_left : Option (Grid 11) := box17503_6_gram477_leftRows.map Grid.ofRows
private theorem box17503_6_gram477_left_eq : splitChild? row17503Orientation.signs box17503_6_gram477_run40 0 0 1 10 (184507073086180) false = box17503_6_gram477_left := by decide +kernel

private def box17503_6_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram477_run40 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram477_right : Option (Grid 11) := box17503_6_gram477_rightRows.map Grid.ofRows
private theorem box17503_6_gram477_right_eq : splitChild? row17503Orientation.signs box17503_6_gram477_run40 0 0 1 10 (184507073086180) true = box17503_6_gram477_right := by decide +kernel

private def box17503_6_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_left.bind (run row17503Orientation.signs 8 0x908490a290529281408184a021a09580a940a92092a140a1a081))).map Grid.toRows)
private def box17503_6_gram478_run0 : Option (Grid 11) := box17503_6_gram478_run0Rows.map Grid.ofRows
private theorem box17503_6_gram478_run0_eq : (box17503_6_gram477_left.bind (run row17503Orientation.signs 8 0x908490a290529281408184a021a09580a940a92092a140a1a081)) = box17503_6_gram478_run0 := by decide +kernel

private def box17503_6_gram478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram478_run0.bind (run row17503Orientation.signs 5 0x908490a2905292814081))).map Grid.toRows)
private def box17503_6_gram478_run8 : Option (Grid 11) := box17503_6_gram478_run8Rows.map Grid.ofRows
private theorem box17503_6_gram478_run8_eq : (box17503_6_gram478_run0.bind (run row17503Orientation.signs 5 0x908490a2905292814081)) = box17503_6_gram478_run8 := by decide +kernel

private theorem box17503_6_gram478_run : box17503_6_gram477_left.bind (run row17503Orientation.signs 13 0x908490a290529281408184a021a09580a940a92092a140a1a081) = box17503_6_gram478_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x908490a290529281408184a021a09580a940a92092a140a1a081 box17503_6_gram478_run0_eq (box17503_6_gram478_run8_eq)

def box17503_6_gram478 : Tree 11 := .close 13 0x908490a290529281408184a021a09580a940a92092a140a1a081
private theorem box17503_6_gram478_checked : box17503_6_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram477_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram478_run (by decide +kernel)

private def box17503_6_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram477_right.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a2938143814081a341a041843184a042a0a9804310))).map Grid.toRows)
private def box17503_6_gram479_run0 : Option (Grid 11) := box17503_6_gram479_run0Rows.map Grid.ofRows
private theorem box17503_6_gram479_run0_eq : (box17503_6_gram477_right.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a2938143814081a341a041843184a042a0a9804310)) = box17503_6_gram479_run0 := by decide +kernel

private def box17503_6_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram479_run0.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a293814381))).map Grid.toRows)
private def box17503_6_gram479_run8 : Option (Grid 11) := box17503_6_gram479_run8Rows.map Grid.ofRows
private theorem box17503_6_gram479_run8_eq : (box17503_6_gram479_run0.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a293814381)) = box17503_6_gram479_run8 := by decide +kernel

private def box17503_6_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram479_run8.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420))).map Grid.toRows)
private def box17503_6_gram479_run16 : Option (Grid 11) := box17503_6_gram479_run16Rows.map Grid.ofRows
private theorem box17503_6_gram479_run16_eq : (box17503_6_gram479_run8.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420)) = box17503_6_gram479_run16 := by decide +kernel

private def box17503_6_gram479_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram479_run16.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a2905293814381))).map Grid.toRows)
private def box17503_6_gram479_run24 : Option (Grid 11) := box17503_6_gram479_run24Rows.map Grid.ofRows
private theorem box17503_6_gram479_run24_eq : (box17503_6_gram479_run16.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a2905293814381)) = box17503_6_gram479_run24 := by decide +kernel

private def box17503_6_gram479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram479_run24.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296))).map Grid.toRows)
private def box17503_6_gram479_run32 : Option (Grid 11) := box17503_6_gram479_run32Rows.map Grid.ofRows
private theorem box17503_6_gram479_run32_eq : (box17503_6_gram479_run24.bind (run row17503Orientation.signs 8 0xa0929052a04292a19081408121a084909180a9409540a9204296)) = box17503_6_gram479_run32 := by decide +kernel

private def box17503_6_gram479_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram479_run32.bind (run row17503Orientation.signs 5 0xa0929052a04292a19081))).map Grid.toRows)
private def box17503_6_gram479_run40 : Option (Grid 11) := box17503_6_gram479_run40Rows.map Grid.ofRows
private theorem box17503_6_gram479_run40_eq : (box17503_6_gram479_run32.bind (run row17503Orientation.signs 5 0xa0929052a04292a19081)) = box17503_6_gram479_run40 := by decide +kernel

private theorem box17503_6_gram479_run : box17503_6_gram477_right.bind (run row17503Orientation.signs 45 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a2938143814081a341a041843184a042a0a9804310) = box17503_6_gram479_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a2938143814081a341a041843184a042a0a9804310 box17503_6_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a293814381 box17503_6_gram479_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420 box17503_6_gram479_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a2905293814381 box17503_6_gram479_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa0929052a04292a19081408121a084909180a9409540a9204296 box17503_6_gram479_run32_eq (box17503_6_gram479_run40_eq)))))

def box17503_6_gram479 : Tree 11 := .close 45 0xa0929052a04292a19081408121a084909180a9409540a9204296a28591a454a3a94393a290529381438192819081408184a082a021a095806420a31053a891a492a3a94393a2938143814081a341a041843184a042a0a9804310
private theorem box17503_6_gram479_checked : box17503_6_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram477_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram479_run (by decide +kernel)

def box17503_6_gram477 : Tree 11 := .split 48 0x907691a4978143814081843184a0a9804310321090814081843184a021804310a28591a4408184a054a082a021a0a9809076a28560524081904184a082a0a25050a891a4a981a0814081a0718431431091a484a1a98197817081408187318031 1 10 (184507073086180) box17503_6_gram478 box17503_6_gram479
private theorem box17503_6_gram477_checked : box17503_6_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram476_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram477_run box17503_6_gram477_left_eq box17503_6_gram477_right_eq box17503_6_gram478_checked box17503_6_gram479_checked

private def box17503_6_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram476_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031))).map Grid.toRows)
private def box17503_6_gram480_run0 : Option (Grid 11) := box17503_6_gram480_run0Rows.map Grid.ofRows
private theorem box17503_6_gram480_run0_eq : (box17503_6_gram476_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031)) = box17503_6_gram480_run0 := by decide +kernel

private theorem box17503_6_gram480_run : box17503_6_gram476_right.bind (run row17503Orientation.signs 4 0x91a4a98191a48031) = box17503_6_gram480_run0 :=
  box17503_6_gram480_run0_eq

private def box17503_6_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram480_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram480_left : Option (Grid 11) := box17503_6_gram480_leftRows.map Grid.ofRows
private theorem box17503_6_gram480_left_eq : splitChild? row17503Orientation.signs box17503_6_gram480_run0 0 0 1 10 (184507073086180) false = box17503_6_gram480_left := by decide +kernel

private def box17503_6_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram480_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram480_right : Option (Grid 11) := box17503_6_gram480_rightRows.map Grid.ofRows
private theorem box17503_6_gram480_right_eq : splitChild? row17503Orientation.signs box17503_6_gram480_run0 0 0 1 10 (184507073086180) true = box17503_6_gram480_right := by decide +kernel

private def box17503_6_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram480_left.bind (run row17503Orientation.signs 8 0x908191a49062605250a890a440a1a981a081a031))).map Grid.toRows)
private def box17503_6_gram481_run0 : Option (Grid 11) := box17503_6_gram481_run0Rows.map Grid.ofRows
private theorem box17503_6_gram481_run0_eq : (box17503_6_gram480_left.bind (run row17503Orientation.signs 8 0x908191a49062605250a890a440a1a981a081a031)) = box17503_6_gram481_run0 := by decide +kernel

private def box17503_6_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram481_run0.bind (run row17503Orientation.signs 2 0x908191a4))).map Grid.toRows)
private def box17503_6_gram481_run8 : Option (Grid 11) := box17503_6_gram481_run8Rows.map Grid.ofRows
private theorem box17503_6_gram481_run8_eq : (box17503_6_gram481_run0.bind (run row17503Orientation.signs 2 0x908191a4)) = box17503_6_gram481_run8 := by decide +kernel

private theorem box17503_6_gram481_run : box17503_6_gram480_left.bind (run row17503Orientation.signs 10 0x908191a49062605250a890a440a1a981a081a031) = box17503_6_gram481_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x908191a49062605250a890a440a1a981a081a031 box17503_6_gram481_run0_eq (box17503_6_gram481_run8_eq)

private def box17503_6_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram481_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram481_left : Option (Grid 11) := box17503_6_gram481_leftRows.map Grid.ofRows
private theorem box17503_6_gram481_left_eq : splitChild? row17503Orientation.signs box17503_6_gram481_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram481_left := by decide +kernel

private def box17503_6_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram481_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram481_right : Option (Grid 11) := box17503_6_gram481_rightRows.map Grid.ofRows
private theorem box17503_6_gram481_right_eq : splitChild? row17503Orientation.signs box17503_6_gram481_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram481_right := by decide +kernel

private def box17503_6_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram481_left.bind (run row17503Orientation.signs 8 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a2859081408182a0a25091a850a882a591a484a1a980))).map Grid.toRows)
private def box17503_6_gram482_run0 : Option (Grid 11) := box17503_6_gram482_run0Rows.map Grid.ofRows
private theorem box17503_6_gram482_run0_eq : (box17503_6_gram481_left.bind (run row17503Orientation.signs 8 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a2859081408182a0a25091a850a882a591a484a1a980)) = box17503_6_gram482_run0 := by decide +kernel

private def box17503_6_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram482_run0.bind (run row17503Orientation.signs 8 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a28590814081))).map Grid.toRows)
private def box17503_6_gram482_run8 : Option (Grid 11) := box17503_6_gram482_run8Rows.map Grid.ofRows
private theorem box17503_6_gram482_run8_eq : (box17503_6_gram482_run0.bind (run row17503Orientation.signs 8 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a28590814081)) = box17503_6_gram482_run8 := by decide +kernel

private def box17503_6_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram482_run8.bind (run row17503Orientation.signs 8 0x609490a260524081a941849064809180642086926592905292a142a195802180a285))).map Grid.toRows)
private def box17503_6_gram482_run16 : Option (Grid 11) := box17503_6_gram482_run16Rows.map Grid.ofRows
private theorem box17503_6_gram482_run16_eq : (box17503_6_gram482_run8.bind (run row17503Orientation.signs 8 0x609490a260524081a941849064809180642086926592905292a142a195802180a285)) = box17503_6_gram482_run16 := by decide +kernel

private def box17503_6_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram482_run16.bind (run row17503Orientation.signs 8 0x609490a260524081a9418490648091806420))).map Grid.toRows)
private def box17503_6_gram482_run24 : Option (Grid 11) := box17503_6_gram482_run24Rows.map Grid.ofRows
private theorem box17503_6_gram482_run24_eq : (box17503_6_gram482_run16.bind (run row17503Orientation.signs 8 0x609490a260524081a9418490648091806420)) = box17503_6_gram482_run24 := by decide +kernel

private def box17503_6_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram482_run24.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_6_gram482_run32 : Option (Grid 11) := box17503_6_gram482_run32Rows.map Grid.ofRows
private theorem box17503_6_gram482_run32_eq : (box17503_6_gram482_run24.bind (run row17503Orientation.signs 1 0x6094)) = box17503_6_gram482_run32 := by decide +kernel

private theorem box17503_6_gram482_run : box17503_6_gram481_left.bind (run row17503Orientation.signs 33 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a2859081408182a0a25091a850a882a591a484a1a980) = box17503_6_gram482_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a2859081408182a0a25091a850a882a591a484a1a980 box17503_6_gram482_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a28590814081 box17503_6_gram482_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x609490a260524081a941849064809180642086926592905292a142a195802180a285 box17503_6_gram482_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x609490a260524081a9418490648091806420 box17503_6_gram482_run24_eq (box17503_6_gram482_run32_eq))))

def box17503_6_gram482 : Tree 11 := .close 33 0x609490a260524081a941849064809180642086926592905292a142a195802180a28591a482a042a021a0a980a2859081408182a0a25091a850a882a591a484a1a980
private theorem box17503_6_gram482_checked : box17503_6_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram481_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram482_run (by decide +kernel)

private def box17503_6_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram481_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081408184a082a0a25050a891a4a081a980))).map Grid.toRows)
private def box17503_6_gram483_run0 : Option (Grid 11) := box17503_6_gram483_run0Rows.map Grid.ofRows
private theorem box17503_6_gram483_run0_eq : (box17503_6_gram481_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081408184a082a0a25050a891a4a081a980)) = box17503_6_gram483_run0 := by decide +kernel

private def box17503_6_gram483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram483_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081))).map Grid.toRows)
private def box17503_6_gram483_run8 : Option (Grid 11) := box17503_6_gram483_run8Rows.map Grid.ofRows
private theorem box17503_6_gram483_run8_eq : (box17503_6_gram483_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081)) = box17503_6_gram483_run8 := by decide +kernel

private def box17503_6_gram483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram483_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a940a920a285905292a1))).map Grid.toRows)
private def box17503_6_gram483_run16 : Option (Grid 11) := box17503_6_gram483_run16Rows.map Grid.ofRows
private theorem box17503_6_gram483_run16_eq : (box17503_6_gram483_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a940a920a285905292a1)) = box17503_6_gram483_run16 := by decide +kernel

private def box17503_6_gram483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram483_run16.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_6_gram483_run24 : Option (Grid 11) := box17503_6_gram483_run24Rows.map Grid.ofRows
private theorem box17503_6_gram483_run24_eq : (box17503_6_gram483_run16.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_6_gram483_run24 := by decide +kernel

private theorem box17503_6_gram483_run : box17503_6_gram481_right.bind (run row17503Orientation.signs 25 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081408184a082a0a25050a891a4a081a980) = box17503_6_gram483_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081408184a082a0a25050a891a4a081a980 box17503_6_gram483_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081 box17503_6_gram483_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a092905292a1a940a920a285905292a1 box17503_6_gram483_run16_eq (box17503_6_gram483_run24_eq)))

def box17503_6_gram483 : Tree 11 := .close 25 0x90a2a092905292a1a940a920a285905292a1408184a082a021a0a9809580a2859081408184a082a0a25050a891a4a081a980
private theorem box17503_6_gram483_checked : box17503_6_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram481_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram483_run (by decide +kernel)

def box17503_6_gram481 : Tree 11 := .split 10 0x908191a49062605250a890a440a1a981a081a031 8 10 (-108188775249351) box17503_6_gram482 box17503_6_gram483
private theorem box17503_6_gram481_checked : box17503_6_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram480_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram481_run box17503_6_gram481_left_eq box17503_6_gram481_right_eq box17503_6_gram482_checked box17503_6_gram483_checked

private def box17503_6_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram480_right.bind (run row17503Orientation.signs 8 0x54a1438153a851a490a487a184a140a1a981a381a041a031))).map Grid.toRows)
private def box17503_6_gram484_run0 : Option (Grid 11) := box17503_6_gram484_run0Rows.map Grid.ofRows
private theorem box17503_6_gram484_run0_eq : (box17503_6_gram480_right.bind (run row17503Orientation.signs 8 0x54a1438153a851a490a487a184a140a1a981a381a041a031)) = box17503_6_gram484_run0 := by decide +kernel

private def box17503_6_gram484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram484_run0.bind (run row17503Orientation.signs 4 0x54a1438153a851a4))).map Grid.toRows)
private def box17503_6_gram484_run8 : Option (Grid 11) := box17503_6_gram484_run8Rows.map Grid.ofRows
private theorem box17503_6_gram484_run8_eq : (box17503_6_gram484_run0.bind (run row17503Orientation.signs 4 0x54a1438153a851a4)) = box17503_6_gram484_run8 := by decide +kernel

private theorem box17503_6_gram484_run : box17503_6_gram480_right.bind (run row17503Orientation.signs 12 0x54a1438153a851a490a487a184a140a1a981a381a041a031) = box17503_6_gram484_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x54a1438153a851a490a487a184a140a1a981a381a041a031 box17503_6_gram484_run0_eq (box17503_6_gram484_run8_eq)

private def box17503_6_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram484_run8 0 0 8 10 (-108188775249351) false).map Grid.toRows)
private def box17503_6_gram484_left : Option (Grid 11) := box17503_6_gram484_leftRows.map Grid.ofRows
private theorem box17503_6_gram484_left_eq : splitChild? row17503Orientation.signs box17503_6_gram484_run8 0 0 8 10 (-108188775249351) false = box17503_6_gram484_left := by decide +kernel

private def box17503_6_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram484_run8 0 0 8 10 (-108188775249351) true).map Grid.toRows)
private def box17503_6_gram484_right : Option (Grid 11) := box17503_6_gram484_rightRows.map Grid.ofRows
private theorem box17503_6_gram484_right_eq : splitChild? row17503Orientation.signs box17503_6_gram484_run8 0 0 8 10 (-108188775249351) true = box17503_6_gram484_right := by decide +kernel

private def box17503_6_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram484_left.bind (run row17503Orientation.signs 8 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a886a7a28591a451a454a387a184a1a381))).map Grid.toRows)
private def box17503_6_gram485_run0 : Option (Grid 11) := box17503_6_gram485_run0Rows.map Grid.ofRows
private theorem box17503_6_gram485_run0_eq : (box17503_6_gram484_left.bind (run row17503Orientation.signs 8 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a886a7a28591a451a454a387a184a1a381)) = box17503_6_gram485_run0 := by decide +kernel

private def box17503_6_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram485_run0.bind (run row17503Orientation.signs 8 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram485_run8 : Option (Grid 11) := box17503_6_gram485_run8Rows.map Grid.ofRows
private theorem box17503_6_gram485_run8_eq : (box17503_6_gram485_run0.bind (run row17503Orientation.signs 8 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a8)) = box17503_6_gram485_run8 := by decide +kernel

private def box17503_6_gram485_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram485_run8.bind (run row17503Orientation.signs 8 0x5042429692a3a253a981938142516480321091a454a36052))).map Grid.toRows)
private def box17503_6_gram485_run16 : Option (Grid 11) := box17503_6_gram485_run16Rows.map Grid.ofRows
private theorem box17503_6_gram485_run16_eq : (box17503_6_gram485_run8.bind (run row17503Orientation.signs 8 0x5042429692a3a253a981938142516480321091a454a36052)) = box17503_6_gram485_run16 := by decide +kernel

private def box17503_6_gram485_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram485_run16.bind (run row17503Orientation.signs 4 0x5042429692a3a253))).map Grid.toRows)
private def box17503_6_gram485_run24 : Option (Grid 11) := box17503_6_gram485_run24Rows.map Grid.ofRows
private theorem box17503_6_gram485_run24_eq : (box17503_6_gram485_run16.bind (run row17503Orientation.signs 4 0x5042429692a3a253)) = box17503_6_gram485_run24 := by decide +kernel

private theorem box17503_6_gram485_run : box17503_6_gram484_left.bind (run row17503Orientation.signs 28 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a886a7a28591a451a454a387a184a1a381) = box17503_6_gram485_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a886a7a28591a451a454a387a184a1a381 box17503_6_gram485_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a8 box17503_6_gram485_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x5042429692a3a253a981938142516480321091a454a36052 box17503_6_gram485_run16_eq (box17503_6_gram485_run24_eq)))

def box17503_6_gram485 : Tree 11 := .close 28 0x5042429692a3a253a981938142516480321091a454a36052a98143814081215053a891a851a850a886a7a28591a451a454a387a184a1a381
private theorem box17503_6_gram485_checked : box17503_6_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram484_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram485_run (by decide +kernel)

private def box17503_6_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram484_right.bind (run row17503Orientation.signs 8 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a886a791a451a454a384a1a381a0819081))).map Grid.toRows)
private def box17503_6_gram486_run0 : Option (Grid 11) := box17503_6_gram486_run0Rows.map Grid.ofRows
private theorem box17503_6_gram486_run0_eq : (box17503_6_gram484_right.bind (run row17503Orientation.signs 8 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a886a791a451a454a384a1a381a0819081)) = box17503_6_gram486_run0 := by decide +kernel

private def box17503_6_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram486_run0.bind (run row17503Orientation.signs 8 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a8))).map Grid.toRows)
private def box17503_6_gram486_run8 : Option (Grid 11) := box17503_6_gram486_run8Rows.map Grid.ofRows
private theorem box17503_6_gram486_run8_eq : (box17503_6_gram486_run0.bind (run row17503Orientation.signs 8 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a8)) = box17503_6_gram486_run8 := by decide +kernel

private def box17503_6_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram486_run8.bind (run row17503Orientation.signs 8 0xa042429692a3938142a0a98064803210a28591a46052))).map Grid.toRows)
private def box17503_6_gram486_run16 : Option (Grid 11) := box17503_6_gram486_run16Rows.map Grid.ofRows
private theorem box17503_6_gram486_run16_eq : (box17503_6_gram486_run8.bind (run row17503Orientation.signs 8 0xa042429692a3938142a0a98064803210a28591a46052)) = box17503_6_gram486_run16 := by decide +kernel

private def box17503_6_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram486_run16.bind (run row17503Orientation.signs 3 0xa042429692a3))).map Grid.toRows)
private def box17503_6_gram486_run24 : Option (Grid 11) := box17503_6_gram486_run24Rows.map Grid.ofRows
private theorem box17503_6_gram486_run24_eq : (box17503_6_gram486_run16.bind (run row17503Orientation.signs 3 0xa042429692a3)) = box17503_6_gram486_run24 := by decide +kernel

private theorem box17503_6_gram486_run : box17503_6_gram484_right.bind (run row17503Orientation.signs 27 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a886a791a451a454a384a1a381a0819081) = box17503_6_gram486_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a886a791a451a454a384a1a381a0819081 box17503_6_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a8 box17503_6_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa042429692a3938142a0a98064803210a28591a46052 box17503_6_gram486_run16_eq (box17503_6_gram486_run24_eq)))

def box17503_6_gram486 : Tree 11 := .close 27 0xa042429692a3938142a0a98064803210a28591a460529081408182a0a980a250215051a850a886a791a451a454a384a1a381a0819081
private theorem box17503_6_gram486_checked : box17503_6_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram484_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram486_run (by decide +kernel)

def box17503_6_gram484 : Tree 11 := .split 12 0x54a1438153a851a490a487a184a140a1a981a381a041a031 8 10 (-108188775249351) box17503_6_gram485 box17503_6_gram486
private theorem box17503_6_gram484_checked : box17503_6_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram480_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram484_run box17503_6_gram484_left_eq box17503_6_gram484_right_eq box17503_6_gram485_checked box17503_6_gram486_checked

def box17503_6_gram480 : Tree 11 := .split 4 0x91a4a98191a48031 1 10 (184507073086180) box17503_6_gram481 box17503_6_gram484
private theorem box17503_6_gram480_checked : box17503_6_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram476_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram480_run box17503_6_gram480_left_eq box17503_6_gram480_right_eq box17503_6_gram481_checked box17503_6_gram484_checked

def box17503_6_gram476 : Tree 11 := .split 0 0x0 1 8 (74008417333978) box17503_6_gram477 box17503_6_gram480
private theorem box17503_6_gram476_checked : box17503_6_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram470_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram476_run box17503_6_gram476_left_eq box17503_6_gram476_right_eq box17503_6_gram477_checked box17503_6_gram480_checked

def box17503_6_gram470 : Tree 11 := .split 2 0xa041a031 8 10 (-120908491555489) box17503_6_gram471 box17503_6_gram476
private theorem box17503_6_gram470_checked : box17503_6_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram454_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram470_run box17503_6_gram470_left_eq box17503_6_gram470_right_eq box17503_6_gram471_checked box17503_6_gram476_checked

def box17503_6_gram454 : Tree 11 := .split 1 0x8031 1 10 (171787356780042) box17503_6_gram455 box17503_6_gram470
theorem box17503_6_gram454_checked : box17503_6_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram442_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram454_run box17503_6_gram454_left_eq box17503_6_gram454_right_eq box17503_6_gram455_checked box17503_6_gram470_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
