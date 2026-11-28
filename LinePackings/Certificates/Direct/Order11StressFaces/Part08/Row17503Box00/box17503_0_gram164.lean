module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram142_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_0_gram164_run0 : Option (Grid 11) := box17503_0_gram164_run0Rows.map Grid.ofRows
private theorem box17503_0_gram164_run0_eq : (box17503_0_gram142_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_0_gram164_run0 := by decide +kernel

private theorem box17503_0_gram164_run : box17503_0_gram142_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_0_gram164_run0 :=
  box17503_0_gram164_run0_eq

private def box17503_0_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram164_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram164_left : Option (Grid 11) := box17503_0_gram164_leftRows.map Grid.ofRows
private theorem box17503_0_gram164_left_eq : splitChild? row17503Orientation.signs box17503_0_gram164_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram164_left := by decide +kernel

private def box17503_0_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram164_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram164_right : Option (Grid 11) := box17503_0_gram164_rightRows.map Grid.ofRows
private theorem box17503_0_gram164_right_eq : splitChild? row17503Orientation.signs box17503_0_gram164_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram164_right := by decide +kernel

private def box17503_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram164_left.bind (run row17503Orientation.signs 2 0x75a8a285))).map Grid.toRows)
private def box17503_0_gram165_run0 : Option (Grid 11) := box17503_0_gram165_run0Rows.map Grid.ofRows
private theorem box17503_0_gram165_run0_eq : (box17503_0_gram164_left.bind (run row17503Orientation.signs 2 0x75a8a285)) = box17503_0_gram165_run0 := by decide +kernel

private theorem box17503_0_gram165_run : box17503_0_gram164_left.bind (run row17503Orientation.signs 2 0x75a8a285) = box17503_0_gram165_run0 :=
  box17503_0_gram165_run0_eq

private def box17503_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram165_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram165_left : Option (Grid 11) := box17503_0_gram165_leftRows.map Grid.ofRows
private theorem box17503_0_gram165_left_eq : splitChild? row17503Orientation.signs box17503_0_gram165_run0 0 0 1 8 (169508286910362) false = box17503_0_gram165_left := by decide +kernel

private def box17503_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram165_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram165_right : Option (Grid 11) := box17503_0_gram165_rightRows.map Grid.ofRows
private theorem box17503_0_gram165_right_eq : splitChild? row17503Orientation.signs box17503_0_gram165_run0 0 0 1 8 (169508286910362) true = box17503_0_gram165_right := by decide +kernel

private def box17503_0_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram165_left.bind (run row17503Orientation.signs 2 0x51a88031))).map Grid.toRows)
private def box17503_0_gram166_run0 : Option (Grid 11) := box17503_0_gram166_run0Rows.map Grid.ofRows
private theorem box17503_0_gram166_run0_eq : (box17503_0_gram165_left.bind (run row17503Orientation.signs 2 0x51a88031)) = box17503_0_gram166_run0 := by decide +kernel

private theorem box17503_0_gram166_run : box17503_0_gram165_left.bind (run row17503Orientation.signs 2 0x51a88031) = box17503_0_gram166_run0 :=
  box17503_0_gram166_run0_eq

private def box17503_0_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram166_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram166_left : Option (Grid 11) := box17503_0_gram166_leftRows.map Grid.ofRows
private theorem box17503_0_gram166_left_eq : splitChild? row17503Orientation.signs box17503_0_gram166_run0 0 0 1 10 (77590166124592) false = box17503_0_gram166_left := by decide +kernel

private def box17503_0_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram166_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram166_right : Option (Grid 11) := box17503_0_gram166_rightRows.map Grid.ofRows
private theorem box17503_0_gram166_right_eq : splitChild? row17503Orientation.signs box17503_0_gram166_run0 0 0 1 10 (77590166124592) true = box17503_0_gram166_right := by decide +kernel

private def box17503_0_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram166_left.bind (run row17503Orientation.signs 4 0x438175a184a1a371))).map Grid.toRows)
private def box17503_0_gram167_run0 : Option (Grid 11) := box17503_0_gram167_run0Rows.map Grid.ofRows
private theorem box17503_0_gram167_run0_eq : (box17503_0_gram166_left.bind (run row17503Orientation.signs 4 0x438175a184a1a371)) = box17503_0_gram167_run0 := by decide +kernel

private theorem box17503_0_gram167_run : box17503_0_gram166_left.bind (run row17503Orientation.signs 4 0x438175a184a1a371) = box17503_0_gram167_run0 :=
  box17503_0_gram167_run0_eq

private def box17503_0_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram167_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram167_left : Option (Grid 11) := box17503_0_gram167_leftRows.map Grid.ofRows
private theorem box17503_0_gram167_left_eq : splitChild? row17503Orientation.signs box17503_0_gram167_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram167_left := by decide +kernel

private def box17503_0_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram167_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram167_right : Option (Grid 11) := box17503_0_gram167_rightRows.map Grid.ofRows
private theorem box17503_0_gram167_right_eq : splitChild? row17503Orientation.signs box17503_0_gram167_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram167_right := by decide +kernel

private def box17503_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram167_left.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a893844381a081a03153a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram168_run0 : Option (Grid 11) := box17503_0_gram168_run0Rows.map Grid.ofRows
private theorem box17503_0_gram168_run0_eq : (box17503_0_gram167_left.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a893844381a081a03153a851a884a1a381)) = box17503_0_gram168_run0 := by decide +kernel

private def box17503_0_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram168_run0.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a8))).map Grid.toRows)
private def box17503_0_gram168_run8 : Option (Grid 11) := box17503_0_gram168_run8Rows.map Grid.ofRows
private theorem box17503_0_gram168_run8_eq : (box17503_0_gram168_run0.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a8)) = box17503_0_gram168_run8 := by decide +kernel

private def box17503_0_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram168_run8.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371))).map Grid.toRows)
private def box17503_0_gram168_run16 : Option (Grid 11) := box17503_0_gram168_run16Rows.map Grid.ofRows
private theorem box17503_0_gram168_run16_eq : (box17503_0_gram168_run8.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371)) = box17503_0_gram168_run16 := by decide +kernel

private def box17503_0_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram168_run16.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a84296))).map Grid.toRows)
private def box17503_0_gram168_run24 : Option (Grid 11) := box17503_0_gram168_run24Rows.map Grid.ofRows
private theorem box17503_0_gram168_run24_eq : (box17503_0_gram168_run16.bind (run row17503Orientation.signs 8 0x4293425392434392934292a142a1a251425121a0321021a953a84296)) = box17503_0_gram168_run24 := by decide +kernel

private def box17503_0_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram168_run24.bind (run row17503Orientation.signs 6 0x4293425392434392934292a1))).map Grid.toRows)
private def box17503_0_gram168_run32 : Option (Grid 11) := box17503_0_gram168_run32Rows.map Grid.ofRows
private theorem box17503_0_gram168_run32_eq : (box17503_0_gram168_run24.bind (run row17503Orientation.signs 6 0x4293425392434392934292a1)) = box17503_0_gram168_run32 := by decide +kernel

private theorem box17503_0_gram168_run : box17503_0_gram167_left.bind (run row17503Orientation.signs 38 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a893844381a081a03153a851a884a1a381) = box17503_0_gram168_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a893844381a081a03153a851a884a1a381 box17503_0_gram168_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a8 box17503_0_gram168_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371 box17503_0_gram168_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4293425392434392934292a142a1a251425121a0321021a953a84296 box17503_0_gram168_run24_eq (box17503_0_gram168_run32_eq))))

def box17503_0_gram168 : Tree 11 := .close 38 0x4293425392434392934292a142a1a251425121a0321021a953a842969276a98597a4954374a154a172a1a371a25151a871a4745375a154a1512050a893844381a081a03153a851a884a1a381
private theorem box17503_0_gram168_checked : box17503_0_gram168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram167_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram168_run (by decide +kernel)

private def box17503_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram167_right.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a25153a851a851879384918487a384a1a381))).map Grid.toRows)
private def box17503_0_gram169_run0 : Option (Grid 11) := box17503_0_gram169_run0Rows.map Grid.ofRows
private theorem box17503_0_gram169_run0_eq : (box17503_0_gram167_right.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a25153a851a851879384918487a384a1a381)) = box17503_0_gram169_run0 := by decide +kernel

private def box17503_0_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram169_run0.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a251))).map Grid.toRows)
private def box17503_0_gram169_run8 : Option (Grid 11) := box17503_0_gram169_run8Rows.map Grid.ofRows
private theorem box17503_0_gram169_run8_eq : (box17503_0_gram169_run0.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a251)) = box17503_0_gram169_run8 := by decide +kernel

private def box17503_0_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram169_run8.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a493849543))).map Grid.toRows)
private def box17503_0_gram169_run16 : Option (Grid 11) := box17503_0_gram169_run16Rows.map Grid.ofRows
private theorem box17503_0_gram169_run16_eq : (box17503_0_gram169_run8.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a493849543)) = box17503_0_gram169_run16 := by decide +kernel

private def box17503_0_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram169_run16.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a94298))).map Grid.toRows)
private def box17503_0_gram169_run24 : Option (Grid 11) := box17503_0_gram169_run24Rows.map Grid.ofRows
private theorem box17503_0_gram169_run24_eq : (box17503_0_gram169_run16.bind (run row17503Orientation.signs 8 0xa192a942a932913292a142a1a371a25142512130321021a94298)) = box17503_0_gram169_run24 := by decide +kernel

private def box17503_0_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram169_run24.bind (run row17503Orientation.signs 5 0xa192a942a932913292a1))).map Grid.toRows)
private def box17503_0_gram169_run32 : Option (Grid 11) := box17503_0_gram169_run32Rows.map Grid.ofRows
private theorem box17503_0_gram169_run32_eq : (box17503_0_gram169_run24.bind (run row17503Orientation.signs 5 0xa192a942a932913292a1)) = box17503_0_gram169_run32 := by decide +kernel

private theorem box17503_0_gram169_run : box17503_0_gram167_right.bind (run row17503Orientation.signs 37 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a25153a851a851879384918487a384a1a381) = box17503_0_gram169_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a25153a851a851879384918487a384a1a381 box17503_0_gram169_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a251 box17503_0_gram169_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a493849543 box17503_0_gram169_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa192a942a932913292a142a1a371a25142512130321021a94298 box17503_0_gram169_run24_eq (box17503_0_gram169_run32_eq))))

def box17503_0_gram169 : Tree 11 := .close 37 0xa192a942a932913292a142a1a371a25142512130321021a942985187927682a5a98597a471a49384954387a175a174a154a172a174814381a25153a851a851879384918487a384a1a381
private theorem box17503_0_gram169_checked : box17503_0_gram169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram167_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram169_run (by decide +kernel)

def box17503_0_gram167 : Tree 11 := .split 4 0x438175a184a1a371 8 10 (-129615691845373) box17503_0_gram168 box17503_0_gram169
private theorem box17503_0_gram167_checked : box17503_0_gram167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram166_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram167_run box17503_0_gram167_left_eq box17503_0_gram167_right_eq box17503_0_gram168_checked box17503_0_gram169_checked

private def box17503_0_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram166_right.bind (run row17503Orientation.signs 6 0xa34175a1438151a484a1a371))).map Grid.toRows)
private def box17503_0_gram170_run0 : Option (Grid 11) := box17503_0_gram170_run0Rows.map Grid.ofRows
private theorem box17503_0_gram170_run0_eq : (box17503_0_gram166_right.bind (run row17503Orientation.signs 6 0xa34175a1438151a484a1a371)) = box17503_0_gram170_run0 := by decide +kernel

private theorem box17503_0_gram170_run : box17503_0_gram166_right.bind (run row17503Orientation.signs 6 0xa34175a1438151a484a1a371) = box17503_0_gram170_run0 :=
  box17503_0_gram170_run0_eq

private def box17503_0_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram170_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram170_left : Option (Grid 11) := box17503_0_gram170_leftRows.map Grid.ofRows
private theorem box17503_0_gram170_left_eq : splitChild? row17503Orientation.signs box17503_0_gram170_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram170_left := by decide +kernel

private def box17503_0_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram170_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram170_right : Option (Grid 11) := box17503_0_gram170_rightRows.map Grid.ofRows
private theorem box17503_0_gram170_right_eq : splitChild? row17503Orientation.signs box17503_0_gram170_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram170_right := by decide +kernel

private def box17503_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram170_left.bind (run row17503Orientation.signs 4 0xa03182a5a285a381))).map Grid.toRows)
private def box17503_0_gram171_run0 : Option (Grid 11) := box17503_0_gram171_run0Rows.map Grid.ofRows
private theorem box17503_0_gram171_run0_eq : (box17503_0_gram170_left.bind (run row17503Orientation.signs 4 0xa03182a5a285a381)) = box17503_0_gram171_run0 := by decide +kernel

private theorem box17503_0_gram171_run : box17503_0_gram170_left.bind (run row17503Orientation.signs 4 0xa03182a5a285a381) = box17503_0_gram171_run0 :=
  box17503_0_gram171_run0_eq

private def box17503_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram171_run0 0 0 1 8 (156938630867369) false).map Grid.toRows)
private def box17503_0_gram171_left : Option (Grid 11) := box17503_0_gram171_leftRows.map Grid.ofRows
private theorem box17503_0_gram171_left_eq : splitChild? row17503Orientation.signs box17503_0_gram171_run0 0 0 1 8 (156938630867369) false = box17503_0_gram171_left := by decide +kernel

private def box17503_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram171_run0 0 0 1 8 (156938630867369) true).map Grid.toRows)
private def box17503_0_gram171_right : Option (Grid 11) := box17503_0_gram171_rightRows.map Grid.ofRows
private theorem box17503_0_gram171_right_eq : splitChild? row17503Orientation.signs box17503_0_gram171_run0 0 0 1 8 (156938630867369) true = box17503_0_gram171_right := by decide +kernel

private def box17503_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram171_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram172_run0 : Option (Grid 11) := box17503_0_gram172_run0Rows.map Grid.ofRows
private theorem box17503_0_gram172_run0_eq : (box17503_0_gram171_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081)) = box17503_0_gram172_run0 := by decide +kernel

private def box17503_0_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram172_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a981a2512150))).map Grid.toRows)
private def box17503_0_gram172_run8 : Option (Grid 11) := box17503_0_gram172_run8Rows.map Grid.ofRows
private theorem box17503_0_gram172_run8_eq : (box17503_0_gram172_run0.bind (run row17503Orientation.signs 7 0x927697a192a172a1a981a2512150)) = box17503_0_gram172_run8 := by decide +kernel

private theorem box17503_0_gram172_run : box17503_0_gram171_left.bind (run row17503Orientation.signs 15 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081) = box17503_0_gram172_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081 box17503_0_gram172_run0_eq (box17503_0_gram172_run8_eq)

def box17503_0_gram172 : Tree 11 := .close 15 0x927697a192a172a1a981a251215051a850a85187918487a384a1a381a081
private theorem box17503_0_gram172_checked : box17503_0_gram172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram171_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram172_run (by decide +kernel)

private def box17503_0_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram171_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram173_run0 : Option (Grid 11) := box17503_0_gram173_run0Rows.map Grid.ofRows
private theorem box17503_0_gram173_run0_eq : (box17503_0_gram171_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a851a850a8918487a384a1a381a0818031)) = box17503_0_gram173_run0 := by decide +kernel

private def box17503_0_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram173_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a8))).map Grid.toRows)
private def box17503_0_gram173_run8 : Option (Grid 11) := box17503_0_gram173_run8Rows.map Grid.ofRows
private theorem box17503_0_gram173_run8_eq : (box17503_0_gram173_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a8)) = box17503_0_gram173_run8 := by decide +kernel

private def box17503_0_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram173_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a1))).map Grid.toRows)
private def box17503_0_gram173_run16 : Option (Grid 11) := box17503_0_gram173_run16Rows.map Grid.ofRows
private theorem box17503_0_gram173_run16_eq : (box17503_0_gram173_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a1)) = box17503_0_gram173_run16 := by decide +kernel

private theorem box17503_0_gram173_run : box17503_0_gram171_right.bind (run row17503Orientation.signs 24 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a851a850a8918487a384a1a381a0818031) = box17503_0_gram173_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a851a850a8918487a384a1a381a0818031 box17503_0_gram173_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a8 box17503_0_gram173_run8_eq (box17503_0_gram173_run16_eq))

def box17503_0_gram173 : Tree 11 := .close 24 0x219882a721a772969276a28597a187a192a172a1a251a94182a021a0512091a851a850a8918487a384a1a381a0818031
private theorem box17503_0_gram173_checked : box17503_0_gram173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram171_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram173_run (by decide +kernel)

def box17503_0_gram171 : Tree 11 := .split 4 0xa03182a5a285a381 1 8 (156938630867369) box17503_0_gram172 box17503_0_gram173
private theorem box17503_0_gram171_checked : box17503_0_gram171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram170_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram171_run box17503_0_gram171_left_eq box17503_0_gram171_right_eq box17503_0_gram172_checked box17503_0_gram173_checked

private def box17503_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram170_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8518354a1a081a03153a891a851a8a381))).map Grid.toRows)
private def box17503_0_gram174_run0 : Option (Grid 11) := box17503_0_gram174_run0Rows.map Grid.ofRows
private theorem box17503_0_gram174_run0_eq : (box17503_0_gram170_right.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8518354a1a081a03153a891a851a8a381)) = box17503_0_gram174_run0 := by decide +kernel

private def box17503_0_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram174_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8))).map Grid.toRows)
private def box17503_0_gram174_run8 : Option (Grid 11) := box17503_0_gram174_run8Rows.map Grid.ofRows
private theorem box17503_0_gram174_run8_eq : (box17503_0_gram174_run0.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8)) = box17503_0_gram174_run8 := by decide +kernel

private def box17503_0_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram174_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a9749781a3717251873182a021a0))).map Grid.toRows)
private def box17503_0_gram174_run16 : Option (Grid 11) := box17503_0_gram174_run16Rows.map Grid.ofRows
private theorem box17503_0_gram174_run16_eq : (box17503_0_gram174_run8.bind (run row17503Orientation.signs 8 0x321021a932a89276a285a9749781a3717251873182a021a0)) = box17503_0_gram174_run16 := by decide +kernel

private def box17503_0_gram174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram174_run16.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_0_gram174_run24 : Option (Grid 11) := box17503_0_gram174_run24Rows.map Grid.ofRows
private theorem box17503_0_gram174_run24_eq : (box17503_0_gram174_run16.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_0_gram174_run24 := by decide +kernel

private theorem box17503_0_gram174_run : box17503_0_gram170_right.bind (run row17503Orientation.signs 28 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8518354a1a081a03153a891a851a8a381) = box17503_0_gram174_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8518354a1a081a03153a891a851a8a381 box17503_0_gram174_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8 box17503_0_gram174_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a89276a285a9749781a3717251873182a021a0 box17503_0_gram174_run16_eq (box17503_0_gram174_run24_eq)))

def box17503_0_gram174 : Tree 11 := .close 28 0x321021a932a89276a285a9749781a3717251873182a021a087a582a571a475a174a17451a25151a8518354a1a081a03153a891a851a8a381
private theorem box17503_0_gram174_checked : box17503_0_gram174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram170_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram174_run (by decide +kernel)

def box17503_0_gram170 : Tree 11 := .split 6 0xa34175a1438151a484a1a371 8 10 (-129615691845373) box17503_0_gram171 box17503_0_gram174
private theorem box17503_0_gram170_checked : box17503_0_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram166_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram170_run box17503_0_gram170_left_eq box17503_0_gram170_right_eq box17503_0_gram171_checked box17503_0_gram174_checked

def box17503_0_gram166 : Tree 11 := .split 2 0x51a88031 1 10 (77590166124592) box17503_0_gram167 box17503_0_gram170
private theorem box17503_0_gram166_checked : box17503_0_gram166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram165_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram166_run box17503_0_gram166_left_eq box17503_0_gram166_right_eq box17503_0_gram167_checked box17503_0_gram170_checked

private def box17503_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram165_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_0_gram175_run0 : Option (Grid 11) := box17503_0_gram175_run0Rows.map Grid.ofRows
private theorem box17503_0_gram175_run0_eq : (box17503_0_gram165_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_0_gram175_run0 := by decide +kernel

private theorem box17503_0_gram175_run : box17503_0_gram165_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_0_gram175_run0 :=
  box17503_0_gram175_run0_eq

private def box17503_0_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram175_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram175_left : Option (Grid 11) := box17503_0_gram175_leftRows.map Grid.ofRows
private theorem box17503_0_gram175_left_eq : splitChild? row17503Orientation.signs box17503_0_gram175_run0 0 0 1 10 (77590166124592) false = box17503_0_gram175_left := by decide +kernel

private def box17503_0_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram175_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram175_right : Option (Grid 11) := box17503_0_gram175_rightRows.map Grid.ofRows
private theorem box17503_0_gram175_right_eq : splitChild? row17503Orientation.signs box17503_0_gram175_run0 0 0 1 10 (77590166124592) true = box17503_0_gram175_right := by decide +kernel

private def box17503_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram175_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_0_gram176_run0 : Option (Grid 11) := box17503_0_gram176_run0Rows.map Grid.ofRows
private theorem box17503_0_gram176_run0_eq : (box17503_0_gram175_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_0_gram176_run0 := by decide +kernel

private theorem box17503_0_gram176_run : box17503_0_gram175_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_0_gram176_run0 :=
  box17503_0_gram176_run0_eq

private def box17503_0_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram176_run0 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram176_left : Option (Grid 11) := box17503_0_gram176_leftRows.map Grid.ofRows
private theorem box17503_0_gram176_left_eq : splitChild? row17503Orientation.signs box17503_0_gram176_run0 0 0 8 10 (-129615691845373) false = box17503_0_gram176_left := by decide +kernel

private def box17503_0_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram176_run0 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram176_right : Option (Grid 11) := box17503_0_gram176_rightRows.map Grid.ofRows
private theorem box17503_0_gram176_right_eq : splitChild? row17503Orientation.signs box17503_0_gram176_run0 0 0 8 10 (-129615691845373) true = box17503_0_gram176_right := by decide +kernel

private def box17503_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram176_left.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a941512053a891a851a850a884a1a081))).map Grid.toRows)
private def box17503_0_gram177_run0 : Option (Grid 11) := box17503_0_gram177_run0Rows.map Grid.ofRows
private theorem box17503_0_gram177_run0_eq : (box17503_0_gram176_left.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a941512053a891a851a850a884a1a081)) = box17503_0_gram177_run0 := by decide +kernel

private def box17503_0_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram177_run0.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381))).map Grid.toRows)
private def box17503_0_gram177_run8 : Option (Grid 11) := box17503_0_gram177_run8Rows.map Grid.ofRows
private theorem box17503_0_gram177_run8_eq : (box17503_0_gram177_run0.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381)) = box17503_0_gram177_run8 := by decide +kernel

private def box17503_0_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram177_run8.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a4))).map Grid.toRows)
private def box17503_0_gram177_run16 : Option (Grid 11) := box17503_0_gram177_run16Rows.map Grid.ofRows
private theorem box17503_0_gram177_run16_eq : (box17503_0_gram177_run8.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a4)) = box17503_0_gram177_run16 := by decide +kernel

private def box17503_0_gram177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram177_run16.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194))).map Grid.toRows)
private def box17503_0_gram177_run24 : Option (Grid 11) := box17503_0_gram177_run24Rows.map Grid.ofRows
private theorem box17503_0_gram177_run24_eq : (box17503_0_gram177_run16.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194)) = box17503_0_gram177_run24 := by decide +kernel

private def box17503_0_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram177_run24.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a6716571))).map Grid.toRows)
private def box17503_0_gram177_run32 : Option (Grid 11) := box17503_0_gram177_run32Rows.map Grid.ofRows
private theorem box17503_0_gram177_run32_eq : (box17503_0_gram177_run24.bind (run row17503Orientation.signs 8 0x605260a1a6716571612061a961946052a6716571)) = box17503_0_gram177_run32 := by decide +kernel

private def box17503_0_gram177_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram177_run32.bind (run row17503Orientation.signs 2 0x605260a1))).map Grid.toRows)
private def box17503_0_gram177_run40 : Option (Grid 11) := box17503_0_gram177_run40Rows.map Grid.ofRows
private theorem box17503_0_gram177_run40_eq : (box17503_0_gram177_run32.bind (run row17503Orientation.signs 2 0x605260a1)) = box17503_0_gram177_run40 := by decide +kernel

private theorem box17503_0_gram177_run : box17503_0_gram176_left.bind (run row17503Orientation.signs 42 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a941512053a891a851a850a884a1a081) = box17503_0_gram177_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a941512053a891a851a850a884a1a081 box17503_0_gram177_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381 box17503_0_gram177_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a4 box17503_0_gram177_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194 box17503_0_gram177_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x605260a1a6716571612061a961946052a6716571 box17503_0_gram177_run32_eq (box17503_0_gram177_run40_eq)))))

def box17503_0_gram177 : Tree 11 := .close 42 0x605260a1a6716571612061a961946052a671657164806120619460526571612064a76194a674605275a174a1512050a864a771a474a1a041403171a4745375a154a14381a941512053a891a851a850a884a1a081
private theorem box17503_0_gram177_checked : box17503_0_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram176_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram177_run (by decide +kernel)

private def box17503_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram176_right.bind (run row17503Orientation.signs 2 0x75a151a8))).map Grid.toRows)
private def box17503_0_gram178_run0 : Option (Grid 11) := box17503_0_gram178_run0Rows.map Grid.ofRows
private theorem box17503_0_gram178_run0_eq : (box17503_0_gram176_right.bind (run row17503Orientation.signs 2 0x75a151a8)) = box17503_0_gram178_run0 := by decide +kernel

private theorem box17503_0_gram178_run : box17503_0_gram176_right.bind (run row17503Orientation.signs 2 0x75a151a8) = box17503_0_gram178_run0 :=
  box17503_0_gram178_run0_eq

private def box17503_0_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram178_run0 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram178_left : Option (Grid 11) := box17503_0_gram178_leftRows.map Grid.ofRows
private theorem box17503_0_gram178_left_eq : splitChild? row17503Orientation.signs box17503_0_gram178_run0 0 0 1 8 (182077942953354) false = box17503_0_gram178_left := by decide +kernel

private def box17503_0_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram178_run0 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram178_right : Option (Grid 11) := box17503_0_gram178_rightRows.map Grid.ofRows
private theorem box17503_0_gram178_right_eq : splitChild? row17503Orientation.signs box17503_0_gram178_run0 0 0 1 8 (182077942953354) true = box17503_0_gram178_right := by decide +kernel

private def box17503_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram178_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a2517251a941215051a850a85187918487a384a1a381a081))).map Grid.toRows)
private def box17503_0_gram179_run0 : Option (Grid 11) := box17503_0_gram179_run0Rows.map Grid.ofRows
private theorem box17503_0_gram179_run0_eq : (box17503_0_gram178_left.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a2517251a941215051a850a85187918487a384a1a381a081)) = box17503_0_gram179_run0 := by decide +kernel

private def box17503_0_gram179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram179_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a2517251a9412150))).map Grid.toRows)
private def box17503_0_gram179_run8 : Option (Grid 11) := box17503_0_gram179_run8Rows.map Grid.ofRows
private theorem box17503_0_gram179_run8_eq : (box17503_0_gram179_run0.bind (run row17503Orientation.signs 8 0x21a7729697a192a1a2517251a9412150)) = box17503_0_gram179_run8 := by decide +kernel

private theorem box17503_0_gram179_run : box17503_0_gram178_left.bind (run row17503Orientation.signs 16 0x21a7729697a192a1a2517251a941215051a850a85187918487a384a1a381a081) = box17503_0_gram179_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a7729697a192a1a2517251a941215051a850a85187918487a384a1a381a081 box17503_0_gram179_run0_eq (box17503_0_gram179_run8_eq)

def box17503_0_gram179 : Tree 11 := .close 16 0x21a7729697a192a1a2517251a941215051a850a85187918487a384a1a381a081
private theorem box17503_0_gram179_checked : box17503_0_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram178_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram179_run (by decide +kernel)

private def box17503_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram178_right.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a172a193814381a251a94121a0512053a891a851a850a8a0818031))).map Grid.toRows)
private def box17503_0_gram180_run0 : Option (Grid 11) := box17503_0_gram180_run0Rows.map Grid.ofRows
private theorem box17503_0_gram180_run0_eq : (box17503_0_gram178_right.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a172a193814381a251a94121a0512053a891a851a850a8a0818031)) = box17503_0_gram180_run0 := by decide +kernel

private def box17503_0_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram180_run0.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a172a193814381a251a941))).map Grid.toRows)
private def box17503_0_gram180_run8 : Option (Grid 11) := box17503_0_gram180_run8Rows.map Grid.ofRows
private theorem box17503_0_gram180_run8_eq : (box17503_0_gram180_run0.bind (run row17503Orientation.signs 8 0x512021a99276a985954397a154a172a193814381a251a941)) = box17503_0_gram180_run8 := by decide +kernel

private def box17503_0_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram180_run8.bind (run row17503Orientation.signs 4 0x512021a99276a985))).map Grid.toRows)
private def box17503_0_gram180_run16 : Option (Grid 11) := box17503_0_gram180_run16Rows.map Grid.ofRows
private theorem box17503_0_gram180_run16_eq : (box17503_0_gram180_run8.bind (run row17503Orientation.signs 4 0x512021a99276a985)) = box17503_0_gram180_run16 := by decide +kernel

private theorem box17503_0_gram180_run : box17503_0_gram178_right.bind (run row17503Orientation.signs 20 0x512021a99276a985954397a154a172a193814381a251a94121a0512053a891a851a850a8a0818031) = box17503_0_gram180_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x512021a99276a985954397a154a172a193814381a251a94121a0512053a891a851a850a8a0818031 box17503_0_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a99276a985954397a154a172a193814381a251a941 box17503_0_gram180_run8_eq (box17503_0_gram180_run16_eq))

def box17503_0_gram180 : Tree 11 := .close 20 0x512021a99276a985954397a154a172a193814381a251a94121a0512053a891a851a850a8a0818031
private theorem box17503_0_gram180_checked : box17503_0_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram178_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram180_run (by decide +kernel)

def box17503_0_gram178 : Tree 11 := .split 2 0x75a151a8 1 8 (182077942953354) box17503_0_gram179 box17503_0_gram180
private theorem box17503_0_gram178_checked : box17503_0_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram178_run box17503_0_gram178_left_eq box17503_0_gram178_right_eq box17503_0_gram179_checked box17503_0_gram180_checked

def box17503_0_gram176 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-129615691845373) box17503_0_gram177 box17503_0_gram178
private theorem box17503_0_gram176_checked : box17503_0_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram175_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram176_run box17503_0_gram176_left_eq box17503_0_gram176_right_eq box17503_0_gram177_checked box17503_0_gram178_checked

private def box17503_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram175_right.bind (run row17503Orientation.signs 8 0xa341a041403175a1438151a891a451a484a1a371))).map Grid.toRows)
private def box17503_0_gram181_run0 : Option (Grid 11) := box17503_0_gram181_run0Rows.map Grid.ofRows
private theorem box17503_0_gram181_run0_eq : (box17503_0_gram175_right.bind (run row17503Orientation.signs 8 0xa341a041403175a1438151a891a451a484a1a371)) = box17503_0_gram181_run0 := by decide +kernel

private def box17503_0_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram181_run0.bind (run row17503Orientation.signs 2 0xa341a041))).map Grid.toRows)
private def box17503_0_gram181_run8 : Option (Grid 11) := box17503_0_gram181_run8Rows.map Grid.ofRows
private theorem box17503_0_gram181_run8_eq : (box17503_0_gram181_run0.bind (run row17503Orientation.signs 2 0xa341a041)) = box17503_0_gram181_run8 := by decide +kernel

private theorem box17503_0_gram181_run : box17503_0_gram175_right.bind (run row17503Orientation.signs 10 0xa341a041403175a1438151a891a451a484a1a371) = box17503_0_gram181_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa341a041403175a1438151a891a451a484a1a371 box17503_0_gram181_run0_eq (box17503_0_gram181_run8_eq)

private def box17503_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram181_run8 0 0 8 10 (-129615691845373) false).map Grid.toRows)
private def box17503_0_gram181_left : Option (Grid 11) := box17503_0_gram181_leftRows.map Grid.ofRows
private theorem box17503_0_gram181_left_eq : splitChild? row17503Orientation.signs box17503_0_gram181_run8 0 0 8 10 (-129615691845373) false = box17503_0_gram181_left := by decide +kernel

private def box17503_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram181_run8 0 0 8 10 (-129615691845373) true).map Grid.toRows)
private def box17503_0_gram181_right : Option (Grid 11) := box17503_0_gram181_rightRows.map Grid.ofRows
private theorem box17503_0_gram181_right_eq : splitChild? row17503Orientation.signs box17503_0_gram181_run8 0 0 8 10 (-129615691845373) true = box17503_0_gram181_right := by decide +kernel

private def box17503_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram181_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381a94121a053a891a851a8a28584a1a081))).map Grid.toRows)
private def box17503_0_gram182_run0 : Option (Grid 11) := box17503_0_gram182_run0Rows.map Grid.ofRows
private theorem box17503_0_gram182_run0_eq : (box17503_0_gram181_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381a94121a053a891a851a8a28584a1a081)) = box17503_0_gram182_run0 := by decide +kernel

private def box17503_0_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram182_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381))).map Grid.toRows)
private def box17503_0_gram182_run8 : Option (Grid 11) := box17503_0_gram182_run8Rows.map Grid.ofRows
private theorem box17503_0_gram182_run8_eq : (box17503_0_gram182_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381)) = box17503_0_gram182_run8 := by decide +kernel

private def box17503_0_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram182_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231213032a882a5a271))).map Grid.toRows)
private def box17503_0_gram182_run16 : Option (Grid 11) := box17503_0_gram182_run16Rows.map Grid.ofRows
private theorem box17503_0_gram182_run16_eq : (box17503_0_gram182_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231213032a882a5a271)) = box17503_0_gram182_run16 := by decide +kernel

private def box17503_0_gram182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram182_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_0_gram182_run24 : Option (Grid 11) := box17503_0_gram182_run24Rows.map Grid.ofRows
private theorem box17503_0_gram182_run24_eq : (box17503_0_gram182_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_0_gram182_run24 := by decide +kernel

private theorem box17503_0_gram182_run : box17503_0_gram181_left.bind (run row17503Orientation.signs 25 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381a94121a053a891a851a8a28584a1a081) = box17503_0_gram182_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381a94121a053a891a851a8a28584a1a081 box17503_0_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381 box17503_0_gram182_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a77296a28592a18231213032a882a5a271 box17503_0_gram182_run16_eq (box17503_0_gram182_run24_eq)))

def box17503_0_gram182 : Tree 11 := .close 25 0x21a77296a28592a18231213032a882a5a271a341729671a4745397a154a192a14381a94121a053a891a851a8a28584a1a081
private theorem box17503_0_gram182_checked : box17503_0_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram181_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram182_run (by decide +kernel)

private def box17503_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram181_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8))).map Grid.toRows)
private def box17503_0_gram183_run0 : Option (Grid 11) := box17503_0_gram183_run0Rows.map Grid.ofRows
private theorem box17503_0_gram183_run0_eq : (box17503_0_gram181_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8)) = box17503_0_gram183_run0 := by decide +kernel

private theorem box17503_0_gram183_run : box17503_0_gram181_right.bind (run row17503Orientation.signs 6 0x97a154a1a94153a891a851a8) = box17503_0_gram183_run0 :=
  box17503_0_gram183_run0_eq

private def box17503_0_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram183_run0 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram183_left : Option (Grid 11) := box17503_0_gram183_leftRows.map Grid.ofRows
private theorem box17503_0_gram183_left_eq : splitChild? row17503Orientation.signs box17503_0_gram183_run0 0 0 1 8 (182077942953354) false = box17503_0_gram183_left := by decide +kernel

private def box17503_0_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram183_run0 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram183_right : Option (Grid 11) := box17503_0_gram183_rightRows.map Grid.ofRows
private theorem box17503_0_gram183_right_eq : splitChild? row17503Orientation.signs box17503_0_gram183_run0 0 0 1 8 (182077942953354) true = box17503_0_gram183_right := by decide +kernel

private def box17503_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram183_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4a08374539543a38193814381a0818031))).map Grid.toRows)
private def box17503_0_gram184_run0 : Option (Grid 11) := box17503_0_gram184_run0Rows.map Grid.ofRows
private theorem box17503_0_gram184_run0_eq : (box17503_0_gram183_left.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4a08374539543a38193814381a0818031)) = box17503_0_gram184_run0 := by decide +kernel

private def box17503_0_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram184_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4))).map Grid.toRows)
private def box17503_0_gram184_run8 : Option (Grid 11) := box17503_0_gram184_run8Rows.map Grid.ofRows
private theorem box17503_0_gram184_run8_eq : (box17503_0_gram184_run0.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4)) = box17503_0_gram184_run8 := by decide +kernel

private def box17503_0_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram184_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a985954354a192a1))).map Grid.toRows)
private def box17503_0_gram184_run16 : Option (Grid 11) := box17503_0_gram184_run16Rows.map Grid.ofRows
private theorem box17503_0_gram184_run16_eq : (box17503_0_gram184_run8.bind (run row17503Orientation.signs 8 0x8051512021a950a89276a985954354a192a1)) = box17503_0_gram184_run16 := by decide +kernel

private def box17503_0_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram184_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_0_gram184_run24 : Option (Grid 11) := box17503_0_gram184_run24Rows.map Grid.ofRows
private theorem box17503_0_gram184_run24_eq : (box17503_0_gram184_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_0_gram184_run24 := by decide +kernel

private theorem box17503_0_gram184_run : box17503_0_gram183_left.bind (run row17503Orientation.signs 25 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4a08374539543a38193814381a0818031) = box17503_0_gram184_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4a08374539543a38193814381a0818031 box17503_0_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4 box17503_0_gram184_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a950a89276a985954354a192a1 box17503_0_gram184_run16_eq (box17503_0_gram184_run24_eq)))

def box17503_0_gram184 : Tree 11 := .close 25 0x8051512021a950a89276a985954354a192a172a1a081a25121a053a851a8519871a4a08374539543a38193814381a0818031
private theorem box17503_0_gram184_checked : box17503_0_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram183_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram184_run (by decide +kernel)

private def box17503_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram183_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a053a891a851a87453a3814381a0818431))).map Grid.toRows)
private def box17503_0_gram185_run0 : Option (Grid 11) := box17503_0_gram185_run0Rows.map Grid.ofRows
private theorem box17503_0_gram185_run0_eq : (box17503_0_gram183_right.bind (run row17503Orientation.signs 8 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a053a891a851a87453a3814381a0818431)) = box17503_0_gram185_run0 := by decide +kernel

private def box17503_0_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram185_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a0))).map Grid.toRows)
private def box17503_0_gram185_run8 : Option (Grid 11) := box17503_0_gram185_run8Rows.map Grid.ofRows
private theorem box17503_0_gram185_run8_eq : (box17503_0_gram185_run0.bind (run row17503Orientation.signs 8 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a0)) = box17503_0_gram185_run8 := by decide +kernel

private def box17503_0_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram185_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4))).map Grid.toRows)
private def box17503_0_gram185_run16 : Option (Grid 11) := box17503_0_gram185_run16Rows.map Grid.ofRows
private theorem box17503_0_gram185_run16_eq : (box17503_0_gram185_run8.bind (run row17503Orientation.signs 8 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4)) = box17503_0_gram185_run16 := by decide +kernel

private def box17503_0_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram185_run16.bind (run row17503Orientation.signs 6 0x927697a474a192a1a271a251))).map Grid.toRows)
private def box17503_0_gram185_run24 : Option (Grid 11) := box17503_0_gram185_run24Rows.map Grid.ofRows
private theorem box17503_0_gram185_run24_eq : (box17503_0_gram185_run16.bind (run row17503Orientation.signs 6 0x927697a474a192a1a271a251)) = box17503_0_gram185_run24 := by decide +kernel

private theorem box17503_0_gram185_run : box17503_0_gram183_right.bind (run row17503Orientation.signs 30 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a053a891a851a87453a3814381a0818431) = box17503_0_gram185_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a053a891a851a87453a3814381a0818431 box17503_0_gram185_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a0 box17503_0_gram185_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4 box17503_0_gram185_run16_eq (box17503_0_gram185_run24_eq)))

def box17503_0_gram185 : Tree 11 := .close 30 0x927697a474a192a1a271a2517251a94121a091a851987296a98571a4954354a192a19381a941a041403121a053a891a851a87453a3814381a0818431
private theorem box17503_0_gram185_checked : box17503_0_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram183_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram185_run (by decide +kernel)

def box17503_0_gram183 : Tree 11 := .split 6 0x97a154a1a94153a891a851a8 1 8 (182077942953354) box17503_0_gram184 box17503_0_gram185
private theorem box17503_0_gram183_checked : box17503_0_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram181_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram183_run box17503_0_gram183_left_eq box17503_0_gram183_right_eq box17503_0_gram184_checked box17503_0_gram185_checked

def box17503_0_gram181 : Tree 11 := .split 10 0xa341a041403175a1438151a891a451a484a1a371 8 10 (-129615691845373) box17503_0_gram182 box17503_0_gram183
private theorem box17503_0_gram181_checked : box17503_0_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram175_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram181_run box17503_0_gram181_left_eq box17503_0_gram181_right_eq box17503_0_gram182_checked box17503_0_gram183_checked

def box17503_0_gram175 : Tree 11 := .split 2 0x84318031 1 10 (77590166124592) box17503_0_gram176 box17503_0_gram181
private theorem box17503_0_gram175_checked : box17503_0_gram175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram165_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram175_run box17503_0_gram175_left_eq box17503_0_gram175_right_eq box17503_0_gram176_checked box17503_0_gram181_checked

def box17503_0_gram165 : Tree 11 := .split 2 0x75a8a285 1 8 (169508286910362) box17503_0_gram166 box17503_0_gram175
private theorem box17503_0_gram165_checked : box17503_0_gram165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram164_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram165_run box17503_0_gram165_left_eq box17503_0_gram165_right_eq box17503_0_gram166_checked box17503_0_gram175_checked

private def box17503_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram164_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_0_gram186_run0 : Option (Grid 11) := box17503_0_gram186_run0Rows.map Grid.ofRows
private theorem box17503_0_gram186_run0_eq : (box17503_0_gram164_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_0_gram186_run0 := by decide +kernel

private theorem box17503_0_gram186_run : box17503_0_gram164_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_0_gram186_run0 :=
  box17503_0_gram186_run0_eq

private def box17503_0_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram186_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram186_left : Option (Grid 11) := box17503_0_gram186_leftRows.map Grid.ofRows
private theorem box17503_0_gram186_left_eq : splitChild? row17503Orientation.signs box17503_0_gram186_run0 0 0 1 8 (169508286910362) false = box17503_0_gram186_left := by decide +kernel

private def box17503_0_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram186_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram186_right : Option (Grid 11) := box17503_0_gram186_rightRows.map Grid.ofRows
private theorem box17503_0_gram186_right_eq : splitChild? row17503Orientation.signs box17503_0_gram186_run0 0 0 1 8 (169508286910362) true = box17503_0_gram186_right := by decide +kernel

private def box17503_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram186_left.bind (run row17503Orientation.signs 6 0x518353a851a8a083a3818031))).map Grid.toRows)
private def box17503_0_gram187_run0 : Option (Grid 11) := box17503_0_gram187_run0Rows.map Grid.ofRows
private theorem box17503_0_gram187_run0_eq : (box17503_0_gram186_left.bind (run row17503Orientation.signs 6 0x518353a851a8a083a3818031)) = box17503_0_gram187_run0 := by decide +kernel

private theorem box17503_0_gram187_run : box17503_0_gram186_left.bind (run row17503Orientation.signs 6 0x518353a851a8a083a3818031) = box17503_0_gram187_run0 :=
  box17503_0_gram187_run0_eq

private def box17503_0_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram187_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram187_left : Option (Grid 11) := box17503_0_gram187_leftRows.map Grid.ofRows
private theorem box17503_0_gram187_left_eq : splitChild? row17503Orientation.signs box17503_0_gram187_run0 0 0 1 10 (77590166124592) false = box17503_0_gram187_left := by decide +kernel

private def box17503_0_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram187_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram187_right : Option (Grid 11) := box17503_0_gram187_rightRows.map Grid.ofRows
private theorem box17503_0_gram187_right_eq : splitChild? row17503Orientation.signs box17503_0_gram187_run0 0 0 1 10 (77590166124592) true = box17503_0_gram187_right := by decide +kernel

private def box17503_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram187_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a85187918487a375a184a140a1a381a081))).map Grid.toRows)
private def box17503_0_gram188_run0 : Option (Grid 11) := box17503_0_gram188_run0Rows.map Grid.ofRows
private theorem box17503_0_gram188_run0_eq : (box17503_0_gram187_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a85187918487a375a184a140a1a381a081)) = box17503_0_gram188_run0 := by decide +kernel

private def box17503_0_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram188_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a8))).map Grid.toRows)
private def box17503_0_gram188_run8 : Option (Grid 11) := box17503_0_gram188_run8Rows.map Grid.ofRows
private theorem box17503_0_gram188_run8_eq : (box17503_0_gram188_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a8)) = box17503_0_gram188_run8 := by decide +kernel

private def box17503_0_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram188_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a08771a4))).map Grid.toRows)
private def box17503_0_gram188_run16 : Option (Grid 11) := box17503_0_gram188_run16Rows.map Grid.ofRows
private theorem box17503_0_gram188_run16_eq : (box17503_0_gram188_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a021a0a9805187a08771a4)) = box17503_0_gram188_run16 := by decide +kernel

private def box17503_0_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram188_run16.bind (run row17503Orientation.signs 4 0x7296728575a192a1))).map Grid.toRows)
private def box17503_0_gram188_run24 : Option (Grid 11) := box17503_0_gram188_run24Rows.map Grid.ofRows
private theorem box17503_0_gram188_run24_eq : (box17503_0_gram188_run16.bind (run row17503Orientation.signs 4 0x7296728575a192a1)) = box17503_0_gram188_run24 := by decide +kernel

private theorem box17503_0_gram188_run : box17503_0_gram187_left.bind (run row17503Orientation.signs 28 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a85187918487a375a184a140a1a381a081) = box17503_0_gram188_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a85187918487a375a184a140a1a381a081 box17503_0_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a8 box17503_0_gram188_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x7296728575a192a19781a25182a021a0a9805187a08771a4 box17503_0_gram188_run16_eq (box17503_0_gram188_run24_eq)))

def box17503_0_gram188 : Tree 11 := .close 28 0x7296728575a192a19781a25182a021a0a9805187a08771a4918387a175a174a17481a251904151a85187918487a375a184a140a1a381a081
private theorem box17503_0_gram188_checked : box17503_0_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram187_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram188_run (by decide +kernel)

private def box17503_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram187_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a087708387a175a175a8918487a384a1a081a371))).map Grid.toRows)
private def box17503_0_gram189_run0 : Option (Grid 11) := box17503_0_gram189_run0Rows.map Grid.ofRows
private theorem box17503_0_gram189_run0_eq : (box17503_0_gram187_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a087708387a175a175a8918487a384a1a081a371)) = box17503_0_gram189_run0 := by decide +kernel

private def box17503_0_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram189_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a0877083))).map Grid.toRows)
private def box17503_0_gram189_run8 : Option (Grid 11) := box17503_0_gram189_run8Rows.map Grid.ofRows
private theorem box17503_0_gram189_run8_eq : (box17503_0_gram189_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a0877083)) = box17503_0_gram189_run8 := by decide +kernel

private def box17503_0_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram189_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a4))).map Grid.toRows)
private def box17503_0_gram189_run16 : Option (Grid 11) := box17503_0_gram189_run16Rows.map Grid.ofRows
private theorem box17503_0_gram189_run16_eq : (box17503_0_gram189_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a4)) = box17503_0_gram189_run16 := by decide +kernel

private def box17503_0_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram189_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a285728597a4a974))).map Grid.toRows)
private def box17503_0_gram189_run24 : Option (Grid 11) := box17503_0_gram189_run24Rows.map Grid.ofRows
private theorem box17503_0_gram189_run24_eq : (box17503_0_gram189_run16.bind (run row17503Orientation.signs 7 0xa21021a99276a285728597a4a974)) = box17503_0_gram189_run24 := by decide +kernel

private theorem box17503_0_gram189_run : box17503_0_gram187_right.bind (run row17503Orientation.signs 31 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a087708387a175a175a8918487a384a1a081a371) = box17503_0_gram189_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a087708387a175a175a8918487a384a1a081a371 box17503_0_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a0877083 box17503_0_gram189_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a4 box17503_0_gram189_run16_eq (box17503_0_gram189_run24_eq)))

def box17503_0_gram189 : Tree 11 := .close 31 0xa21021a99276a285728597a4a974a07375a174a1a37182a0518782a597a471a474a17481a25151a85187a087708387a175a175a8918487a384a1a081a371
private theorem box17503_0_gram189_checked : box17503_0_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram187_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram189_run (by decide +kernel)

def box17503_0_gram187 : Tree 11 := .split 6 0x518353a851a8a083a3818031 1 10 (77590166124592) box17503_0_gram188 box17503_0_gram189
private theorem box17503_0_gram187_checked : box17503_0_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram186_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram187_run box17503_0_gram187_left_eq box17503_0_gram187_right_eq box17503_0_gram188_checked box17503_0_gram189_checked

private def box17503_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram186_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_0_gram190_run0 : Option (Grid 11) := box17503_0_gram190_run0Rows.map Grid.ofRows
private theorem box17503_0_gram190_run0_eq : (box17503_0_gram186_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_0_gram190_run0 := by decide +kernel

private theorem box17503_0_gram190_run : box17503_0_gram186_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_0_gram190_run0 :=
  box17503_0_gram190_run0_eq

private def box17503_0_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram190_run0 0 0 1 10 (77590166124592) false).map Grid.toRows)
private def box17503_0_gram190_left : Option (Grid 11) := box17503_0_gram190_leftRows.map Grid.ofRows
private theorem box17503_0_gram190_left_eq : splitChild? row17503Orientation.signs box17503_0_gram190_run0 0 0 1 10 (77590166124592) false = box17503_0_gram190_left := by decide +kernel

private def box17503_0_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram190_run0 0 0 1 10 (77590166124592) true).map Grid.toRows)
private def box17503_0_gram190_right : Option (Grid 11) := box17503_0_gram190_rightRows.map Grid.ofRows
private theorem box17503_0_gram190_right_eq : splitChild? row17503Orientation.signs box17503_0_gram190_run0 0 0 1 10 (77590166124592) true = box17503_0_gram190_right := by decide +kernel

private def box17503_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram190_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram191_run0 : Option (Grid 11) := box17503_0_gram191_run0Rows.map Grid.ofRows
private theorem box17503_0_gram191_run0_eq : (box17503_0_gram190_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram191_run0 := by decide +kernel

private theorem box17503_0_gram191_run : box17503_0_gram190_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram191_run0 :=
  box17503_0_gram191_run0_eq

private def box17503_0_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram191_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram191_left : Option (Grid 11) := box17503_0_gram191_leftRows.map Grid.ofRows
private theorem box17503_0_gram191_left_eq : splitChild? row17503Orientation.signs box17503_0_gram191_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram191_left := by decide +kernel

private def box17503_0_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram191_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram191_right : Option (Grid 11) := box17503_0_gram191_rightRows.map Grid.ofRows
private theorem box17503_0_gram191_right_eq : splitChild? row17503Orientation.signs box17503_0_gram191_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram191_right := by decide +kernel

private def box17503_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram191_left.bind (run row17503Orientation.signs 3 0xa04140314381))).map Grid.toRows)
private def box17503_0_gram192_run0 : Option (Grid 11) := box17503_0_gram192_run0Rows.map Grid.ofRows
private theorem box17503_0_gram192_run0_eq : (box17503_0_gram191_left.bind (run row17503Orientation.signs 3 0xa04140314381)) = box17503_0_gram192_run0 := by decide +kernel

private theorem box17503_0_gram192_run : box17503_0_gram191_left.bind (run row17503Orientation.signs 3 0xa04140314381) = box17503_0_gram192_run0 :=
  box17503_0_gram192_run0_eq

private def box17503_0_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram192_run0 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram192_left : Option (Grid 11) := box17503_0_gram192_leftRows.map Grid.ofRows
private theorem box17503_0_gram192_left_eq : splitChild? row17503Orientation.signs box17503_0_gram192_run0 0 0 1 8 (182077942953354) false = box17503_0_gram192_left := by decide +kernel

private def box17503_0_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram192_run0 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram192_right : Option (Grid 11) := box17503_0_gram192_rightRows.map Grid.ofRows
private theorem box17503_0_gram192_right_eq : splitChild? row17503Orientation.signs box17503_0_gram192_run0 0 0 1 8 (182077942953354) true = box17503_0_gram192_right := by decide +kernel

private def box17503_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram192_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_0_gram193_run0 : Option (Grid 11) := box17503_0_gram193_run0Rows.map Grid.ofRows
private theorem box17503_0_gram193_run0_eq : (box17503_0_gram192_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a981a251215051a850a8918484a1a081)) = box17503_0_gram193_run0 := by decide +kernel

private def box17503_0_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram193_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_0_gram193_run8 : Option (Grid 11) := box17503_0_gram193_run8Rows.map Grid.ofRows
private theorem box17503_0_gram193_run8_eq : (box17503_0_gram193_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_0_gram193_run8 := by decide +kernel

private theorem box17503_0_gram193_run : box17503_0_gram192_left.bind (run row17503Orientation.signs 12 0x927697a192a172a1a981a251215051a850a8918484a1a081) = box17503_0_gram193_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a981a251215051a850a8918484a1a081 box17503_0_gram193_run0_eq (box17503_0_gram193_run8_eq)

def box17503_0_gram193 : Tree 11 := .close 12 0x927697a192a172a1a981a251215051a850a8918484a1a081
private theorem box17503_0_gram193_checked : box17503_0_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram192_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram193_run (by decide +kernel)

private def box17503_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram192_right.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a251512051a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_0_gram194_run0 : Option (Grid 11) := box17503_0_gram194_run0Rows.map Grid.ofRows
private theorem box17503_0_gram194_run0_eq : (box17503_0_gram192_right.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a251512051a850a8918487a384a1a381a0818031)) = box17503_0_gram194_run0 := by decide +kernel

private def box17503_0_gram194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram194_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a2515120))).map Grid.toRows)
private def box17503_0_gram194_run8 : Option (Grid 11) := box17503_0_gram194_run8Rows.map Grid.ofRows
private theorem box17503_0_gram194_run8_eq : (box17503_0_gram194_run0.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a2515120)) = box17503_0_gram194_run8 := by decide +kernel

private def box17503_0_gram194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram194_run8.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a0))).map Grid.toRows)
private def box17503_0_gram194_run16 : Option (Grid 11) := box17503_0_gram194_run16Rows.map Grid.ofRows
private theorem box17503_0_gram194_run16_eq : (box17503_0_gram194_run8.bind (run row17503Orientation.signs 8 0x927692a19781a2517251a941873121a0)) = box17503_0_gram194_run16 := by decide +kernel

private theorem box17503_0_gram194_run : box17503_0_gram192_right.bind (run row17503Orientation.signs 24 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a251512051a850a8918487a384a1a381a0818031) = box17503_0_gram194_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a251512051a850a8918487a384a1a381a0818031 box17503_0_gram194_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a2515120 box17503_0_gram194_run8_eq (box17503_0_gram194_run16_eq))

def box17503_0_gram194 : Tree 11 := .close 24 0x927692a19781a2517251a941873121a091a851a871a487a175a17481a251512051a850a8918487a384a1a381a0818031
private theorem box17503_0_gram194_checked : box17503_0_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram192_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram194_run (by decide +kernel)

def box17503_0_gram192 : Tree 11 := .split 3 0xa04140314381 1 8 (182077942953354) box17503_0_gram193 box17503_0_gram194
private theorem box17503_0_gram192_checked : box17503_0_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram191_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram192_run box17503_0_gram192_left_eq box17503_0_gram192_right_eq box17503_0_gram193_checked box17503_0_gram194_checked

private def box17503_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram191_right.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a0879384518387a14381a08153a887a3a08384a1a381))).map Grid.toRows)
private def box17503_0_gram195_run0 : Option (Grid 11) := box17503_0_gram195_run0Rows.map Grid.ofRows
private theorem box17503_0_gram195_run0_eq : (box17503_0_gram191_right.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a0879384518387a14381a08153a887a3a08384a1a381)) = box17503_0_gram195_run0 := by decide +kernel

private def box17503_0_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram195_run0.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a08793845183))).map Grid.toRows)
private def box17503_0_gram195_run8 : Option (Grid 11) := box17503_0_gram195_run8Rows.map Grid.ofRows
private theorem box17503_0_gram195_run8_eq : (box17503_0_gram195_run0.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a08793845183)) = box17503_0_gram195_run8 := by decide +kernel

private def box17503_0_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram195_run8.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a1))).map Grid.toRows)
private def box17503_0_gram195_run16 : Option (Grid 11) := box17503_0_gram195_run16Rows.map Grid.ofRows
private theorem box17503_0_gram195_run16_eq : (box17503_0_gram195_run8.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a1)) = box17503_0_gram195_run16 := by decide +kernel

private def box17503_0_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram195_run16.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a25172514251))).map Grid.toRows)
private def box17503_0_gram195_run24 : Option (Grid 11) := box17503_0_gram195_run24Rows.map Grid.ofRows
private theorem box17503_0_gram195_run24_eq : (box17503_0_gram195_run16.bind (run row17503Orientation.signs 8 0x321021a9927697853294a974954354a142a1a25172514251)) = box17503_0_gram195_run24 := by decide +kernel

private def box17503_0_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram195_run24.bind (run row17503Orientation.signs 4 0x321021a992769785))).map Grid.toRows)
private def box17503_0_gram195_run32 : Option (Grid 11) := box17503_0_gram195_run32Rows.map Grid.ofRows
private theorem box17503_0_gram195_run32_eq : (box17503_0_gram195_run24.bind (run row17503Orientation.signs 4 0x321021a992769785)) = box17503_0_gram195_run32 := by decide +kernel

private theorem box17503_0_gram195_run : box17503_0_gram191_right.bind (run row17503Orientation.signs 36 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a0879384518387a14381a08153a887a3a08384a1a381) = box17503_0_gram195_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a0879384518387a14381a08153a887a3a08384a1a381 box17503_0_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a08793845183 box17503_0_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a1 box17503_0_gram195_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a9927697853294a974954354a142a1a25172514251 box17503_0_gram195_run24_eq (box17503_0_gram195_run32_eq))))

def box17503_0_gram195 : Tree 11 := .close 36 0x321021a9927697853294a974954354a142a1a2517251425121a051874296927697a475a174a154a17481a251725175a851a8a0879384518387a14381a08153a887a3a08384a1a381
private theorem box17503_0_gram195_checked : box17503_0_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram195_run (by decide +kernel)

def box17503_0_gram191 : Tree 11 := .split 1 0xa371 8 10 (-103602928984983) box17503_0_gram192 box17503_0_gram195
private theorem box17503_0_gram191_checked : box17503_0_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram190_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram191_run box17503_0_gram191_left_eq box17503_0_gram191_right_eq box17503_0_gram192_checked box17503_0_gram195_checked

private def box17503_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram190_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4))).map Grid.toRows)
private def box17503_0_gram196_run0 : Option (Grid 11) := box17503_0_gram196_run0Rows.map Grid.ofRows
private theorem box17503_0_gram196_run0_eq : (box17503_0_gram190_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4)) = box17503_0_gram196_run0 := by decide +kernel

private theorem box17503_0_gram196_run : box17503_0_gram190_right.bind (run row17503Orientation.signs 4 0x75a151a891a451a4) = box17503_0_gram196_run0 :=
  box17503_0_gram196_run0_eq

private def box17503_0_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram196_run0 0 0 8 10 (-103602928984983) false).map Grid.toRows)
private def box17503_0_gram196_left : Option (Grid 11) := box17503_0_gram196_leftRows.map Grid.ofRows
private theorem box17503_0_gram196_left_eq : splitChild? row17503Orientation.signs box17503_0_gram196_run0 0 0 8 10 (-103602928984983) false = box17503_0_gram196_left := by decide +kernel

private def box17503_0_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram196_run0 0 0 8 10 (-103602928984983) true).map Grid.toRows)
private def box17503_0_gram196_right : Option (Grid 11) := box17503_0_gram196_rightRows.map Grid.ofRows
private theorem box17503_0_gram196_right_eq : splitChild? row17503Orientation.signs box17503_0_gram196_run0 0 0 8 10 (-103602928984983) true = box17503_0_gram196_right := by decide +kernel

private def box17503_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram196_left.bind (run row17503Orientation.signs 8 0xa041403154a1438191a851a8a28584a1))).map Grid.toRows)
private def box17503_0_gram197_run0 : Option (Grid 11) := box17503_0_gram197_run0Rows.map Grid.ofRows
private theorem box17503_0_gram197_run0_eq : (box17503_0_gram196_left.bind (run row17503Orientation.signs 8 0xa041403154a1438191a851a8a28584a1)) = box17503_0_gram197_run0 := by decide +kernel

private theorem box17503_0_gram197_run : box17503_0_gram196_left.bind (run row17503Orientation.signs 8 0xa041403154a1438191a851a8a28584a1) = box17503_0_gram197_run0 :=
  box17503_0_gram197_run0_eq

private def box17503_0_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram197_run0 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram197_left : Option (Grid 11) := box17503_0_gram197_leftRows.map Grid.ofRows
private theorem box17503_0_gram197_left_eq : splitChild? row17503Orientation.signs box17503_0_gram197_run0 0 0 1 8 (182077942953354) false = box17503_0_gram197_left := by decide +kernel

private def box17503_0_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram197_run0 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram197_right : Option (Grid 11) := box17503_0_gram197_rightRows.map Grid.ofRows
private theorem box17503_0_gram197_right_eq : splitChild? row17503Orientation.signs box17503_0_gram197_run0 0 0 1 8 (182077942953354) true = box17503_0_gram197_right := by decide +kernel

private def box17503_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram197_left.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a251a941215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_0_gram198_run0 : Option (Grid 11) := box17503_0_gram198_run0Rows.map Grid.ofRows
private theorem box17503_0_gram198_run0_eq : (box17503_0_gram197_left.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a251a941215051a850a8918484a1a0818031)) = box17503_0_gram198_run0 := by decide +kernel

private def box17503_0_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram198_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a251))).map Grid.toRows)
private def box17503_0_gram198_run8 : Option (Grid 11) := box17503_0_gram198_run8Rows.map Grid.ofRows
private theorem box17503_0_gram198_run8_eq : (box17503_0_gram198_run0.bind (run row17503Orientation.signs 8 0x21a721977296927697a192a172a1a251)) = box17503_0_gram198_run8 := by decide +kernel

private theorem box17503_0_gram198_run : box17503_0_gram197_left.bind (run row17503Orientation.signs 16 0x21a721977296927697a192a172a1a251a941215051a850a8918484a1a0818031) = box17503_0_gram198_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a721977296927697a192a172a1a251a941215051a850a8918484a1a0818031 box17503_0_gram198_run0_eq (box17503_0_gram198_run8_eq)

def box17503_0_gram198 : Tree 11 := .close 16 0x21a721977296927697a192a172a1a251a941215051a850a8918484a1a0818031
private theorem box17503_0_gram198_checked : box17503_0_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram198_run (by decide +kernel)

private def box17503_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram197_right.bind (run row17503Orientation.signs 8 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a0512053a891a851a850a8a381a08184318031))).map Grid.toRows)
private def box17503_0_gram199_run0 : Option (Grid 11) := box17503_0_gram199_run0Rows.map Grid.ofRows
private theorem box17503_0_gram199_run0_eq : (box17503_0_gram197_right.bind (run row17503Orientation.signs 8 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a0512053a891a851a850a8a381a08184318031)) = box17503_0_gram199_run0 := by decide +kernel

private def box17503_0_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram199_run0.bind (run row17503Orientation.signs 8 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a05120))).map Grid.toRows)
private def box17503_0_gram199_run8 : Option (Grid 11) := box17503_0_gram199_run8Rows.map Grid.ofRows
private theorem box17503_0_gram199_run8_eq : (box17503_0_gram199_run0.bind (run row17503Orientation.signs 8 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a05120)) = box17503_0_gram199_run8 := by decide +kernel

private def box17503_0_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram199_run8.bind (run row17503Orientation.signs 8 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a1))).map Grid.toRows)
private def box17503_0_gram199_run16 : Option (Grid 11) := box17503_0_gram199_run16Rows.map Grid.ofRows
private theorem box17503_0_gram199_run16_eq : (box17503_0_gram199_run8.bind (run row17503Orientation.signs 8 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a1)) = box17503_0_gram199_run16 := by decide +kernel

private def box17503_0_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram199_run16.bind (run row17503Orientation.signs 6 0x729697a474a192a1a2517251))).map Grid.toRows)
private def box17503_0_gram199_run24 : Option (Grid 11) := box17503_0_gram199_run24Rows.map Grid.ofRows
private theorem box17503_0_gram199_run24_eq : (box17503_0_gram199_run16.bind (run row17503Orientation.signs 6 0x729697a474a192a1a2517251)) = box17503_0_gram199_run24 := by decide +kernel

private theorem box17503_0_gram199_run : box17503_0_gram197_right.bind (run row17503Orientation.signs 30 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a0512053a891a851a850a8a381a08184318031) = box17503_0_gram199_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a0512053a891a851a850a8a381a08184318031 box17503_0_gram199_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a05120 box17503_0_gram199_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a1 box17503_0_gram199_run16_eq (box17503_0_gram199_run24_eq)))

def box17503_0_gram199 : Tree 11 := .close 30 0x729697a474a192a1a2517251a94121a091a851a8a98571a4954375a174a154a1938143817451a25121a0512053a891a851a850a8a381a08184318031
private theorem box17503_0_gram199_checked : box17503_0_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram197_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram199_run (by decide +kernel)

def box17503_0_gram197 : Tree 11 := .split 8 0xa041403154a1438191a851a8a28584a1 1 8 (182077942953354) box17503_0_gram198 box17503_0_gram199
private theorem box17503_0_gram197_checked : box17503_0_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram196_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram197_run box17503_0_gram197_left_eq box17503_0_gram197_right_eq box17503_0_gram198_checked box17503_0_gram199_checked

private def box17503_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram196_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_0_gram200_run0 : Option (Grid 11) := box17503_0_gram200_run0Rows.map Grid.ofRows
private theorem box17503_0_gram200_run0_eq : (box17503_0_gram196_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_0_gram200_run0 := by decide +kernel

private theorem box17503_0_gram200_run : box17503_0_gram196_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_0_gram200_run0 :=
  box17503_0_gram200_run0_eq

private def box17503_0_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram200_run0 0 0 1 8 (182077942953354) false).map Grid.toRows)
private def box17503_0_gram200_left : Option (Grid 11) := box17503_0_gram200_leftRows.map Grid.ofRows
private theorem box17503_0_gram200_left_eq : splitChild? row17503Orientation.signs box17503_0_gram200_run0 0 0 1 8 (182077942953354) false = box17503_0_gram200_left := by decide +kernel

private def box17503_0_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram200_run0 0 0 1 8 (182077942953354) true).map Grid.toRows)
private def box17503_0_gram200_right : Option (Grid 11) := box17503_0_gram200_rightRows.map Grid.ofRows
private theorem box17503_0_gram200_right_eq : splitChild? row17503Orientation.signs box17503_0_gram200_run0 0 0 1 8 (182077942953354) true = box17503_0_gram200_right := by decide +kernel

private def box17503_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram200_left.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_0_gram201_run0 : Option (Grid 11) := box17503_0_gram201_run0Rows.map Grid.ofRows
private theorem box17503_0_gram201_run0_eq : (box17503_0_gram200_left.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031)) = box17503_0_gram201_run0 := by decide +kernel

private def box17503_0_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram201_run0.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a8))).map Grid.toRows)
private def box17503_0_gram201_run8 : Option (Grid 11) := box17503_0_gram201_run8Rows.map Grid.ofRows
private theorem box17503_0_gram201_run8_eq : (box17503_0_gram201_run0.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a8)) = box17503_0_gram201_run8 := by decide +kernel

private def box17503_0_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram201_run8.bind (run row17503Orientation.signs 7 0x92769785954387a175a154a192a1))).map Grid.toRows)
private def box17503_0_gram201_run16 : Option (Grid 11) := box17503_0_gram201_run16Rows.map Grid.ofRows
private theorem box17503_0_gram201_run16_eq : (box17503_0_gram201_run8.bind (run row17503Orientation.signs 7 0x92769785954387a175a154a192a1)) = box17503_0_gram201_run16 := by decide +kernel

private theorem box17503_0_gram201_run : box17503_0_gram200_left.bind (run row17503Orientation.signs 23 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031) = box17503_0_gram201_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031 box17503_0_gram201_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a8 box17503_0_gram201_run8_eq (box17503_0_gram201_run16_eq))

def box17503_0_gram201 : Tree 11 := .close 23 0x92769785954387a175a154a192a172a1a9814381a251215053a851a850a89384918487a384a1a3814381a0818031
private theorem box17503_0_gram201_checked : box17503_0_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram200_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram201_run (by decide +kernel)

private def box17503_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram200_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a94191a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_0_gram202_run0 : Option (Grid 11) := box17503_0_gram202_run0Rows.map Grid.ofRows
private theorem box17503_0_gram202_run0_eq : (box17503_0_gram200_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a94191a851a850a8918484a1a0818031)) = box17503_0_gram202_run0 := by decide +kernel

private def box17503_0_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram202_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251))).map Grid.toRows)
private def box17503_0_gram202_run8 : Option (Grid 11) := box17503_0_gram202_run8Rows.map Grid.ofRows
private theorem box17503_0_gram202_run8_eq : (box17503_0_gram202_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251)) = box17503_0_gram202_run8 := by decide +kernel

private theorem box17503_0_gram202_run : box17503_0_gram200_right.bind (run row17503Orientation.signs 14 0x512021a9927697a172a1a251a94191a851a850a8918484a1a0818031) = box17503_0_gram202_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a172a1a251a94191a851a850a8918484a1a0818031 box17503_0_gram202_run0_eq (box17503_0_gram202_run8_eq)

def box17503_0_gram202 : Tree 11 := .close 14 0x512021a9927697a172a1a251a94191a851a850a8918484a1a0818031
private theorem box17503_0_gram202_checked : box17503_0_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram200_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram202_run (by decide +kernel)

def box17503_0_gram200 : Tree 11 := .split 2 0xa083a381 1 8 (182077942953354) box17503_0_gram201 box17503_0_gram202
private theorem box17503_0_gram200_checked : box17503_0_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram196_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram200_run box17503_0_gram200_left_eq box17503_0_gram200_right_eq box17503_0_gram201_checked box17503_0_gram202_checked

def box17503_0_gram196 : Tree 11 := .split 4 0x75a151a891a451a4 8 10 (-103602928984983) box17503_0_gram197 box17503_0_gram200
private theorem box17503_0_gram196_checked : box17503_0_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram190_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram196_run box17503_0_gram196_left_eq box17503_0_gram196_right_eq box17503_0_gram197_checked box17503_0_gram200_checked

def box17503_0_gram190 : Tree 11 := .split 2 0x84318031 1 10 (77590166124592) box17503_0_gram191 box17503_0_gram196
private theorem box17503_0_gram190_checked : box17503_0_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram186_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram190_run box17503_0_gram190_left_eq box17503_0_gram190_right_eq box17503_0_gram191_checked box17503_0_gram196_checked

def box17503_0_gram186 : Tree 11 := .split 1 0x75a8 1 8 (169508286910362) box17503_0_gram187 box17503_0_gram190
private theorem box17503_0_gram186_checked : box17503_0_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram164_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram186_run box17503_0_gram186_left_eq box17503_0_gram186_right_eq box17503_0_gram187_checked box17503_0_gram190_checked

def box17503_0_gram164 : Tree 11 := .split 1 0x51a4 8 10 (-116609310415178) box17503_0_gram165 box17503_0_gram186
theorem box17503_0_gram164_checked : box17503_0_gram164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram142_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram164_run box17503_0_gram164_left_eq box17503_0_gram164_right_eq box17503_0_gram165_checked box17503_0_gram186_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
