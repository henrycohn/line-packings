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
private theorem box17503_12_gram1162_run : box17503_12_gram1161_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1161_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1161_left

private def box17503_12_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1161_left 0 0 8 10 (-50680265935301) false).map Grid.toRows)
private def box17503_12_gram1162_left : Option (Grid 11) := box17503_12_gram1162_leftRows.map Grid.ofRows
private theorem box17503_12_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1161_left 0 0 8 10 (-50680265935301) false = box17503_12_gram1162_left := by decide +kernel

private def box17503_12_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1161_left 0 0 8 10 (-50680265935301) true).map Grid.toRows)
private def box17503_12_gram1162_right : Option (Grid 11) := box17503_12_gram1162_rightRows.map Grid.ofRows
private theorem box17503_12_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1161_left 0 0 8 10 (-50680265935301) true = box17503_12_gram1162_right := by decide +kernel

private theorem box17503_12_gram1163_run : box17503_12_gram1162_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1162_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1162_left

private def box17503_12_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1162_left 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram1163_left : Option (Grid 11) := box17503_12_gram1163_leftRows.map Grid.ofRows
private theorem box17503_12_gram1163_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1162_left 0 0 1 8 (55018027423748) false = box17503_12_gram1163_left := by decide +kernel

private def box17503_12_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1162_left 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram1163_right : Option (Grid 11) := box17503_12_gram1163_rightRows.map Grid.ofRows
private theorem box17503_12_gram1163_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1162_left 0 0 1 8 (55018027423748) true = box17503_12_gram1163_right := by decide +kernel

private def box17503_12_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1163_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180a041a18043104381a081a071403184a143817081))).map Grid.toRows)
private def box17503_12_gram1164_run0 : Option (Grid 11) := box17503_12_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1164_run0_eq : (box17503_12_gram1163_left.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180a041a18043104381a081a071403184a143817081)) = box17503_12_gram1164_run0 := by decide +kernel

private def box17503_12_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1164_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180a041a180))).map Grid.toRows)
private def box17503_12_gram1164_run8 : Option (Grid 11) := box17503_12_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1164_run8_eq : (box17503_12_gram1164_run0.bind (run row17503Orientation.signs 8 0x8041403184a043104381a041403184a0a180a041a180)) = box17503_12_gram1164_run8 := by decide +kernel

private def box17503_12_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1164_run8.bind (run row17503Orientation.signs 3 0x8041403184a0))).map Grid.toRows)
private def box17503_12_gram1164_run16 : Option (Grid 11) := box17503_12_gram1164_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1164_run16_eq : (box17503_12_gram1164_run8.bind (run row17503Orientation.signs 3 0x8041403184a0)) = box17503_12_gram1164_run16 := by decide +kernel

private theorem box17503_12_gram1164_run : box17503_12_gram1163_left.bind (run row17503Orientation.signs 19 0x8041403184a043104381a041403184a0a180a041a18043104381a081a071403184a143817081) = box17503_12_gram1164_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8041403184a043104381a041403184a0a180a041a18043104381a081a071403184a143817081 box17503_12_gram1164_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8041403184a043104381a041403184a0a180a041a180 box17503_12_gram1164_run8_eq (box17503_12_gram1164_run16_eq))

def box17503_12_gram1164 : Tree 11 := .close 19 0x8041403184a043104381a041403184a0a180a041a18043104381a081a071403184a143817081
private theorem box17503_12_gram1164_checked : box17503_12_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1163_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1164_run (by decide +kernel)

private def box17503_12_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1163_right.bind (run row17503Orientation.signs 2 0x87318031))).map Grid.toRows)
private def box17503_12_gram1165_run0 : Option (Grid 11) := box17503_12_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1165_run0_eq : (box17503_12_gram1163_right.bind (run row17503Orientation.signs 2 0x87318031)) = box17503_12_gram1165_run0 := by decide +kernel

private theorem box17503_12_gram1165_run : box17503_12_gram1163_right.bind (run row17503Orientation.signs 2 0x87318031) = box17503_12_gram1165_run0 :=
  box17503_12_gram1165_run0_eq

private def box17503_12_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1165_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
private def box17503_12_gram1165_left : Option (Grid 11) := box17503_12_gram1165_leftRows.map Grid.ofRows
private theorem box17503_12_gram1165_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1165_run0 0 0 1 10 (125243122861795) false = box17503_12_gram1165_left := by decide +kernel

private def box17503_12_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1165_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
private def box17503_12_gram1165_right : Option (Grid 11) := box17503_12_gram1165_rightRows.map Grid.ofRows
private theorem box17503_12_gram1165_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1165_run0 0 0 1 10 (125243122861795) true = box17503_12_gram1165_right := by decide +kernel

private def box17503_12_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1165_left.bind (run row17503Orientation.signs 8 0x82a1a2102130321021a0a081a04140814031438184a1))).map Grid.toRows)
private def box17503_12_gram1166_run0 : Option (Grid 11) := box17503_12_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1166_run0_eq : (box17503_12_gram1165_left.bind (run row17503Orientation.signs 8 0x82a1a2102130321021a0a081a04140814031438184a1)) = box17503_12_gram1166_run0 := by decide +kernel

private def box17503_12_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1166_run0.bind (run row17503Orientation.signs 3 0x82a1a2102130))).map Grid.toRows)
private def box17503_12_gram1166_run8 : Option (Grid 11) := box17503_12_gram1166_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1166_run8_eq : (box17503_12_gram1166_run0.bind (run row17503Orientation.signs 3 0x82a1a2102130)) = box17503_12_gram1166_run8 := by decide +kernel

private theorem box17503_12_gram1166_run : box17503_12_gram1165_left.bind (run row17503Orientation.signs 11 0x82a1a2102130321021a0a081a04140814031438184a1) = box17503_12_gram1166_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x82a1a2102130321021a0a081a04140814031438184a1 box17503_12_gram1166_run0_eq (box17503_12_gram1166_run8_eq)

private def box17503_12_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1166_run8 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1166_left : Option (Grid 11) := box17503_12_gram1166_leftRows.map Grid.ofRows
private theorem box17503_12_gram1166_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1166_run8 0 0 8 10 (-75534551577466) false = box17503_12_gram1166_left := by decide +kernel

private def box17503_12_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1166_run8 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1166_right : Option (Grid 11) := box17503_12_gram1166_rightRows.map Grid.ofRows
private theorem box17503_12_gram1166_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1166_run8 0 0 8 10 (-75534551577466) true = box17503_12_gram1166_right := by decide +kernel

private def box17503_12_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1166_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408184a082a0a2854081904184a082a0a285408184a0))).map Grid.toRows)
private def box17503_12_gram1167_run0 : Option (Grid 11) := box17503_12_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1167_run0_eq : (box17503_12_gram1166_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408184a082a0a2854081904184a082a0a285408184a0)) = box17503_12_gram1167_run0 := by decide +kernel

private def box17503_12_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1167_run0.bind (run row17503Orientation.signs 7 0xa28584a082a0a285408184a082a0))).map Grid.toRows)
private def box17503_12_gram1167_run8 : Option (Grid 11) := box17503_12_gram1167_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1167_run8_eq : (box17503_12_gram1167_run0.bind (run row17503Orientation.signs 7 0xa28584a082a0a285408184a082a0)) = box17503_12_gram1167_run8 := by decide +kernel

private theorem box17503_12_gram1167_run : box17503_12_gram1166_left.bind (run row17503Orientation.signs 15 0xa28584a082a0a285408184a082a0a2854081904184a082a0a285408184a0) = box17503_12_gram1167_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28584a082a0a285408184a082a0a2854081904184a082a0a285408184a0 box17503_12_gram1167_run0_eq (box17503_12_gram1167_run8_eq)

private def box17503_12_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1167_run8 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1167_left : Option (Grid 11) := box17503_12_gram1167_leftRows.map Grid.ofRows
private theorem box17503_12_gram1167_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1167_run8 0 0 1 8 (79149352817838) false = box17503_12_gram1167_left := by decide +kernel

private def box17503_12_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1167_run8 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1167_right : Option (Grid 11) := box17503_12_gram1167_rightRows.map Grid.ofRows
private theorem box17503_12_gram1167_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1167_run8 0 0 1 8 (79149352817838) true = box17503_12_gram1167_right := by decide +kernel

private def box17503_12_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1167_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_12_gram1168_run0 : Option (Grid 11) := box17503_12_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1168_run0_eq : (box17503_12_gram1167_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_12_gram1168_run0 := by decide +kernel

private theorem box17503_12_gram1168_run : box17503_12_gram1167_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_12_gram1168_run0 :=
  box17503_12_gram1168_run0_eq

def box17503_12_gram1168 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_12_gram1168_checked : box17503_12_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1167_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1168_run (by decide +kernel)

private def box17503_12_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1167_right.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031))).map Grid.toRows)
private def box17503_12_gram1169_run0 : Option (Grid 11) := box17503_12_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1169_run0_eq : (box17503_12_gram1167_right.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031)) = box17503_12_gram1169_run0 := by decide +kernel

private def box17503_12_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1169_run0.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a0))).map Grid.toRows)
private def box17503_12_gram1169_run8 : Option (Grid 11) := box17503_12_gram1169_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1169_run8_eq : (box17503_12_gram1169_run0.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a0)) = box17503_12_gram1169_run8 := by decide +kernel

private def box17503_12_gram1169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1169_run8.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298))).map Grid.toRows)
private def box17503_12_gram1169_run16 : Option (Grid 11) := box17503_12_gram1169_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1169_run16_eq : (box17503_12_gram1169_run8.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298)) = box17503_12_gram1169_run16 := by decide +kernel

private def box17503_12_gram1169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1169_run16.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1))).map Grid.toRows)
private def box17503_12_gram1169_run24 : Option (Grid 11) := box17503_12_gram1169_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1169_run24_eq : (box17503_12_gram1169_run16.bind (run row17503Orientation.signs 8 0x809490a284a0a940a2859062603292a1)) = box17503_12_gram1169_run24 := by decide +kernel

private theorem box17503_12_gram1169_run : box17503_12_gram1167_right.bind (run row17503Orientation.signs 32 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031) = box17503_12_gram1169_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031 box17503_12_gram1169_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a0 box17503_12_gram1169_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298 box17503_12_gram1169_run16_eq (box17503_12_gram1169_run24_eq)))

def box17503_12_gram1169 : Tree 11 := .close 32 0x809490a284a0a940a2859062603292a1a981408184a082a03240213043104298a285918492a1a9814381408184a082a042a032a021a09184a381a08140818031
private theorem box17503_12_gram1169_checked : box17503_12_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1167_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1169_run (by decide +kernel)

def box17503_12_gram1167 : Tree 11 := .split 15 0xa28584a082a0a285408184a082a0a2854081904184a082a0a285408184a0 1 8 (79149352817838) box17503_12_gram1168 box17503_12_gram1169
private theorem box17503_12_gram1167_checked : box17503_12_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1166_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1167_run box17503_12_gram1167_left_eq box17503_12_gram1167_right_eq box17503_12_gram1168_checked box17503_12_gram1169_checked

private def box17503_12_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1166_right.bind (run row17503Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box17503_12_gram1170_run0 : Option (Grid 11) := box17503_12_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1170_run0_eq : (box17503_12_gram1166_right.bind (run row17503Orientation.signs 3 0x81a7718387a1)) = box17503_12_gram1170_run0 := by decide +kernel

private theorem box17503_12_gram1170_run : box17503_12_gram1166_right.bind (run row17503Orientation.signs 3 0x81a7718387a1) = box17503_12_gram1170_run0 :=
  box17503_12_gram1170_run0_eq

def box17503_12_gram1170 : Tree 11 := .close 3 0x81a7718387a1
private theorem box17503_12_gram1170_checked : box17503_12_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1166_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1170_run (by decide +kernel)

def box17503_12_gram1166 : Tree 11 := .split 11 0x82a1a2102130321021a0a081a04140814031438184a1 8 10 (-75534551577466) box17503_12_gram1167 box17503_12_gram1170
private theorem box17503_12_gram1166_checked : box17503_12_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1165_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1166_run box17503_12_gram1166_left_eq box17503_12_gram1166_right_eq box17503_12_gram1167_checked box17503_12_gram1170_checked

private def box17503_12_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1165_right.bind (run row17503Orientation.signs 3 0x91a440a1a041))).map Grid.toRows)
private def box17503_12_gram1171_run0 : Option (Grid 11) := box17503_12_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1171_run0_eq : (box17503_12_gram1165_right.bind (run row17503Orientation.signs 3 0x91a440a1a041)) = box17503_12_gram1171_run0 := by decide +kernel

private theorem box17503_12_gram1171_run : box17503_12_gram1165_right.bind (run row17503Orientation.signs 3 0x91a440a1a041) = box17503_12_gram1171_run0 :=
  box17503_12_gram1171_run0_eq

private def box17503_12_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1171_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
private def box17503_12_gram1171_left : Option (Grid 11) := box17503_12_gram1171_leftRows.map Grid.ofRows
private theorem box17503_12_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1171_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1171_left := by decide +kernel

private def box17503_12_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1171_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
private def box17503_12_gram1171_right : Option (Grid 11) := box17503_12_gram1171_rightRows.map Grid.ofRows
private theorem box17503_12_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1171_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1171_right := by decide +kernel

private theorem box17503_12_gram1172_run : box17503_12_gram1171_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1171_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1171_left

private def box17503_12_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1171_left 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram1172_left : Option (Grid 11) := box17503_12_gram1172_leftRows.map Grid.ofRows
private theorem box17503_12_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1171_left 0 0 1 8 (79149352817838) false = box17503_12_gram1172_left := by decide +kernel

private def box17503_12_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1171_left 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram1172_right : Option (Grid 11) := box17503_12_gram1172_rightRows.map Grid.ofRows
private theorem box17503_12_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1171_left 0 0 1 8 (79149352817838) true = box17503_12_gram1172_right := by decide +kernel

private def box17503_12_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1172_left.bind (run row17503Orientation.signs 8 0x809490626032904180419231403132a021a04310a28593849184438184a082a0a25050a850a240a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1173_run0 : Option (Grid 11) := box17503_12_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1173_run0_eq : (box17503_12_gram1172_left.bind (run row17503Orientation.signs 8 0x809490626032904180419231403132a021a04310a28593849184438184a082a0a25050a850a240a1a381a0818031)) = box17503_12_gram1173_run0 := by decide +kernel

private def box17503_12_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1173_run0.bind (run row17503Orientation.signs 8 0x809490626032904180419231403132a021a04310a28593849184438184a0))).map Grid.toRows)
private def box17503_12_gram1173_run8 : Option (Grid 11) := box17503_12_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1173_run8_eq : (box17503_12_gram1173_run0.bind (run row17503Orientation.signs 8 0x809490626032904180419231403132a021a04310a28593849184438184a0)) = box17503_12_gram1173_run8 := by decide +kernel

private def box17503_12_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1173_run8.bind (run row17503Orientation.signs 7 0x8094906260329041804192314031))).map Grid.toRows)
private def box17503_12_gram1173_run16 : Option (Grid 11) := box17503_12_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1173_run16_eq : (box17503_12_gram1173_run8.bind (run row17503Orientation.signs 7 0x8094906260329041804192314031)) = box17503_12_gram1173_run16 := by decide +kernel

private theorem box17503_12_gram1173_run : box17503_12_gram1172_left.bind (run row17503Orientation.signs 23 0x809490626032904180419231403132a021a04310a28593849184438184a082a0a25050a850a240a1a381a0818031) = box17503_12_gram1173_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490626032904180419231403132a021a04310a28593849184438184a082a0a25050a850a240a1a381a0818031 box17503_12_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490626032904180419231403132a021a04310a28593849184438184a0 box17503_12_gram1173_run8_eq (box17503_12_gram1173_run16_eq))

def box17503_12_gram1173 : Tree 11 := .close 23 0x809490626032904180419231403132a021a04310a28593849184438184a082a0a25050a850a240a1a381a0818031
private theorem box17503_12_gram1173_checked : box17503_12_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1172_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1173_run (by decide +kernel)

private def box17503_12_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1172_right.bind (run row17503Orientation.signs 8 0x93815198918484a0958051a890844081904184a051a050a840a1a0818031))).map Grid.toRows)
private def box17503_12_gram1174_run0 : Option (Grid 11) := box17503_12_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1174_run0_eq : (box17503_12_gram1172_right.bind (run row17503Orientation.signs 8 0x93815198918484a0958051a890844081904184a051a050a840a1a0818031)) = box17503_12_gram1174_run0 := by decide +kernel

private def box17503_12_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1174_run0.bind (run row17503Orientation.signs 7 0x93815198918484a0958051a89084))).map Grid.toRows)
private def box17503_12_gram1174_run8 : Option (Grid 11) := box17503_12_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1174_run8_eq : (box17503_12_gram1174_run0.bind (run row17503Orientation.signs 7 0x93815198918484a0958051a89084)) = box17503_12_gram1174_run8 := by decide +kernel

private theorem box17503_12_gram1174_run : box17503_12_gram1172_right.bind (run row17503Orientation.signs 15 0x93815198918484a0958051a890844081904184a051a050a840a1a0818031) = box17503_12_gram1174_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93815198918484a0958051a890844081904184a051a050a840a1a0818031 box17503_12_gram1174_run0_eq (box17503_12_gram1174_run8_eq)

private def box17503_12_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1174_run8 0 0 1 10 (137670265682877) false).map Grid.toRows)
private def box17503_12_gram1174_left : Option (Grid 11) := box17503_12_gram1174_leftRows.map Grid.ofRows
private theorem box17503_12_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1174_run8 0 0 1 10 (137670265682877) false = box17503_12_gram1174_left := by decide +kernel

private def box17503_12_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1174_run8 0 0 1 10 (137670265682877) true).map Grid.toRows)
private def box17503_12_gram1174_right : Option (Grid 11) := box17503_12_gram1174_rightRows.map Grid.ofRows
private theorem box17503_12_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1174_run8 0 0 1 10 (137670265682877) true = box17503_12_gram1174_right := by decide +kernel

private def box17503_12_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1174_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052923182a032a0958021303210a2859184908484a082a021a0a250a31050a850a2a081a251))).map Grid.toRows)
private def box17503_12_gram1175_run0 : Option (Grid 11) := box17503_12_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1175_run0_eq : (box17503_12_gram1174_left.bind (run row17503Orientation.signs 8 0xa940a920a2859052923182a032a0958021303210a2859184908484a082a021a0a250a31050a850a2a081a251)) = box17503_12_gram1175_run0 := by decide +kernel

private def box17503_12_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1175_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859052923182a032a0958021303210a2859184908484a0))).map Grid.toRows)
private def box17503_12_gram1175_run8 : Option (Grid 11) := box17503_12_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1175_run8_eq : (box17503_12_gram1175_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859052923182a032a0958021303210a2859184908484a0)) = box17503_12_gram1175_run8 := by decide +kernel

private def box17503_12_gram1175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1175_run8.bind (run row17503Orientation.signs 6 0xa940a920a2859052923182a0))).map Grid.toRows)
private def box17503_12_gram1175_run16 : Option (Grid 11) := box17503_12_gram1175_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1175_run16_eq : (box17503_12_gram1175_run8.bind (run row17503Orientation.signs 6 0xa940a920a2859052923182a0)) = box17503_12_gram1175_run16 := by decide +kernel

private theorem box17503_12_gram1175_run : box17503_12_gram1174_left.bind (run row17503Orientation.signs 22 0xa940a920a2859052923182a032a0958021303210a2859184908484a082a021a0a250a31050a850a2a081a251) = box17503_12_gram1175_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa940a920a2859052923182a032a0958021303210a2859184908484a082a021a0a250a31050a850a2a081a251 box17503_12_gram1175_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a920a2859052923182a032a0958021303210a2859184908484a0 box17503_12_gram1175_run8_eq (box17503_12_gram1175_run16_eq))

def box17503_12_gram1175 : Tree 11 := .close 22 0xa940a920a2859052923182a032a0958021303210a2859184908484a082a021a0a250a31050a850a2a081a251
private theorem box17503_12_gram1175_checked : box17503_12_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1174_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1175_run (by decide +kernel)

private def box17503_12_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1174_right.bind (run row17503Orientation.signs 7 0x408184a043104081a25151a8a041))).map Grid.toRows)
private def box17503_12_gram1176_run0 : Option (Grid 11) := box17503_12_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1176_run0_eq : (box17503_12_gram1174_right.bind (run row17503Orientation.signs 7 0x408184a043104081a25151a8a041)) = box17503_12_gram1176_run0 := by decide +kernel

private theorem box17503_12_gram1176_run : box17503_12_gram1174_right.bind (run row17503Orientation.signs 7 0x408184a043104081a25151a8a041) = box17503_12_gram1176_run0 :=
  box17503_12_gram1176_run0_eq

private def box17503_12_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1176_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1176_left : Option (Grid 11) := box17503_12_gram1176_leftRows.map Grid.ofRows
private theorem box17503_12_gram1176_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1176_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1176_left := by decide +kernel

private def box17503_12_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1176_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1176_right : Option (Grid 11) := box17503_12_gram1176_rightRows.map Grid.ofRows
private theorem box17503_12_gram1176_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1176_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1176_right := by decide +kernel

private def box17503_12_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1176_left.bind (run row17503Orientation.signs 8 0x905292a121a0a285908482a0a9809580a25050a8))).map Grid.toRows)
private def box17503_12_gram1177_run0 : Option (Grid 11) := box17503_12_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1177_run0_eq : (box17503_12_gram1176_left.bind (run row17503Orientation.signs 8 0x905292a121a0a285908482a0a9809580a25050a8)) = box17503_12_gram1177_run0 := by decide +kernel

private def box17503_12_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1177_run0.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_12_gram1177_run8 : Option (Grid 11) := box17503_12_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1177_run8_eq : (box17503_12_gram1177_run0.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_12_gram1177_run8 := by decide +kernel

private theorem box17503_12_gram1177_run : box17503_12_gram1176_left.bind (run row17503Orientation.signs 10 0x905292a121a0a285908482a0a9809580a25050a8) = box17503_12_gram1177_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x905292a121a0a285908482a0a9809580a25050a8 box17503_12_gram1177_run0_eq (box17503_12_gram1177_run8_eq)

def box17503_12_gram1177 : Tree 11 := .close 10 0x905292a121a0a285908482a0a9809580a25050a8
private theorem box17503_12_gram1177_checked : box17503_12_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1176_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1177_run (by decide +kernel)

private def box17503_12_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1176_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a31050a8a2859384918490844381a081408184a082a0))).map Grid.toRows)
private def box17503_12_gram1178_run0 : Option (Grid 11) := box17503_12_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1178_run0_eq : (box17503_12_gram1176_right.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a31050a8a2859384918490844381a081408184a082a0)) = box17503_12_gram1178_run0 := by decide +kernel

private def box17503_12_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1178_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a31050a8a285))).map Grid.toRows)
private def box17503_12_gram1178_run8 : Option (Grid 11) := box17503_12_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1178_run8_eq : (box17503_12_gram1178_run0.bind (run row17503Orientation.signs 8 0x9052923132a021a09580a31050a8a285)) = box17503_12_gram1178_run8 := by decide +kernel

private theorem box17503_12_gram1178_run : box17503_12_gram1176_right.bind (run row17503Orientation.signs 16 0x9052923132a021a09580a31050a8a2859384918490844381a081408184a082a0) = box17503_12_gram1178_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9052923132a021a09580a31050a8a2859384918490844381a081408184a082a0 box17503_12_gram1178_run0_eq (box17503_12_gram1178_run8_eq)

def box17503_12_gram1178 : Tree 11 := .close 16 0x9052923132a021a09580a31050a8a2859384918490844381a081408184a082a0
private theorem box17503_12_gram1178_checked : box17503_12_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1176_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1178_run (by decide +kernel)

def box17503_12_gram1176 : Tree 11 := .split 7 0x408184a043104081a25151a8a041 8 10 (-87961694398549) box17503_12_gram1177 box17503_12_gram1178
private theorem box17503_12_gram1176_checked : box17503_12_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1174_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1176_run box17503_12_gram1176_left_eq box17503_12_gram1176_right_eq box17503_12_gram1177_checked box17503_12_gram1178_checked

def box17503_12_gram1174 : Tree 11 := .split 15 0x93815198918484a0958051a890844081904184a051a050a840a1a0818031 1 10 (137670265682877) box17503_12_gram1175 box17503_12_gram1176
private theorem box17503_12_gram1174_checked : box17503_12_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1172_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1174_run box17503_12_gram1174_left_eq box17503_12_gram1174_right_eq box17503_12_gram1175_checked box17503_12_gram1176_checked

def box17503_12_gram1172 : Tree 11 := .split 0 0x0 1 8 (79149352817838) box17503_12_gram1173 box17503_12_gram1174
private theorem box17503_12_gram1172_checked : box17503_12_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1171_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1172_run box17503_12_gram1172_left_eq box17503_12_gram1172_right_eq box17503_12_gram1173_checked box17503_12_gram1174_checked

private def box17503_12_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1171_right.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1))).map Grid.toRows)
private def box17503_12_gram1179_run0 : Option (Grid 11) := box17503_12_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run0_eq : (box17503_12_gram1171_right.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1)) = box17503_12_gram1179_run0 := by decide +kernel

private def box17503_12_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run0.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a04310))).map Grid.toRows)
private def box17503_12_gram1179_run8 : Option (Grid 11) := box17503_12_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run8_eq : (box17503_12_gram1179_run0.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a04310)) = box17503_12_gram1179_run8 := by decide +kernel

private def box17503_12_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run8.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a2103210))).map Grid.toRows)
private def box17503_12_gram1179_run16 : Option (Grid 11) := box17503_12_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run16_eq : (box17503_12_gram1179_run8.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a2103210)) = box17503_12_gram1179_run16 := by decide +kernel

private def box17503_12_gram1179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run16.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a1))).map Grid.toRows)
private def box17503_12_gram1179_run24 : Option (Grid 11) := box17503_12_gram1179_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run24_eq : (box17503_12_gram1179_run16.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a1)) = box17503_12_gram1179_run24 := by decide +kernel

private def box17503_12_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run24.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381))).map Grid.toRows)
private def box17503_12_gram1179_run32 : Option (Grid 11) := box17503_12_gram1179_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run32_eq : (box17503_12_gram1179_run24.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381)) = box17503_12_gram1179_run32 := by decide +kernel

private def box17503_12_gram1179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run32.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041))).map Grid.toRows)
private def box17503_12_gram1179_run40 : Option (Grid 11) := box17503_12_gram1179_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run40_eq : (box17503_12_gram1179_run32.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041)) = box17503_12_gram1179_run40 := by decide +kernel

private def box17503_12_gram1179_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run40.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a021304310))).map Grid.toRows)
private def box17503_12_gram1179_run48 : Option (Grid 11) := box17503_12_gram1179_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run48_eq : (box17503_12_gram1179_run40.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a021304310)) = box17503_12_gram1179_run48 := by decide +kernel

private def box17503_12_gram1179_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run48.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a28593849062603243818041))).map Grid.toRows)
private def box17503_12_gram1179_run56 : Option (Grid 11) := box17503_12_gram1179_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run56_eq : (box17503_12_gram1179_run48.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a940324043104298a28593849062603243818041)) = box17503_12_gram1179_run56 := by decide +kernel

private def box17503_12_gram1179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run56.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a9403240))).map Grid.toRows)
private def box17503_12_gram1179_run64 : Option (Grid 11) := box17503_12_gram1179_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run64_eq : (box17503_12_gram1179_run56.bind (run row17503Orientation.signs 8 0x9084409393a290a243928041403184a092a042a0a9403240)) = box17503_12_gram1179_run64 := by decide +kernel

private def box17503_12_gram1179_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1179_run64.bind (run row17503Orientation.signs 4 0x9084409393a290a2))).map Grid.toRows)
private def box17503_12_gram1179_run72 : Option (Grid 11) := box17503_12_gram1179_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1179_run72_eq : (box17503_12_gram1179_run64.bind (run row17503Orientation.signs 4 0x9084409393a290a2)) = box17503_12_gram1179_run72 := by decide +kernel

private theorem box17503_12_gram1179_run : box17503_12_gram1171_right.bind (run row17503Orientation.signs 76 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1) = box17503_12_gram1179_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1 box17503_12_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 60 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a04310 box17503_12_gram1179_run8_eq (run_from_eq row17503Orientation.signs 8 52 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a2103210 box17503_12_gram1179_run16_eq (run_from_eq row17503Orientation.signs 8 44 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a1 box17503_12_gram1179_run24_eq (run_from_eq row17503Orientation.signs 8 36 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381 box17503_12_gram1179_run32_eq (run_from_eq row17503Orientation.signs 8 28 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041 box17503_12_gram1179_run40_eq (run_from_eq row17503Orientation.signs 8 20 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a021304310 box17503_12_gram1179_run48_eq (run_from_eq row17503Orientation.signs 8 12 0x9084409393a290a243928041403184a092a042a0a940324043104298a28593849062603243818041 box17503_12_gram1179_run56_eq (run_from_eq row17503Orientation.signs 8 4 0x9084409393a290a243928041403184a092a042a0a9403240 box17503_12_gram1179_run64_eq (box17503_12_gram1179_run72_eq)))))))))

def box17503_12_gram1179 : Tree 11 := .close 76 0x9084409393a290a243928041403184a092a042a0a940324043104298a285938490626032438180419231403184a082a042a032a02130431021a8a2859384918490844381a3418041403184a082a032a0a9804310a2854381a3418041403184a082a04310a28582a143818041403184a021304310a21032104031213032104381904184a021a0431040a1a081a041403143104381408184a1
private theorem box17503_12_gram1179_checked : box17503_12_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1171_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1179_run (by decide +kernel)

def box17503_12_gram1171 : Tree 11 := .split 3 0x91a440a1a041 8 10 (-75534551577466) box17503_12_gram1172 box17503_12_gram1179
private theorem box17503_12_gram1171_checked : box17503_12_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1165_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1171_run box17503_12_gram1171_left_eq box17503_12_gram1171_right_eq box17503_12_gram1172_checked box17503_12_gram1179_checked

def box17503_12_gram1165 : Tree 11 := .split 2 0x87318031 1 10 (125243122861795) box17503_12_gram1166 box17503_12_gram1171
private theorem box17503_12_gram1165_checked : box17503_12_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1163_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1165_run box17503_12_gram1165_left_eq box17503_12_gram1165_right_eq box17503_12_gram1166_checked box17503_12_gram1171_checked

def box17503_12_gram1163 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram1164 box17503_12_gram1165
private theorem box17503_12_gram1163_checked : box17503_12_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1162_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1163_run box17503_12_gram1163_left_eq box17503_12_gram1163_right_eq box17503_12_gram1164_checked box17503_12_gram1165_checked

private theorem box17503_12_gram1180_run : box17503_12_gram1162_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1162_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1162_right

private def box17503_12_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1162_right 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram1180_left : Option (Grid 11) := box17503_12_gram1180_leftRows.map Grid.ofRows
private theorem box17503_12_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1162_right 0 0 1 8 (55018027423748) false = box17503_12_gram1180_left := by decide +kernel

private def box17503_12_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1162_right 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram1180_right : Option (Grid 11) := box17503_12_gram1180_rightRows.map Grid.ofRows
private theorem box17503_12_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1162_right 0 0 1 8 (55018027423748) true = box17503_12_gram1180_right := by decide +kernel

private def box17503_12_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1180_left.bind (run row17503Orientation.signs 3 0xa041a180a081))).map Grid.toRows)
private def box17503_12_gram1181_run0 : Option (Grid 11) := box17503_12_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1181_run0_eq : (box17503_12_gram1180_left.bind (run row17503Orientation.signs 3 0xa041a180a081)) = box17503_12_gram1181_run0 := by decide +kernel

private theorem box17503_12_gram1181_run : box17503_12_gram1180_left.bind (run row17503Orientation.signs 3 0xa041a180a081) = box17503_12_gram1181_run0 :=
  box17503_12_gram1181_run0_eq

def box17503_12_gram1181 : Tree 11 := .close 3 0xa041a180a081
private theorem box17503_12_gram1181_checked : box17503_12_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1180_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1181_run (by decide +kernel)

private def box17503_12_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1180_right.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a0431032104381408184a021a040a1a081a0838031))).map Grid.toRows)
private def box17503_12_gram1182_run0 : Option (Grid 11) := box17503_12_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run0_eq : (box17503_12_gram1180_right.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a0431032104381408184a021a040a1a081a0838031)) = box17503_12_gram1182_run0 := by decide +kernel

private def box17503_12_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run0.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a043103210))).map Grid.toRows)
private def box17503_12_gram1182_run8 : Option (Grid 11) := box17503_12_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run8_eq : (box17503_12_gram1182_run0.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a043103210)) = box17503_12_gram1182_run8 := by decide +kernel

private def box17503_12_gram1182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run8.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381))).map Grid.toRows)
private def box17503_12_gram1182_run16 : Option (Grid 11) := box17503_12_gram1182_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run16_eq : (box17503_12_gram1182_run8.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381)) = box17503_12_gram1182_run16 := by decide +kernel

private def box17503_12_gram1182_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run16.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041))).map Grid.toRows)
private def box17503_12_gram1182_run24 : Option (Grid 11) := box17503_12_gram1182_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run24_eq : (box17503_12_gram1182_run16.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041)) = box17503_12_gram1182_run24 := by decide +kernel

private def box17503_12_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run24.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a043103210))).map Grid.toRows)
private def box17503_12_gram1182_run32 : Option (Grid 11) := box17503_12_gram1182_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run32_eq : (box17503_12_gram1182_run24.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a043103210)) = box17503_12_gram1182_run32 := by decide +kernel

private def box17503_12_gram1182_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run32.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a1802130))).map Grid.toRows)
private def box17503_12_gram1182_run40 : Option (Grid 11) := box17503_12_gram1182_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run40_eq : (box17503_12_gram1182_run32.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a1802130)) = box17503_12_gram1182_run40 := by decide +kernel

private def box17503_12_gram1182_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run40.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a18043108143))).map Grid.toRows)
private def box17503_12_gram1182_run48 : Option (Grid 11) := box17503_12_gram1182_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run48_eq : (box17503_12_gram1182_run40.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a18043108143)) = box17503_12_gram1182_run48 := by decide +kernel

private def box17503_12_gram1182_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run48.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a0418041))).map Grid.toRows)
private def box17503_12_gram1182_run56 : Option (Grid 11) := box17503_12_gram1182_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run56_eq : (box17503_12_gram1182_run48.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a0418041)) = box17503_12_gram1182_run56 := by decide +kernel

private def box17503_12_gram1182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run56.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a8403240213043104210))).map Grid.toRows)
private def box17503_12_gram1182_run64 : Option (Grid 11) := box17503_12_gram1182_run64Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run64_eq : (box17503_12_gram1182_run56.bind (run row17503Orientation.signs 8 0x219893849184a041804184319231403184a021a0a180a8403240213043104210)) = box17503_12_gram1182_run64 := by decide +kernel

private def box17503_12_gram1182_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_run64.bind (run row17503Orientation.signs 8 0x219893849184a0418041843192314031))).map Grid.toRows)
private def box17503_12_gram1182_run72 : Option (Grid 11) := box17503_12_gram1182_run72Rows.map Grid.ofRows
private theorem box17503_12_gram1182_run72_eq : (box17503_12_gram1182_run64.bind (run row17503Orientation.signs 8 0x219893849184a0418041843192314031)) = box17503_12_gram1182_run72 := by decide +kernel

private theorem box17503_12_gram1182_run : box17503_12_gram1180_right.bind (run row17503Orientation.signs 80 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a0431032104381408184a021a040a1a081a0838031) = box17503_12_gram1182_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a0431032104381408184a021a040a1a081a0838031 box17503_12_gram1182_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a043103210 box17503_12_gram1182_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381 box17503_12_gram1182_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041 box17503_12_gram1182_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a043103210 box17503_12_gram1182_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a1802130 box17503_12_gram1182_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a18043108143 box17503_12_gram1182_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a0418041 box17503_12_gram1182_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x219893849184a041804184319231403184a021a0a180a8403240213043104210 box17503_12_gram1182_run64_eq (box17503_12_gram1182_run72_eq)))))))))

private def box17503_12_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1182_run72 0 0 1 10 (126990522392118) false).map Grid.toRows)
private def box17503_12_gram1182_left : Option (Grid 11) := box17503_12_gram1182_leftRows.map Grid.ofRows
private theorem box17503_12_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1182_run72 0 0 1 10 (126990522392118) false = box17503_12_gram1182_left := by decide +kernel

private def box17503_12_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1182_run72 0 0 1 10 (126990522392118) true).map Grid.toRows)
private def box17503_12_gram1182_right : Option (Grid 11) := box17503_12_gram1182_rightRows.map Grid.ofRows
private theorem box17503_12_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1182_run72 0 0 1 10 (126990522392118) true = box17503_12_gram1182_right := by decide +kernel

private def box17503_12_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731))).map Grid.toRows)
private def box17503_12_gram1183_run0 : Option (Grid 11) := box17503_12_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1183_run0_eq : (box17503_12_gram1182_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731)) = box17503_12_gram1183_run0 := by decide +kernel

private theorem box17503_12_gram1183_run : box17503_12_gram1182_left.bind (run row17503Orientation.signs 4 0xa87387a1a3418731) = box17503_12_gram1183_run0 :=
  box17503_12_gram1183_run0_eq

def box17503_12_gram1183 : Tree 11 := .close 4 0xa87387a1a3418731
private theorem box17503_12_gram1183_checked : box17503_12_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1182_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1183_run (by decide +kernel)

private def box17503_12_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1182_right.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a021304310a2103210))).map Grid.toRows)
private def box17503_12_gram1184_run0 : Option (Grid 11) := box17503_12_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1184_run0_eq : (box17503_12_gram1182_right.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a143818431923184a021a021304310a2103210)) = box17503_12_gram1184_run0 := by decide +kernel

private def box17503_12_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1184_run0.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a14381))).map Grid.toRows)
private def box17503_12_gram1184_run8 : Option (Grid 11) := box17503_12_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1184_run8_eq : (box17503_12_gram1184_run0.bind (run row17503Orientation.signs 8 0x93212130321021989184814382a14381)) = box17503_12_gram1184_run8 := by decide +kernel

private theorem box17503_12_gram1184_run : box17503_12_gram1182_right.bind (run row17503Orientation.signs 16 0x93212130321021989184814382a143818431923184a021a021304310a2103210) = box17503_12_gram1184_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93212130321021989184814382a143818431923184a021a021304310a2103210 box17503_12_gram1184_run0_eq (box17503_12_gram1184_run8_eq)

def box17503_12_gram1184 : Tree 11 := .close 16 0x93212130321021989184814382a143818431923184a021a021304310a2103210
private theorem box17503_12_gram1184_checked : box17503_12_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1182_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1184_run (by decide +kernel)

def box17503_12_gram1182 : Tree 11 := .split 80 0x219893849184a041804184319231403184a021a0a180a840324021304310421032109384918481434381a081a04180418431403184a042a021a0a1804310814382a14381a0418041403184a0a18021304310a21043818041403184a04310321043818041403184a02130431043818041403184a043104381403184a043104381403184a043104381403184a0431032104381408184a021a040a1a081a0838031 1 10 (126990522392118) box17503_12_gram1183 box17503_12_gram1184
private theorem box17503_12_gram1182_checked : box17503_12_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1180_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1182_run box17503_12_gram1182_left_eq box17503_12_gram1182_right_eq box17503_12_gram1183_checked box17503_12_gram1184_checked

def box17503_12_gram1180 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram1181 box17503_12_gram1182
private theorem box17503_12_gram1180_checked : box17503_12_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1162_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1180_run box17503_12_gram1180_left_eq box17503_12_gram1180_right_eq box17503_12_gram1181_checked box17503_12_gram1182_checked

def box17503_12_gram1162 : Tree 11 := .split 0 0x0 8 10 (-50680265935301) box17503_12_gram1163 box17503_12_gram1180
theorem box17503_12_gram1162_checked : box17503_12_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1161_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1162_run box17503_12_gram1162_left_eq box17503_12_gram1162_right_eq box17503_12_gram1163_checked box17503_12_gram1180_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
