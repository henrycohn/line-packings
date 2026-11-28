module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1165_left.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_15_gram1166_run0 : Option (Grid 11) := box17503_15_gram1166_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1166_run0_eq : (box17503_15_gram1165_left.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_15_gram1166_run0 := by decide +kernel

private theorem box17503_15_gram1166_run : box17503_15_gram1165_left.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_15_gram1166_run0 :=
  box17503_15_gram1166_run0_eq

private def box17503_15_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1166_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1166_left : Option (Grid 11) := box17503_15_gram1166_leftRows.map Grid.ofRows
private theorem box17503_15_gram1166_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1166_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1166_left := by decide +kernel

private def box17503_15_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1166_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1166_right : Option (Grid 11) := box17503_15_gram1166_rightRows.map Grid.ofRows
private theorem box17503_15_gram1166_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1166_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1166_right := by decide +kernel

private def box17503_15_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1166_left.bind (run row17503Orientation.signs 2 0x84a1a041))).map Grid.toRows)
private def box17503_15_gram1167_run0 : Option (Grid 11) := box17503_15_gram1167_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1167_run0_eq : (box17503_15_gram1166_left.bind (run row17503Orientation.signs 2 0x84a1a041)) = box17503_15_gram1167_run0 := by decide +kernel

private theorem box17503_15_gram1167_run : box17503_15_gram1166_left.bind (run row17503Orientation.signs 2 0x84a1a041) = box17503_15_gram1167_run0 :=
  box17503_15_gram1167_run0_eq

private def box17503_15_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1167_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1167_left : Option (Grid 11) := box17503_15_gram1167_leftRows.map Grid.ofRows
private theorem box17503_15_gram1167_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1167_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1167_left := by decide +kernel

private def box17503_15_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1167_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1167_right : Option (Grid 11) := box17503_15_gram1167_rightRows.map Grid.ofRows
private theorem box17503_15_gram1167_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1167_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1167_right := by decide +kernel

private def box17503_15_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1167_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a251904191a851a8a981a0814081))).map Grid.toRows)
private def box17503_15_gram1168_run0 : Option (Grid 11) := box17503_15_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1168_run0_eq : (box17503_15_gram1167_left.bind (run row17503Orientation.signs 8 0x90a1a98090a1a251904191a851a8a981a0814081)) = box17503_15_gram1168_run0 := by decide +kernel

private def box17503_15_gram1168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1168_run0.bind (run row17503Orientation.signs 2 0x90a1a980))).map Grid.toRows)
private def box17503_15_gram1168_run8 : Option (Grid 11) := box17503_15_gram1168_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1168_run8_eq : (box17503_15_gram1168_run0.bind (run row17503Orientation.signs 2 0x90a1a980)) = box17503_15_gram1168_run8 := by decide +kernel

private theorem box17503_15_gram1168_run : box17503_15_gram1167_left.bind (run row17503Orientation.signs 10 0x90a1a98090a1a251904191a851a8a981a0814081) = box17503_15_gram1168_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a1a98090a1a251904191a851a8a981a0814081 box17503_15_gram1168_run0_eq (box17503_15_gram1168_run8_eq)

private def box17503_15_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1168_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1168_left : Option (Grid 11) := box17503_15_gram1168_leftRows.map Grid.ofRows
private theorem box17503_15_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1168_run8 0 0 1 8 (117554285930045) false = box17503_15_gram1168_left := by decide +kernel

private def box17503_15_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1168_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1168_right : Option (Grid 11) := box17503_15_gram1168_rightRows.map Grid.ofRows
private theorem box17503_15_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1168_run8 0 0 1 8 (117554285930045) true = box17503_15_gram1168_right := by decide +kernel

private def box17503_15_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1168_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a2859084408184a082a0958050a8a081908140818031))).map Grid.toRows)
private def box17503_15_gram1169_run0 : Option (Grid 11) := box17503_15_gram1169_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1169_run0_eq : (box17503_15_gram1168_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a2859084408184a082a0958050a8a081908140818031)) = box17503_15_gram1169_run0 := by decide +kernel

private def box17503_15_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1169_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a28590844081))).map Grid.toRows)
private def box17503_15_gram1169_run8 : Option (Grid 11) := box17503_15_gram1169_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1169_run8_eq : (box17503_15_gram1169_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a121a0a980a28590844081)) = box17503_15_gram1169_run8 := by decide +kernel

private def box17503_15_gram1169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1169_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_15_gram1169_run16 : Option (Grid 11) := box17503_15_gram1169_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1169_run16_eq : (box17503_15_gram1169_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_15_gram1169_run16 := by decide +kernel

private theorem box17503_15_gram1169_run : box17503_15_gram1168_left.bind (run row17503Orientation.signs 18 0x4098809490a2905292a121a0a980a2859084408184a082a0958050a8a081908140818031) = box17503_15_gram1169_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a121a0a980a2859084408184a082a0958050a8a081908140818031 box17503_15_gram1169_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a121a0a980a28590844081 box17503_15_gram1169_run8_eq (box17503_15_gram1169_run16_eq))

def box17503_15_gram1169 : Tree 11 := .close 18 0x4098809490a2905292a121a0a980a2859084408184a082a0958050a8a081908140818031
private theorem box17503_15_gram1169_checked : box17503_15_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1168_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1169_run (by decide +kernel)

private def box17503_15_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1168_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1170_run0 : Option (Grid 11) := box17503_15_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1170_run0_eq : (box17503_15_gram1168_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031)) = box17503_15_gram1170_run0 := by decide +kernel

private def box17503_15_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1170_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a28582a021a0a2854081))).map Grid.toRows)
private def box17503_15_gram1170_run8 : Option (Grid 11) := box17503_15_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1170_run8_eq : (box17503_15_gram1170_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a28582a021a0a2854081)) = box17503_15_gram1170_run8 := by decide +kernel

private def box17503_15_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1170_run8.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_15_gram1170_run16 : Option (Grid 11) := box17503_15_gram1170_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1170_run16_eq : (box17503_15_gram1170_run8.bind (run row17503Orientation.signs 1 0x4098)) = box17503_15_gram1170_run16 := by decide +kernel

private theorem box17503_15_gram1170_run : box17503_15_gram1168_right.bind (run row17503Orientation.signs 17 0x409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031) = box17503_15_gram1170_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031 box17503_15_gram1170_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x409890a2905292a1a28582a021a0a2854081 box17503_15_gram1170_run8_eq (box17503_15_gram1170_run16_eq))

def box17503_15_gram1170 : Tree 11 := .close 17 0x409890a2905292a1a28582a021a0a285408182a0a980958050a884a1a08190818031
private theorem box17503_15_gram1170_checked : box17503_15_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1168_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1170_run (by decide +kernel)

def box17503_15_gram1168 : Tree 11 := .split 10 0x90a1a98090a1a251904191a851a8a981a0814081 1 8 (117554285930045) box17503_15_gram1169 box17503_15_gram1170
private theorem box17503_15_gram1168_checked : box17503_15_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1167_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1168_run box17503_15_gram1168_left_eq box17503_15_gram1168_right_eq box17503_15_gram1169_checked box17503_15_gram1170_checked

private def box17503_15_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1167_right.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28582a0a28582a04081a25151a8a081))).map Grid.toRows)
private def box17503_15_gram1171_run0 : Option (Grid 11) := box17503_15_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1171_run0_eq : (box17503_15_gram1167_right.bind (run row17503Orientation.signs 8 0x904184a021a0a28582a0a28582a0a28582a04081a25151a8a081)) = box17503_15_gram1171_run0 := by decide +kernel

private def box17503_15_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1171_run0.bind (run row17503Orientation.signs 5 0x904184a021a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1171_run8 : Option (Grid 11) := box17503_15_gram1171_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1171_run8_eq : (box17503_15_gram1171_run0.bind (run row17503Orientation.signs 5 0x904184a021a0a28582a0)) = box17503_15_gram1171_run8 := by decide +kernel

private theorem box17503_15_gram1171_run : box17503_15_gram1167_right.bind (run row17503Orientation.signs 13 0x904184a021a0a28582a0a28582a0a28582a04081a25151a8a081) = box17503_15_gram1171_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x904184a021a0a28582a0a28582a0a28582a04081a25151a8a081 box17503_15_gram1171_run0_eq (box17503_15_gram1171_run8_eq)

private def box17503_15_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1171_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1171_left : Option (Grid 11) := box17503_15_gram1171_leftRows.map Grid.ofRows
private theorem box17503_15_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1171_run8 0 0 1 8 (117554285930045) false = box17503_15_gram1171_left := by decide +kernel

private def box17503_15_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1171_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1171_right : Option (Grid 11) := box17503_15_gram1171_rightRows.map Grid.ofRows
private theorem box17503_15_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1171_run8 0 0 1 8 (117554285930045) true = box17503_15_gram1171_right := by decide +kernel

private def box17503_15_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1171_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a980958050a89184908491a284a1a981a08140818031))).map Grid.toRows)
private def box17503_15_gram1172_run0 : Option (Grid 11) := box17503_15_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1172_run0_eq : (box17503_15_gram1171_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a980958050a89184908491a284a1a981a08140818031)) = box17503_15_gram1172_run0 := by decide +kernel

private def box17503_15_gram1172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1172_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a980958050a8))).map Grid.toRows)
private def box17503_15_gram1172_run8 : Option (Grid 11) := box17503_15_gram1172_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1172_run8_eq : (box17503_15_gram1172_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a980958050a8)) = box17503_15_gram1172_run8 := by decide +kernel

private theorem box17503_15_gram1172_run : box17503_15_gram1171_left.bind (run row17503Orientation.signs 16 0x90a2a092905292a19081a980958050a89184908491a284a1a981a08140818031) = box17503_15_gram1172_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a19081a980958050a89184908491a284a1a981a08140818031 box17503_15_gram1172_run0_eq (box17503_15_gram1172_run8_eq)

def box17503_15_gram1172 : Tree 11 := .close 16 0x90a2a092905292a19081a980958050a89184908491a284a1a981a08140818031
private theorem box17503_15_gram1172_checked : box17503_15_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1171_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1172_run (by decide +kernel)

private def box17503_15_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1171_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980958050a8908484a1a0814081))).map Grid.toRows)
private def box17503_15_gram1173_run0 : Option (Grid 11) := box17503_15_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1173_run0_eq : (box17503_15_gram1171_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a980958050a8908484a1a0814081)) = box17503_15_gram1173_run0 := by decide +kernel

private def box17503_15_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1173_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_15_gram1173_run8 : Option (Grid 11) := box17503_15_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1173_run8_eq : (box17503_15_gram1173_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_15_gram1173_run8 := by decide +kernel

private theorem box17503_15_gram1173_run : box17503_15_gram1171_right.bind (run row17503Orientation.signs 12 0x809490a2905292a121a0a980958050a8908484a1a0814081) = box17503_15_gram1173_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a980958050a8908484a1a0814081 box17503_15_gram1173_run0_eq (box17503_15_gram1173_run8_eq)

def box17503_15_gram1173 : Tree 11 := .close 12 0x809490a2905292a121a0a980958050a8908484a1a0814081
private theorem box17503_15_gram1173_checked : box17503_15_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1171_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1173_run (by decide +kernel)

def box17503_15_gram1171 : Tree 11 := .split 13 0x904184a021a0a28582a0a28582a0a28582a04081a25151a8a081 1 8 (117554285930045) box17503_15_gram1172 box17503_15_gram1173
private theorem box17503_15_gram1171_checked : box17503_15_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1167_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1171_run box17503_15_gram1171_left_eq box17503_15_gram1171_right_eq box17503_15_gram1172_checked box17503_15_gram1173_checked

def box17503_15_gram1167 : Tree 11 := .split 2 0x84a1a041 8 10 (-115145091884018) box17503_15_gram1168 box17503_15_gram1171
private theorem box17503_15_gram1167_checked : box17503_15_gram1167.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1166_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1167_run box17503_15_gram1167_left_eq box17503_15_gram1167_right_eq box17503_15_gram1168_checked box17503_15_gram1171_checked

private def box17503_15_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1166_right.bind (run row17503Orientation.signs 6 0xa0419031938191a891a451a4))).map Grid.toRows)
private def box17503_15_gram1174_run0 : Option (Grid 11) := box17503_15_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1174_run0_eq : (box17503_15_gram1166_right.bind (run row17503Orientation.signs 6 0xa0419031938191a891a451a4)) = box17503_15_gram1174_run0 := by decide +kernel

private theorem box17503_15_gram1174_run : box17503_15_gram1166_right.bind (run row17503Orientation.signs 6 0xa0419031938191a891a451a4) = box17503_15_gram1174_run0 :=
  box17503_15_gram1174_run0_eq

private def box17503_15_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1174_run0 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1174_left : Option (Grid 11) := box17503_15_gram1174_leftRows.map Grid.ofRows
private theorem box17503_15_gram1174_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1174_run0 0 0 8 10 (-115145091884018) false = box17503_15_gram1174_left := by decide +kernel

private def box17503_15_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1174_run0 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1174_right : Option (Grid 11) := box17503_15_gram1174_rightRows.map Grid.ofRows
private theorem box17503_15_gram1174_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1174_run0 0 0 8 10 (-115145091884018) true = box17503_15_gram1174_right := by decide +kernel

private def box17503_15_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1174_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_15_gram1175_run0 : Option (Grid 11) := box17503_15_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1175_run0_eq : (box17503_15_gram1174_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_15_gram1175_run0 := by decide +kernel

private theorem box17503_15_gram1175_run : box17503_15_gram1174_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_15_gram1175_run0 :=
  box17503_15_gram1175_run0_eq

private def box17503_15_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1175_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1175_left : Option (Grid 11) := box17503_15_gram1175_leftRows.map Grid.ofRows
private theorem box17503_15_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1175_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1175_left := by decide +kernel

private def box17503_15_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1175_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1175_right : Option (Grid 11) := box17503_15_gram1175_rightRows.map Grid.ofRows
private theorem box17503_15_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1175_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1175_right := by decide +kernel

private def box17503_15_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1175_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1176_run0 : Option (Grid 11) := box17503_15_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1176_run0_eq : (box17503_15_gram1175_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031)) = box17503_15_gram1176_run0 := by decide +kernel

private def box17503_15_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1176_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a2854081))).map Grid.toRows)
private def box17503_15_gram1176_run8 : Option (Grid 11) := box17503_15_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1176_run8_eq : (box17503_15_gram1176_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a2854081)) = box17503_15_gram1176_run8 := by decide +kernel

private def box17503_15_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1176_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1176_run16 : Option (Grid 11) := box17503_15_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1176_run16_eq : (box17503_15_gram1176_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1176_run16 := by decide +kernel

private theorem box17503_15_gram1176_run : box17503_15_gram1175_left.bind (run row17503Orientation.signs 17 0x809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031) = box17503_15_gram1176_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031 box17503_15_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a0a28582a0a2854081 box17503_15_gram1176_run8_eq (box17503_15_gram1176_run16_eq))

def box17503_15_gram1176 : Tree 11 := .close 17 0x809490a2905292a121a0a28582a0a285408182a0a980958050a884a1a08190818031
private theorem box17503_15_gram1176_checked : box17503_15_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1175_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1176_run (by decide +kernel)

private def box17503_15_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1175_right.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a850a886a7718387a184a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1177_run0 : Option (Grid 11) := box17503_15_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1177_run0_eq : (box17503_15_gram1175_right.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a850a886a7718387a184a1a08190818031)) = box17503_15_gram1177_run0 := by decide +kernel

private def box17503_15_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1177_run0.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a8))).map Grid.toRows)
private def box17503_15_gram1177_run8 : Option (Grid 11) := box17503_15_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1177_run8_eq : (box17503_15_gram1177_run0.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a8)) = box17503_15_gram1177_run8 := by decide +kernel

private def box17503_15_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1177_run8.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a285))).map Grid.toRows)
private def box17503_15_gram1177_run16 : Option (Grid 11) := box17503_15_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1177_run16_eq : (box17503_15_gram1177_run8.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a285)) = box17503_15_gram1177_run16 := by decide +kernel

private def box17503_15_gram1177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1177_run16.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052))).map Grid.toRows)
private def box17503_15_gram1177_run24 : Option (Grid 11) := box17503_15_gram1177_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1177_run24_eq : (box17503_15_gram1177_run16.bind (run row17503Orientation.signs 8 0xa14221808240429621a06480a285867182404296619464806052)) = box17503_15_gram1177_run24 := by decide +kernel

private def box17503_15_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1177_run24.bind (run row17503Orientation.signs 5 0xa14221808240429621a0))).map Grid.toRows)
private def box17503_15_gram1177_run32 : Option (Grid 11) := box17503_15_gram1177_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1177_run32_eq : (box17503_15_gram1177_run24.bind (run row17503Orientation.signs 5 0xa14221808240429621a0)) = box17503_15_gram1177_run32 := by decide +kernel

private theorem box17503_15_gram1177_run : box17503_15_gram1175_right.bind (run row17503Orientation.signs 37 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a850a886a7718387a184a1a08190818031) = box17503_15_gram1177_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a850a886a7718387a184a1a08190818031 box17503_15_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a8 box17503_15_gram1177_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a285 box17503_15_gram1177_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa14221808240429621a06480a285867182404296619464806052 box17503_15_gram1177_run24_eq (box17503_15_gram1177_run32_eq))))

def box17503_15_gram1177 : Tree 11 := .close 37 0xa14221808240429621a06480a285867182404296619464806052659292a142a021a0a285954382a0a28554a14381408182a0a98053a891a851a850a886a7718387a184a1a08190818031
private theorem box17503_15_gram1177_checked : box17503_15_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1175_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1177_run (by decide +kernel)

def box17503_15_gram1175 : Tree 11 := .split 3 0x91a882a5a285 1 8 (117554285930045) box17503_15_gram1176 box17503_15_gram1177
private theorem box17503_15_gram1175_checked : box17503_15_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1174_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1175_run box17503_15_gram1175_left_eq box17503_15_gram1175_right_eq box17503_15_gram1176_checked box17503_15_gram1177_checked

private def box17503_15_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1174_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_15_gram1178_run0 : Option (Grid 11) := box17503_15_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1178_run0_eq : (box17503_15_gram1174_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_15_gram1178_run0 := by decide +kernel

private theorem box17503_15_gram1178_run : box17503_15_gram1174_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_15_gram1178_run0 :=
  box17503_15_gram1178_run0_eq

private def box17503_15_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1178_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram1178_left : Option (Grid 11) := box17503_15_gram1178_leftRows.map Grid.ofRows
private theorem box17503_15_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1178_run0 0 0 1 8 (117554285930045) false = box17503_15_gram1178_left := by decide +kernel

private def box17503_15_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1178_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram1178_right : Option (Grid 11) := box17503_15_gram1178_rightRows.map Grid.ofRows
private theorem box17503_15_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1178_run0 0 0 1 8 (117554285930045) true = box17503_15_gram1178_right := by decide +kernel

private def box17503_15_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1178_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a2859081408182a0958050a8918484a1a08190818031))).map Grid.toRows)
private def box17503_15_gram1179_run0 : Option (Grid 11) := box17503_15_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1179_run0_eq : (box17503_15_gram1178_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a2859081408182a0958050a8918484a1a08190818031)) = box17503_15_gram1179_run0 := by decide +kernel

private def box17503_15_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1179_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a28590814081))).map Grid.toRows)
private def box17503_15_gram1179_run8 : Option (Grid 11) := box17503_15_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1179_run8_eq : (box17503_15_gram1179_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a28590814081)) = box17503_15_gram1179_run8 := by decide +kernel

private def box17503_15_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1179_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a920a28591849052))).map Grid.toRows)
private def box17503_15_gram1179_run16 : Option (Grid 11) := box17503_15_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1179_run16_eq : (box17503_15_gram1179_run8.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a920a28591849052)) = box17503_15_gram1179_run16 := by decide +kernel

private def box17503_15_gram1179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1179_run16.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_15_gram1179_run24 : Option (Grid 11) := box17503_15_gram1179_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1179_run24_eq : (box17503_15_gram1179_run16.bind (run row17503Orientation.signs 1 0xa092)) = box17503_15_gram1179_run24 := by decide +kernel

private theorem box17503_15_gram1179_run : box17503_15_gram1178_left.bind (run row17503Orientation.signs 25 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a2859081408182a0958050a8918484a1a08190818031) = box17503_15_gram1179_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a2859081408182a0958050a8918484a1a08190818031 box17503_15_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a28590814081 box17503_15_gram1179_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa092905292a1908121a0a920a28591849052 box17503_15_gram1179_run16_eq (box17503_15_gram1179_run24_eq)))

def box17503_15_gram1179 : Tree 11 := .close 25 0xa092905292a1908121a0a920a2859184905292a184a082a021a0a980a2859081408182a0958050a8918484a1a08190818031
private theorem box17503_15_gram1179_checked : box17503_15_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1178_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1179_run (by decide +kernel)

private def box17503_15_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1178_right.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a891a851a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram1180_run0 : Option (Grid 11) := box17503_15_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1180_run0_eq : (box17503_15_gram1178_right.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a891a851a850a884a1a981a381a0818031)) = box17503_15_gram1180_run0 := by decide +kernel

private def box17503_15_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1180_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a8))).map Grid.toRows)
private def box17503_15_gram1180_run8 : Option (Grid 11) := box17503_15_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1180_run8_eq : (box17503_15_gram1180_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a8)) = box17503_15_gram1180_run8 := by decide +kernel

private def box17503_15_gram1180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1180_run8.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a285))).map Grid.toRows)
private def box17503_15_gram1180_run16 : Option (Grid 11) := box17503_15_gram1180_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1180_run16_eq : (box17503_15_gram1180_run8.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a285)) = box17503_15_gram1180_run16 := by decide +kernel

private def box17503_15_gram1180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1180_run16.bind (run row17503Orientation.signs 7 0x109891a491a290a2905292a121a0))).map Grid.toRows)
private def box17503_15_gram1180_run24 : Option (Grid 11) := box17503_15_gram1180_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1180_run24_eq : (box17503_15_gram1180_run16.bind (run row17503Orientation.signs 7 0x109891a491a290a2905292a121a0)) = box17503_15_gram1180_run24 := by decide +kernel

private theorem box17503_15_gram1180_run : box17503_15_gram1178_right.bind (run row17503Orientation.signs 31 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a891a851a850a884a1a981a381a0818031) = box17503_15_gram1180_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a891a851a850a884a1a981a381a0818031 box17503_15_gram1180_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a8 box17503_15_gram1180_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a285 box17503_15_gram1180_run16_eq (box17503_15_gram1180_run24_eq)))

def box17503_15_gram1180 : Tree 11 := .close 31 0x109891a491a290a2905292a121a0a920a2859285906292a182a021a0a2859543605254a193814381908182a053a891a851a850a884a1a981a381a0818031
private theorem box17503_15_gram1180_checked : box17503_15_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1178_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1180_run (by decide +kernel)

def box17503_15_gram1178 : Tree 11 := .split 2 0xa25151a8 1 8 (117554285930045) box17503_15_gram1179 box17503_15_gram1180
private theorem box17503_15_gram1178_checked : box17503_15_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1174_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1178_run box17503_15_gram1178_left_eq box17503_15_gram1178_right_eq box17503_15_gram1179_checked box17503_15_gram1180_checked

def box17503_15_gram1174 : Tree 11 := .split 6 0xa0419031938191a891a451a4 8 10 (-115145091884018) box17503_15_gram1175 box17503_15_gram1178
private theorem box17503_15_gram1174_checked : box17503_15_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1166_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1174_run box17503_15_gram1174_left_eq box17503_15_gram1174_right_eq box17503_15_gram1175_checked box17503_15_gram1178_checked

def box17503_15_gram1166 : Tree 11 := .split 3 0x408184a18031 1 10 (139702372770378) box17503_15_gram1167 box17503_15_gram1174
theorem box17503_15_gram1166_checked : box17503_15_gram1166.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1165_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1166_run box17503_15_gram1166_left_eq box17503_15_gram1166_right_eq box17503_15_gram1167_checked box17503_15_gram1174_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
