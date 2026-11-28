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
private theorem box17503_6_gram177_run : box17503_6_gram176_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram176_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram176_left

private def box17503_6_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram176_left 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram177_left : Option (Grid 11) := box17503_6_gram177_leftRows.map Grid.ofRows
private theorem box17503_6_gram177_left_eq : splitChild? row17503Orientation.signs box17503_6_gram176_left 0 0 1 10 (70029626330934) false = box17503_6_gram177_left := by decide +kernel

private def box17503_6_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram176_left 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram177_right : Option (Grid 11) := box17503_6_gram177_rightRows.map Grid.ofRows
private theorem box17503_6_gram177_right_eq : splitChild? row17503Orientation.signs box17503_6_gram176_left 0 0 1 10 (70029626330934) true = box17503_6_gram177_right := by decide +kernel

private def box17503_6_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram177_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_6_gram178_run0 : Option (Grid 11) := box17503_6_gram178_run0Rows.map Grid.ofRows
private theorem box17503_6_gram178_run0_eq : (box17503_6_gram177_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_6_gram178_run0 := by decide +kernel

private theorem box17503_6_gram178_run : box17503_6_gram177_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_6_gram178_run0 :=
  box17503_6_gram178_run0_eq

private def box17503_6_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram178_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram178_left : Option (Grid 11) := box17503_6_gram178_leftRows.map Grid.ofRows
private theorem box17503_6_gram178_left_eq : splitChild? row17503Orientation.signs box17503_6_gram178_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram178_left := by decide +kernel

private def box17503_6_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram178_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram178_right : Option (Grid 11) := box17503_6_gram178_rightRows.map Grid.ofRows
private theorem box17503_6_gram178_right_eq : splitChild? row17503Orientation.signs box17503_6_gram178_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram178_right := by decide +kernel

private def box17503_6_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram178_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_6_gram179_run0 : Option (Grid 11) := box17503_6_gram179_run0Rows.map Grid.ofRows
private theorem box17503_6_gram179_run0_eq : (box17503_6_gram178_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_6_gram179_run0 := by decide +kernel

private theorem box17503_6_gram179_run : box17503_6_gram178_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_6_gram179_run0 :=
  box17503_6_gram179_run0_eq

private def box17503_6_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram179_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram179_left : Option (Grid 11) := box17503_6_gram179_leftRows.map Grid.ofRows
private theorem box17503_6_gram179_left_eq : splitChild? row17503Orientation.signs box17503_6_gram179_run0 0 0 1 8 (123295766157314) false = box17503_6_gram179_left := by decide +kernel

private def box17503_6_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram179_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram179_right : Option (Grid 11) := box17503_6_gram179_rightRows.map Grid.ofRows
private theorem box17503_6_gram179_right_eq : splitChild? row17503Orientation.signs box17503_6_gram179_run0 0 0 1 8 (123295766157314) true = box17503_6_gram179_right := by decide +kernel

private def box17503_6_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram179_left.bind (run row17503Orientation.signs 8 0x8052803182a0a25050a8a0877083817350a287a1a08187318031))).map Grid.toRows)
private def box17503_6_gram180_run0 : Option (Grid 11) := box17503_6_gram180_run0Rows.map Grid.ofRows
private theorem box17503_6_gram180_run0_eq : (box17503_6_gram179_left.bind (run row17503Orientation.signs 8 0x8052803182a0a25050a8a0877083817350a287a1a08187318031)) = box17503_6_gram180_run0 := by decide +kernel

private def box17503_6_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram180_run0.bind (run row17503Orientation.signs 5 0x8052803182a0a25050a8))).map Grid.toRows)
private def box17503_6_gram180_run8 : Option (Grid 11) := box17503_6_gram180_run8Rows.map Grid.ofRows
private theorem box17503_6_gram180_run8_eq : (box17503_6_gram180_run0.bind (run row17503Orientation.signs 5 0x8052803182a0a25050a8)) = box17503_6_gram180_run8 := by decide +kernel

private theorem box17503_6_gram180_run : box17503_6_gram179_left.bind (run row17503Orientation.signs 13 0x8052803182a0a25050a8a0877083817350a287a1a08187318031) = box17503_6_gram180_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8052803182a0a25050a8a0877083817350a287a1a08187318031 box17503_6_gram180_run0_eq (box17503_6_gram180_run8_eq)

def box17503_6_gram180 : Tree 11 := .close 13 0x8052803182a0a25050a8a0877083817350a287a1a08187318031
private theorem box17503_6_gram180_checked : box17503_6_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram179_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram180_run (by decide +kernel)

private def box17503_6_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram179_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183708387a175a887a35183a381a0818031))).map Grid.toRows)
private def box17503_6_gram181_run0 : Option (Grid 11) := box17503_6_gram181_run0Rows.map Grid.ofRows
private theorem box17503_6_gram181_run0_eq : (box17503_6_gram179_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183708387a175a887a35183a381a0818031)) = box17503_6_gram181_run0 := by decide +kernel

private def box17503_6_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram181_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183))).map Grid.toRows)
private def box17503_6_gram181_run8 : Option (Grid 11) := box17503_6_gram181_run8Rows.map Grid.ofRows
private theorem box17503_6_gram181_run8_eq : (box17503_6_gram181_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183)) = box17503_6_gram181_run8 := by decide +kernel

private def box17503_6_gram181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram181_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a0a28575a174a1))).map Grid.toRows)
private def box17503_6_gram181_run16 : Option (Grid 11) := box17503_6_gram181_run16Rows.map Grid.ofRows
private theorem box17503_6_gram181_run16_eq : (box17503_6_gram181_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285a97482a0a28575a174a1)) = box17503_6_gram181_run16 := by decide +kernel

private def box17503_6_gram181_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram181_run16.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_6_gram181_run24 : Option (Grid 11) := box17503_6_gram181_run24Rows.map Grid.ofRows
private theorem box17503_6_gram181_run24_eq : (box17503_6_gram181_run16.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_6_gram181_run24 := by decide +kernel

private theorem box17503_6_gram181_run : box17503_6_gram179_right.bind (run row17503Orientation.signs 26 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183708387a175a887a35183a381a0818031) = box17503_6_gram181_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183708387a175a887a35183a381a0818031 box17503_6_gram181_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183 box17503_6_gram181_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a2857285a97482a0a28575a174a1 box17503_6_gram181_run16_eq (box17503_6_gram181_run24_eq)))

def box17503_6_gram181 : Tree 11 := .close 26 0xa21021a99276a2857285a97482a0a28575a174a182a197817481a25151a85187a0877183708387a175a887a35183a381a0818031
private theorem box17503_6_gram181_checked : box17503_6_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram179_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram181_run (by decide +kernel)

def box17503_6_gram179 : Tree 11 := .split 2 0x82a5a285 1 8 (123295766157314) box17503_6_gram180 box17503_6_gram181
private theorem box17503_6_gram179_checked : box17503_6_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram178_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram179_run box17503_6_gram179_left_eq box17503_6_gram179_right_eq box17503_6_gram180_checked box17503_6_gram181_checked

private def box17503_6_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram178_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381))).map Grid.toRows)
private def box17503_6_gram182_run0 : Option (Grid 11) := box17503_6_gram182_run0Rows.map Grid.ofRows
private theorem box17503_6_gram182_run0_eq : (box17503_6_gram178_right.bind (run row17503Orientation.signs 8 0xa28582a1a28582a1a25151a8518353a8a381)) = box17503_6_gram182_run0 := by decide +kernel

private def box17503_6_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram182_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_6_gram182_run8 : Option (Grid 11) := box17503_6_gram182_run8Rows.map Grid.ofRows
private theorem box17503_6_gram182_run8_eq : (box17503_6_gram182_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_6_gram182_run8 := by decide +kernel

private theorem box17503_6_gram182_run : box17503_6_gram178_right.bind (run row17503Orientation.signs 9 0xa28582a1a28582a1a25151a8518353a8a381) = box17503_6_gram182_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28582a1a28582a1a25151a8518353a8a381 box17503_6_gram182_run0_eq (box17503_6_gram182_run8_eq)

private def box17503_6_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram182_run8 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram182_left : Option (Grid 11) := box17503_6_gram182_leftRows.map Grid.ofRows
private theorem box17503_6_gram182_left_eq : splitChild? row17503Orientation.signs box17503_6_gram182_run8 0 0 1 8 (123295766157314) false = box17503_6_gram182_left := by decide +kernel

private def box17503_6_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram182_run8 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram182_right : Option (Grid 11) := box17503_6_gram182_rightRows.map Grid.ofRows
private theorem box17503_6_gram182_right_eq : splitChild? row17503Orientation.signs box17503_6_gram182_run8 0 0 1 8 (123295766157314) true = box17503_6_gram182_right := by decide +kernel

private def box17503_6_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram182_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_6_gram183_run0 : Option (Grid 11) := box17503_6_gram183_run0Rows.map Grid.ofRows
private theorem box17503_6_gram183_run0_eq : (box17503_6_gram182_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_6_gram183_run0 := by decide +kernel

private theorem box17503_6_gram183_run : box17503_6_gram182_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_6_gram183_run0 :=
  box17503_6_gram183_run0_eq

def box17503_6_gram183 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_6_gram183_checked : box17503_6_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram182_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram183_run (by decide +kernel)

private def box17503_6_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram182_right.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285918487a384a182a1a381a08140818031))).map Grid.toRows)
private def box17503_6_gram184_run0 : Option (Grid 11) := box17503_6_gram184_run0Rows.map Grid.ofRows
private theorem box17503_6_gram184_run0_eq : (box17503_6_gram182_right.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285918487a384a182a1a381a08140818031)) = box17503_6_gram184_run0 := by decide +kernel

private def box17503_6_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram184_run0.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285))).map Grid.toRows)
private def box17503_6_gram184_run8 : Option (Grid 11) := box17503_6_gram184_run8Rows.map Grid.ofRows
private theorem box17503_6_gram184_run8_eq : (box17503_6_gram184_run0.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285)) = box17503_6_gram184_run8 := by decide +kernel

private def box17503_6_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram184_run8.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a1))).map Grid.toRows)
private def box17503_6_gram184_run16 : Option (Grid 11) := box17503_6_gram184_run16Rows.map Grid.ofRows
private theorem box17503_6_gram184_run16_eq : (box17503_6_gram184_run8.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a1)) = box17503_6_gram184_run16 := by decide +kernel

private def box17503_6_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram184_run16.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a087))).map Grid.toRows)
private def box17503_6_gram184_run24 : Option (Grid 11) := box17503_6_gram184_run24Rows.map Grid.ofRows
private theorem box17503_6_gram184_run24_eq : (box17503_6_gram184_run16.bind (run row17503Orientation.signs 8 0xa09490a2905292a14081a92184a021a0a980a087)) = box17503_6_gram184_run24 := by decide +kernel

private def box17503_6_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram184_run24.bind (run row17503Orientation.signs 2 0xa09490a2))).map Grid.toRows)
private def box17503_6_gram184_run32 : Option (Grid 11) := box17503_6_gram184_run32Rows.map Grid.ofRows
private theorem box17503_6_gram184_run32_eq : (box17503_6_gram184_run24.bind (run row17503Orientation.signs 2 0xa09490a2)) = box17503_6_gram184_run32 := by decide +kernel

private theorem box17503_6_gram184_run : box17503_6_gram182_right.bind (run row17503Orientation.signs 34 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285918487a384a182a1a381a08140818031) = box17503_6_gram184_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285918487a384a182a1a381a08140818031 box17503_6_gram184_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285 box17503_6_gram184_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a1 box17503_6_gram184_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa09490a2905292a14081a92184a021a0a980a087 box17503_6_gram184_run24_eq (box17503_6_gram184_run32_eq))))

def box17503_6_gram184 : Tree 11 := .close 34 0xa09490a2905292a14081a92184a021a0a980a08750879276a285728597a487a175a174a174814081904182a071a851a870a8a285918487a384a182a1a381a08140818031
private theorem box17503_6_gram184_checked : box17503_6_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram182_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram184_run (by decide +kernel)

def box17503_6_gram182 : Tree 11 := .split 9 0xa28582a1a28582a1a25151a8518353a8a381 1 8 (123295766157314) box17503_6_gram183 box17503_6_gram184
private theorem box17503_6_gram182_checked : box17503_6_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram182_run box17503_6_gram182_left_eq box17503_6_gram182_right_eq box17503_6_gram183_checked box17503_6_gram184_checked

def box17503_6_gram178 : Tree 11 := .split 3 0xa041408184a1 8 10 (-120908491555489) box17503_6_gram179 box17503_6_gram182
private theorem box17503_6_gram178_checked : box17503_6_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram177_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram178_run box17503_6_gram178_left_eq box17503_6_gram178_right_eq box17503_6_gram179_checked box17503_6_gram182_checked

private def box17503_6_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram177_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_6_gram185_run0 : Option (Grid 11) := box17503_6_gram185_run0Rows.map Grid.ofRows
private theorem box17503_6_gram185_run0_eq : (box17503_6_gram177_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_6_gram185_run0 := by decide +kernel

private theorem box17503_6_gram185_run : box17503_6_gram177_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_6_gram185_run0 :=
  box17503_6_gram185_run0_eq

private def box17503_6_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram185_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram185_left : Option (Grid 11) := box17503_6_gram185_leftRows.map Grid.ofRows
private theorem box17503_6_gram185_left_eq : splitChild? row17503Orientation.signs box17503_6_gram185_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram185_left := by decide +kernel

private def box17503_6_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram185_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram185_right : Option (Grid 11) := box17503_6_gram185_rightRows.map Grid.ofRows
private theorem box17503_6_gram185_right_eq : splitChild? row17503Orientation.signs box17503_6_gram185_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram185_right := by decide +kernel

private def box17503_6_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram185_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_6_gram186_run0 : Option (Grid 11) := box17503_6_gram186_run0Rows.map Grid.ofRows
private theorem box17503_6_gram186_run0_eq : (box17503_6_gram185_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_6_gram186_run0 := by decide +kernel

private theorem box17503_6_gram186_run : box17503_6_gram185_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_6_gram186_run0 :=
  box17503_6_gram186_run0_eq

private def box17503_6_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram186_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram186_left : Option (Grid 11) := box17503_6_gram186_leftRows.map Grid.ofRows
private theorem box17503_6_gram186_left_eq : splitChild? row17503Orientation.signs box17503_6_gram186_run0 0 0 1 8 (123295766157314) false = box17503_6_gram186_left := by decide +kernel

private def box17503_6_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram186_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram186_right : Option (Grid 11) := box17503_6_gram186_rightRows.map Grid.ofRows
private theorem box17503_6_gram186_right_eq : splitChild? row17503Orientation.signs box17503_6_gram186_run0 0 0 1 8 (123295766157314) true = box17503_6_gram186_right := by decide +kernel

private def box17503_6_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram186_left.bind (run row17503Orientation.signs 8 0x7430438184a070a8a0814081a04175a851a8518384a1408187318031))).map Grid.toRows)
private def box17503_6_gram187_run0 : Option (Grid 11) := box17503_6_gram187_run0Rows.map Grid.ofRows
private theorem box17503_6_gram187_run0_eq : (box17503_6_gram186_left.bind (run row17503Orientation.signs 8 0x7430438184a070a8a0814081a04175a851a8518384a1408187318031)) = box17503_6_gram187_run0 := by decide +kernel

private def box17503_6_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram187_run0.bind (run row17503Orientation.signs 6 0x7430438184a070a8a0814081))).map Grid.toRows)
private def box17503_6_gram187_run8 : Option (Grid 11) := box17503_6_gram187_run8Rows.map Grid.ofRows
private theorem box17503_6_gram187_run8_eq : (box17503_6_gram187_run0.bind (run row17503Orientation.signs 6 0x7430438184a070a8a0814081)) = box17503_6_gram187_run8 := by decide +kernel

private theorem box17503_6_gram187_run : box17503_6_gram186_left.bind (run row17503Orientation.signs 14 0x7430438184a070a8a0814081a04175a851a8518384a1408187318031) = box17503_6_gram187_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x7430438184a070a8a0814081a04175a851a8518384a1408187318031 box17503_6_gram187_run0_eq (box17503_6_gram187_run8_eq)

private def box17503_6_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram187_run8 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram187_left : Option (Grid 11) := box17503_6_gram187_leftRows.map Grid.ofRows
private theorem box17503_6_gram187_left_eq : splitChild? row17503Orientation.signs box17503_6_gram187_run8 0 0 1 10 (82749342637072) false = box17503_6_gram187_left := by decide +kernel

private def box17503_6_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram187_run8 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram187_right : Option (Grid 11) := box17503_6_gram187_rightRows.map Grid.ofRows
private theorem box17503_6_gram187_right_eq : splitChild? row17503Orientation.signs box17503_6_gram187_run8 0 0 1 10 (82749342637072) true = box17503_6_gram187_right := by decide +kernel

private def box17503_6_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram187_left.bind (run row17503Orientation.signs 8 0x9276728592a182a19781a251a9802180215050a85187a087918450a287a175a184a1a081))).map Grid.toRows)
private def box17503_6_gram188_run0 : Option (Grid 11) := box17503_6_gram188_run0Rows.map Grid.ofRows
private theorem box17503_6_gram188_run0_eq : (box17503_6_gram187_left.bind (run row17503Orientation.signs 8 0x9276728592a182a19781a251a9802180215050a85187a087918450a287a175a184a1a081)) = box17503_6_gram188_run0 := by decide +kernel

private def box17503_6_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram188_run0.bind (run row17503Orientation.signs 8 0x9276728592a182a19781a251a9802180215050a8))).map Grid.toRows)
private def box17503_6_gram188_run8 : Option (Grid 11) := box17503_6_gram188_run8Rows.map Grid.ofRows
private theorem box17503_6_gram188_run8_eq : (box17503_6_gram188_run0.bind (run row17503Orientation.signs 8 0x9276728592a182a19781a251a9802180215050a8)) = box17503_6_gram188_run8 := by decide +kernel

private def box17503_6_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram188_run8.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_6_gram188_run16 : Option (Grid 11) := box17503_6_gram188_run16Rows.map Grid.ofRows
private theorem box17503_6_gram188_run16_eq : (box17503_6_gram188_run8.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_6_gram188_run16 := by decide +kernel

private theorem box17503_6_gram188_run : box17503_6_gram187_left.bind (run row17503Orientation.signs 18 0x9276728592a182a19781a251a9802180215050a85187a087918450a287a175a184a1a081) = box17503_6_gram188_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276728592a182a19781a251a9802180215050a85187a087918450a287a175a184a1a081 box17503_6_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276728592a182a19781a251a9802180215050a8 box17503_6_gram188_run8_eq (box17503_6_gram188_run16_eq))

def box17503_6_gram188 : Tree 11 := .close 18 0x9276728592a182a19781a251a9802180215050a85187a087918450a287a175a184a1a081
private theorem box17503_6_gram188_checked : box17503_6_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram187_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram188_run (by decide +kernel)

private def box17503_6_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram187_right.bind (run row17503Orientation.signs 8 0x92819231218021308210321021a99276a2859184a97474a182a197819381a251725184a05187a0879184718387a175a184a1))).map Grid.toRows)
private def box17503_6_gram189_run0 : Option (Grid 11) := box17503_6_gram189_run0Rows.map Grid.ofRows
private theorem box17503_6_gram189_run0_eq : (box17503_6_gram187_right.bind (run row17503Orientation.signs 8 0x92819231218021308210321021a99276a2859184a97474a182a197819381a251725184a05187a0879184718387a175a184a1)) = box17503_6_gram189_run0 := by decide +kernel

private def box17503_6_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram189_run0.bind (run row17503Orientation.signs 8 0x92819231218021308210321021a99276a2859184a97474a182a197819381a2517251))).map Grid.toRows)
private def box17503_6_gram189_run8 : Option (Grid 11) := box17503_6_gram189_run8Rows.map Grid.ofRows
private theorem box17503_6_gram189_run8_eq : (box17503_6_gram189_run0.bind (run row17503Orientation.signs 8 0x92819231218021308210321021a99276a2859184a97474a182a197819381a2517251)) = box17503_6_gram189_run8 := by decide +kernel

private def box17503_6_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram189_run8.bind (run row17503Orientation.signs 8 0x92819231218021308210321021a99276a285))).map Grid.toRows)
private def box17503_6_gram189_run16 : Option (Grid 11) := box17503_6_gram189_run16Rows.map Grid.ofRows
private theorem box17503_6_gram189_run16_eq : (box17503_6_gram189_run8.bind (run row17503Orientation.signs 8 0x92819231218021308210321021a99276a285)) = box17503_6_gram189_run16 := by decide +kernel

private def box17503_6_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram189_run16.bind (run row17503Orientation.signs 1 0x9281))).map Grid.toRows)
private def box17503_6_gram189_run24 : Option (Grid 11) := box17503_6_gram189_run24Rows.map Grid.ofRows
private theorem box17503_6_gram189_run24_eq : (box17503_6_gram189_run16.bind (run row17503Orientation.signs 1 0x9281)) = box17503_6_gram189_run24 := by decide +kernel

private theorem box17503_6_gram189_run : box17503_6_gram187_right.bind (run row17503Orientation.signs 25 0x92819231218021308210321021a99276a2859184a97474a182a197819381a251725184a05187a0879184718387a175a184a1) = box17503_6_gram189_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92819231218021308210321021a99276a2859184a97474a182a197819381a251725184a05187a0879184718387a175a184a1 box17503_6_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92819231218021308210321021a99276a2859184a97474a182a197819381a2517251 box17503_6_gram189_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92819231218021308210321021a99276a285 box17503_6_gram189_run16_eq (box17503_6_gram189_run24_eq)))

def box17503_6_gram189 : Tree 11 := .close 25 0x92819231218021308210321021a99276a2859184a97474a182a197819381a251725184a05187a0879184718387a175a184a1
private theorem box17503_6_gram189_checked : box17503_6_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram187_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram189_run (by decide +kernel)

def box17503_6_gram187 : Tree 11 := .split 14 0x7430438184a070a8a0814081a04175a851a8518384a1408187318031 1 10 (82749342637072) box17503_6_gram188 box17503_6_gram189
private theorem box17503_6_gram187_checked : box17503_6_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram186_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram187_run box17503_6_gram187_left_eq box17503_6_gram187_right_eq box17503_6_gram188_checked box17503_6_gram189_checked

private def box17503_6_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram186_right.bind (run row17503Orientation.signs 4 0xa041408184a18031))).map Grid.toRows)
private def box17503_6_gram190_run0 : Option (Grid 11) := box17503_6_gram190_run0Rows.map Grid.ofRows
private theorem box17503_6_gram190_run0_eq : (box17503_6_gram186_right.bind (run row17503Orientation.signs 4 0xa041408184a18031)) = box17503_6_gram190_run0 := by decide +kernel

private theorem box17503_6_gram190_run : box17503_6_gram186_right.bind (run row17503Orientation.signs 4 0xa041408184a18031) = box17503_6_gram190_run0 :=
  box17503_6_gram190_run0_eq

private def box17503_6_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram190_run0 0 0 1 10 (82749342637072) false).map Grid.toRows)
private def box17503_6_gram190_left : Option (Grid 11) := box17503_6_gram190_leftRows.map Grid.ofRows
private theorem box17503_6_gram190_left_eq : splitChild? row17503Orientation.signs box17503_6_gram190_run0 0 0 1 10 (82749342637072) false = box17503_6_gram190_left := by decide +kernel

private def box17503_6_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram190_run0 0 0 1 10 (82749342637072) true).map Grid.toRows)
private def box17503_6_gram190_right : Option (Grid 11) := box17503_6_gram190_rightRows.map Grid.ofRows
private theorem box17503_6_gram190_right_eq : splitChild? row17503Orientation.signs box17503_6_gram190_run0 0 0 1 10 (82749342637072) true = box17503_6_gram190_right := by decide +kernel

private def box17503_6_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram190_left.bind (run row17503Orientation.signs 8 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081512075a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram191_run0 : Option (Grid 11) := box17503_6_gram191_run0Rows.map Grid.ofRows
private theorem box17503_6_gram191_run0_eq : (box17503_6_gram190_left.bind (run row17503Orientation.signs 8 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081512075a850a8918487a384a1a381a081)) = box17503_6_gram191_run0 := by decide +kernel

private def box17503_6_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram191_run0.bind (run row17503Orientation.signs 8 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081))).map Grid.toRows)
private def box17503_6_gram191_run8 : Option (Grid 11) := box17503_6_gram191_run8Rows.map Grid.ofRows
private theorem box17503_6_gram191_run8_eq : (box17503_6_gram191_run0.bind (run row17503Orientation.signs 8 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081)) = box17503_6_gram191_run8 := by decide +kernel

private def box17503_6_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram191_run8.bind (run row17503Orientation.signs 8 0xa98090529276a2517251518775a19781a3715187))).map Grid.toRows)
private def box17503_6_gram191_run16 : Option (Grid 11) := box17503_6_gram191_run16Rows.map Grid.ofRows
private theorem box17503_6_gram191_run16_eq : (box17503_6_gram191_run8.bind (run row17503Orientation.signs 8 0xa98090529276a2517251518775a19781a3715187)) = box17503_6_gram191_run16 := by decide +kernel

private def box17503_6_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram191_run16.bind (run row17503Orientation.signs 2 0xa9809052))).map Grid.toRows)
private def box17503_6_gram191_run24 : Option (Grid 11) := box17503_6_gram191_run24Rows.map Grid.ofRows
private theorem box17503_6_gram191_run24_eq : (box17503_6_gram191_run16.bind (run row17503Orientation.signs 2 0xa9809052)) = box17503_6_gram191_run24 := by decide +kernel

private theorem box17503_6_gram191_run : box17503_6_gram190_left.bind (run row17503Orientation.signs 26 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081512075a850a8918487a384a1a381a081) = box17503_6_gram191_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081512075a850a8918487a384a1a381a081 box17503_6_gram191_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081 box17503_6_gram191_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa98090529276a2517251518775a19781a3715187 box17503_6_gram191_run16_eq (box17503_6_gram191_run24_eq)))

private def box17503_6_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram191_run24 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram191_left : Option (Grid 11) := box17503_6_gram191_leftRows.map Grid.ofRows
private theorem box17503_6_gram191_left_eq : splitChild? row17503Orientation.signs box17503_6_gram191_run24 0 0 8 10 (-133628207861628) false = box17503_6_gram191_left := by decide +kernel

private def box17503_6_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram191_run24 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram191_right : Option (Grid 11) := box17503_6_gram191_rightRows.map Grid.ofRows
private theorem box17503_6_gram191_right_eq : splitChild? row17503Orientation.signs box17503_6_gram191_run24 0 0 8 10 (-133628207861628) true = box17503_6_gram191_right := by decide +kernel

private def box17503_6_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram191_left.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28575a1978182a021a0a98051a882a59184a381a08184a0))).map Grid.toRows)
private def box17503_6_gram192_run0 : Option (Grid 11) := box17503_6_gram192_run0Rows.map Grid.ofRows
private theorem box17503_6_gram192_run0_eq : (box17503_6_gram191_left.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28575a1978182a021a0a98051a882a59184a381a08184a0)) = box17503_6_gram192_run0 := by decide +kernel

private def box17503_6_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram192_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28575a1978182a0))).map Grid.toRows)
private def box17503_6_gram192_run8 : Option (Grid 11) := box17503_6_gram192_run8Rows.map Grid.ofRows
private theorem box17503_6_gram192_run8_eq : (box17503_6_gram192_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927672a5a28575a1978182a0)) = box17503_6_gram192_run8 := by decide +kernel

private def box17503_6_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram192_run8.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_6_gram192_run16 : Option (Grid 11) := box17503_6_gram192_run16Rows.map Grid.ofRows
private theorem box17503_6_gram192_run16_eq : (box17503_6_gram192_run8.bind (run row17503Orientation.signs 1 0x3210)) = box17503_6_gram192_run16 := by decide +kernel

private theorem box17503_6_gram192_run : box17503_6_gram191_left.bind (run row17503Orientation.signs 17 0x321021a932a8927672a5a28575a1978182a021a0a98051a882a59184a381a08184a0) = box17503_6_gram192_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x321021a932a8927672a5a28575a1978182a021a0a98051a882a59184a381a08184a0 box17503_6_gram192_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a932a8927672a5a28575a1978182a0 box17503_6_gram192_run8_eq (box17503_6_gram192_run16_eq))

def box17503_6_gram192 : Tree 11 := .close 17 0x321021a932a8927672a5a28575a1978182a021a0a98051a882a59184a381a08184a0
private theorem box17503_6_gram192_checked : box17503_6_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram191_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram192_run (by decide +kernel)

private def box17503_6_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram191_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918487a184a182a0))).map Grid.toRows)
private def box17503_6_gram193_run0 : Option (Grid 11) := box17503_6_gram193_run0Rows.map Grid.ofRows
private theorem box17503_6_gram193_run0_eq : (box17503_6_gram191_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a2857285918487a184a182a0)) = box17503_6_gram193_run0 := by decide +kernel

private def box17503_6_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram193_run0.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_6_gram193_run8 : Option (Grid 11) := box17503_6_gram193_run8Rows.map Grid.ofRows
private theorem box17503_6_gram193_run8_eq : (box17503_6_gram193_run0.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_6_gram193_run8 := by decide +kernel

private theorem box17503_6_gram193_run : box17503_6_gram191_right.bind (run row17503Orientation.signs 10 0x312021a932a89276a2857285918487a184a182a0) = box17503_6_gram193_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x312021a932a89276a2857285918487a184a182a0 box17503_6_gram193_run0_eq (box17503_6_gram193_run8_eq)

def box17503_6_gram193 : Tree 11 := .close 10 0x312021a932a89276a2857285918487a184a182a0
private theorem box17503_6_gram193_checked : box17503_6_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram193_run (by decide +kernel)

def box17503_6_gram191 : Tree 11 := .split 26 0xa98090529276a2517251518775a19781a371518771a475a17481904151a8518787a14081512075a850a8918487a384a1a381a081 8 10 (-133628207861628) box17503_6_gram192 box17503_6_gram193
private theorem box17503_6_gram191_checked : box17503_6_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram190_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram191_run box17503_6_gram191_left_eq box17503_6_gram191_right_eq box17503_6_gram192_checked box17503_6_gram193_checked

private def box17503_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram190_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_6_gram194_run0 : Option (Grid 11) := box17503_6_gram194_run0Rows.map Grid.ofRows
private theorem box17503_6_gram194_run0_eq : (box17503_6_gram190_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_6_gram194_run0 := by decide +kernel

private theorem box17503_6_gram194_run : box17503_6_gram190_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_6_gram194_run0 :=
  box17503_6_gram194_run0_eq

private def box17503_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram194_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram194_left : Option (Grid 11) := box17503_6_gram194_leftRows.map Grid.ofRows
private theorem box17503_6_gram194_left_eq : splitChild? row17503Orientation.signs box17503_6_gram194_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram194_left := by decide +kernel

private def box17503_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram194_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram194_right : Option (Grid 11) := box17503_6_gram194_rightRows.map Grid.ofRows
private theorem box17503_6_gram194_right_eq : splitChild? row17503Orientation.signs box17503_6_gram194_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram194_right := by decide +kernel

private def box17503_6_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram194_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041512053a850a882a5918484a1a381a081))).map Grid.toRows)
private def box17503_6_gram195_run0 : Option (Grid 11) := box17503_6_gram195_run0Rows.map Grid.ofRows
private theorem box17503_6_gram195_run0_eq : (box17503_6_gram194_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041512053a850a882a5918484a1a381a081)) = box17503_6_gram195_run0 := by decide +kernel

private def box17503_6_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram195_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041))).map Grid.toRows)
private def box17503_6_gram195_run8 : Option (Grid 11) := box17503_6_gram195_run8Rows.map Grid.ofRows
private theorem box17503_6_gram195_run8_eq : (box17503_6_gram195_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041)) = box17503_6_gram195_run8 := by decide +kernel

private def box17503_6_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram195_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0))).map Grid.toRows)
private def box17503_6_gram195_run16 : Option (Grid 11) := box17503_6_gram195_run16Rows.map Grid.ofRows
private theorem box17503_6_gram195_run16_eq : (box17503_6_gram195_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0)) = box17503_6_gram195_run16 := by decide +kernel

private def box17503_6_gram195_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram195_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8))).map Grid.toRows)
private def box17503_6_gram195_run24 : Option (Grid 11) := box17503_6_gram195_run24Rows.map Grid.ofRows
private theorem box17503_6_gram195_run24_eq : (box17503_6_gram195_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a4976274a192a172a182a0213032a8)) = box17503_6_gram195_run24 := by decide +kernel

private def box17503_6_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram195_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_6_gram195_run32 : Option (Grid 11) := box17503_6_gram195_run32Rows.map Grid.ofRows
private theorem box17503_6_gram195_run32_eq : (box17503_6_gram195_run24.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_6_gram195_run32 := by decide +kernel

private theorem box17503_6_gram195_run : box17503_6_gram194_left.bind (run row17503Orientation.signs 37 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041512053a850a882a5918484a1a381a081) = box17503_6_gram195_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041512053a850a882a5918484a1a381a081 box17503_6_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041 box17503_6_gram195_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0 box17503_6_gram195_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28597a4976274a192a172a182a0213032a8 box17503_6_gram195_run24_eq (box17503_6_gram195_run32_eq))))

def box17503_6_gram195 : Tree 11 := .close 37 0x21a7219772969276a28597a4976274a192a172a182a0213032a8927672a5a28597a471a474a1a37182a0745375a154a1a251a98051a843819041512053a850a882a5918484a1a381a081
private theorem box17503_6_gram195_checked : box17503_6_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram195_run (by decide +kernel)

private def box17503_6_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram194_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a98075a19781a251903151a8518387a1938153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram196_run0 : Option (Grid 11) := box17503_6_gram196_run0Rows.map Grid.ofRows
private theorem box17503_6_gram196_run0_eq : (box17503_6_gram194_right.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a98075a19781a251903151a8518387a1938153a8918487a384a1a381a081)) = box17503_6_gram196_run0 := by decide +kernel

private def box17503_6_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram196_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a98075a19781a251903151a85183))).map Grid.toRows)
private def box17503_6_gram196_run8 : Option (Grid 11) := box17503_6_gram196_run8Rows.map Grid.ofRows
private theorem box17503_6_gram196_run8_eq : (box17503_6_gram196_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285728582a0a98075a19781a251903151a85183)) = box17503_6_gram196_run8 := by decide +kernel

private def box17503_6_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram196_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285))).map Grid.toRows)
private def box17503_6_gram196_run16 : Option (Grid 11) := box17503_6_gram196_run16Rows.map Grid.ofRows
private theorem box17503_6_gram196_run16_eq : (box17503_6_gram196_run8.bind (run row17503Orientation.signs 5 0xa21021a99276a2857285)) = box17503_6_gram196_run16 := by decide +kernel

private theorem box17503_6_gram196_run : box17503_6_gram194_right.bind (run row17503Orientation.signs 21 0xa21021a99276a285728582a0a98075a19781a251903151a8518387a1938153a8918487a384a1a381a081) = box17503_6_gram196_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a285728582a0a98075a19781a251903151a8518387a1938153a8918487a384a1a381a081 box17503_6_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a285728582a0a98075a19781a251903151a85183 box17503_6_gram196_run8_eq (box17503_6_gram196_run16_eq))

def box17503_6_gram196 : Tree 11 := .close 21 0xa21021a99276a285728582a0a98075a19781a251903151a8518387a1938153a8918487a384a1a381a081
private theorem box17503_6_gram196_checked : box17503_6_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram196_run (by decide +kernel)

def box17503_6_gram194 : Tree 11 := .split 1 0x91a4 8 10 (-133628207861628) box17503_6_gram195 box17503_6_gram196
private theorem box17503_6_gram194_checked : box17503_6_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram190_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram194_run box17503_6_gram194_left_eq box17503_6_gram194_right_eq box17503_6_gram195_checked box17503_6_gram196_checked

def box17503_6_gram190 : Tree 11 := .split 4 0xa041408184a18031 1 10 (82749342637072) box17503_6_gram191 box17503_6_gram194
private theorem box17503_6_gram190_checked : box17503_6_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram186_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram190_run box17503_6_gram190_left_eq box17503_6_gram190_right_eq box17503_6_gram191_checked box17503_6_gram194_checked

def box17503_6_gram186 : Tree 11 := .split 3 0x53a882a5a285 1 8 (123295766157314) box17503_6_gram187 box17503_6_gram190
private theorem box17503_6_gram186_checked : box17503_6_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram185_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram186_run box17503_6_gram186_left_eq box17503_6_gram186_right_eq box17503_6_gram187_checked box17503_6_gram190_checked

private def box17503_6_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram185_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_6_gram197_run0 : Option (Grid 11) := box17503_6_gram197_run0Rows.map Grid.ofRows
private theorem box17503_6_gram197_run0_eq : (box17503_6_gram185_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_6_gram197_run0 := by decide +kernel

private theorem box17503_6_gram197_run : box17503_6_gram185_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_6_gram197_run0 :=
  box17503_6_gram197_run0_eq

private def box17503_6_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram197_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram197_left : Option (Grid 11) := box17503_6_gram197_leftRows.map Grid.ofRows
private theorem box17503_6_gram197_left_eq : splitChild? row17503Orientation.signs box17503_6_gram197_run0 0 0 1 8 (123295766157314) false = box17503_6_gram197_left := by decide +kernel

private def box17503_6_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram197_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram197_right : Option (Grid 11) := box17503_6_gram197_rightRows.map Grid.ofRows
private theorem box17503_6_gram197_right_eq : splitChild? row17503Orientation.signs box17503_6_gram197_run0 0 0 1 8 (123295766157314) true = box17503_6_gram197_right := by decide +kernel

private def box17503_6_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram197_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a175a887a350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_6_gram198_run0 : Option (Grid 11) := box17503_6_gram198_run0Rows.map Grid.ofRows
private theorem box17503_6_gram198_run0_eq : (box17503_6_gram197_left.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a175a887a350a284a1a381a08187318031)) = box17503_6_gram198_run0 := by decide +kernel

private def box17503_6_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram198_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a1))).map Grid.toRows)
private def box17503_6_gram198_run8 : Option (Grid 11) := box17503_6_gram198_run8Rows.map Grid.ofRows
private theorem box17503_6_gram198_run8_eq : (box17503_6_gram198_run0.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a1)) = box17503_6_gram198_run8 := by decide +kernel

private def box17503_6_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram198_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a0a980a250215051a850a8))).map Grid.toRows)
private def box17503_6_gram198_run16 : Option (Grid 11) := box17503_6_gram198_run16Rows.map Grid.ofRows
private theorem box17503_6_gram198_run16_eq : (box17503_6_gram198_run8.bind (run row17503Orientation.signs 8 0x7296728575a192a19781a25182a0a980a250215051a850a8)) = box17503_6_gram198_run16 := by decide +kernel

private def box17503_6_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram198_run16.bind (run row17503Orientation.signs 4 0x7296728575a192a1))).map Grid.toRows)
private def box17503_6_gram198_run24 : Option (Grid 11) := box17503_6_gram198_run24Rows.map Grid.ofRows
private theorem box17503_6_gram198_run24_eq : (box17503_6_gram198_run16.bind (run row17503Orientation.signs 4 0x7296728575a192a1)) = box17503_6_gram198_run24 := by decide +kernel

private theorem box17503_6_gram198_run : box17503_6_gram197_left.bind (run row17503Orientation.signs 28 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a175a887a350a284a1a381a08187318031) = box17503_6_gram198_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a175a887a350a284a1a381a08187318031 box17503_6_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a1 box17503_6_gram198_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x7296728575a192a19781a25182a0a980a250215051a850a8 box17503_6_gram198_run16_eq (box17503_6_gram198_run24_eq)))

def box17503_6_gram198 : Tree 11 := .close 28 0x7296728575a192a19781a25182a0a980a250215051a850a85187a0879184718351837083817387a175a887a350a284a1a381a08187318031
private theorem box17503_6_gram198_checked : box17503_6_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram198_run (by decide +kernel)

private def box17503_6_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram197_right.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a151a8518375a853a884a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram199_run0 : Option (Grid 11) := box17503_6_gram199_run0Rows.map Grid.ofRows
private theorem box17503_6_gram199_run0_eq : (box17503_6_gram197_right.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a151a8518375a853a884a1a381a0818031)) = box17503_6_gram199_run0 := by decide +kernel

private def box17503_6_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram199_run0.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a1))).map Grid.toRows)
private def box17503_6_gram199_run8 : Option (Grid 11) := box17503_6_gram199_run8Rows.map Grid.ofRows
private theorem box17503_6_gram199_run8_eq : (box17503_6_gram199_run0.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a1)) = box17503_6_gram199_run8 := by decide +kernel

private def box17503_6_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram199_run8.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187))).map Grid.toRows)
private def box17503_6_gram199_run16 : Option (Grid 11) := box17503_6_gram199_run16Rows.map Grid.ofRows
private theorem box17503_6_gram199_run16_eq : (box17503_6_gram199_run8.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187)) = box17503_6_gram199_run16 := by decide +kernel

private def box17503_6_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram199_run16.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0))).map Grid.toRows)
private def box17503_6_gram199_run24 : Option (Grid 11) := box17503_6_gram199_run24Rows.map Grid.ofRows
private theorem box17503_6_gram199_run24_eq : (box17503_6_gram199_run16.bind (run row17503Orientation.signs 8 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0)) = box17503_6_gram199_run24 := by decide +kernel

private def box17503_6_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram199_run24.bind (run row17503Orientation.signs 6 0xa251a24142a021a0a1205120))).map Grid.toRows)
private def box17503_6_gram199_run32 : Option (Grid 11) := box17503_6_gram199_run32Rows.map Grid.ofRows
private theorem box17503_6_gram199_run32_eq : (box17503_6_gram199_run24.bind (run row17503Orientation.signs 6 0xa251a24142a021a0a1205120)) = box17503_6_gram199_run32 := by decide +kernel

private theorem box17503_6_gram199_run : box17503_6_gram197_right.bind (run row17503Orientation.signs 38 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a151a8518375a853a884a1a381a0818031) = box17503_6_gram199_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a151a8518375a853a884a1a381a0818031 box17503_6_gram199_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a1 box17503_6_gram199_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187 box17503_6_gram199_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0 box17503_6_gram199_run24_eq (box17503_6_gram199_run32_eq))))

def box17503_6_gram199 : Tree 11 := .close 38 0xa251a24142a021a0a120512021a942989276a2857285a974978182a0918475a174a17451a25184a050a85187a0877183708387a1408187a575a154a151a8518375a853a884a1a381a0818031
private theorem box17503_6_gram199_checked : box17503_6_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram197_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram199_run (by decide +kernel)

def box17503_6_gram197 : Tree 11 := .split 3 0xa041408184a1 1 8 (123295766157314) box17503_6_gram198 box17503_6_gram199
private theorem box17503_6_gram197_checked : box17503_6_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram185_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram197_run box17503_6_gram197_left_eq box17503_6_gram197_right_eq box17503_6_gram198_checked box17503_6_gram199_checked

def box17503_6_gram185 : Tree 11 := .split 1 0xa371 8 10 (-120908491555489) box17503_6_gram186 box17503_6_gram197
private theorem box17503_6_gram185_checked : box17503_6_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram177_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram185_run box17503_6_gram185_left_eq box17503_6_gram185_right_eq box17503_6_gram186_checked box17503_6_gram197_checked

def box17503_6_gram177 : Tree 11 := .split 0 0x0 1 10 (70029626330934) box17503_6_gram178 box17503_6_gram185
theorem box17503_6_gram177_checked : box17503_6_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram176_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram177_run box17503_6_gram177_left_eq box17503_6_gram177_right_eq box17503_6_gram178_checked box17503_6_gram185_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
