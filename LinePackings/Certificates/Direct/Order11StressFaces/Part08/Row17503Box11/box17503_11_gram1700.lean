module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1700_run : box17503_11_gram1699_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1699_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1699_left

private def box17503_11_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1699_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1700_left : Option (Grid 11) := box17503_11_gram1700_leftRows.map Grid.ofRows
private theorem box17503_11_gram1700_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1699_left 0 0 1 8 (126722505192529) false = box17503_11_gram1700_left := by decide +kernel

private def box17503_11_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1699_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1700_right : Option (Grid 11) := box17503_11_gram1700_rightRows.map Grid.ofRows
private theorem box17503_11_gram1700_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1699_left 0 0 1 8 (126722505192529) true = box17503_11_gram1700_right := by decide +kernel

private def box17503_11_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1700_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1701_run0 : Option (Grid 11) := box17503_11_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1701_run0_eq : (box17503_11_gram1700_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1701_run0 := by decide +kernel

private theorem box17503_11_gram1701_run : box17503_11_gram1700_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1701_run0 :=
  box17503_11_gram1701_run0_eq

private def box17503_11_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1701_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1701_left : Option (Grid 11) := box17503_11_gram1701_leftRows.map Grid.ofRows
private theorem box17503_11_gram1701_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1701_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1701_left := by decide +kernel

private def box17503_11_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1701_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1701_right : Option (Grid 11) := box17503_11_gram1701_rightRows.map Grid.ofRows
private theorem box17503_11_gram1701_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1701_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1701_right := by decide +kernel

private def box17503_11_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1701_left.bind (run row17503Orientation.signs 2 0x51a4a081))).map Grid.toRows)
private def box17503_11_gram1702_run0 : Option (Grid 11) := box17503_11_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1702_run0_eq : (box17503_11_gram1701_left.bind (run row17503Orientation.signs 2 0x51a4a081)) = box17503_11_gram1702_run0 := by decide +kernel

private theorem box17503_11_gram1702_run : box17503_11_gram1701_left.bind (run row17503Orientation.signs 2 0x51a4a081) = box17503_11_gram1702_run0 :=
  box17503_11_gram1702_run0_eq

private def box17503_11_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1702_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1702_left : Option (Grid 11) := box17503_11_gram1702_leftRows.map Grid.ofRows
private theorem box17503_11_gram1702_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1702_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1702_left := by decide +kernel

private def box17503_11_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1702_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1702_right : Option (Grid 11) := box17503_11_gram1702_rightRows.map Grid.ofRows
private theorem box17503_11_gram1702_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1702_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1702_right := by decide +kernel

private def box17503_11_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1702_left.bind (run row17503Orientation.signs 8 0xa28591a4904182a021a0a28582a0a28582a054a1a9814081a25153a851a882a591a484a1a381))).map Grid.toRows)
private def box17503_11_gram1703_run0 : Option (Grid 11) := box17503_11_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1703_run0_eq : (box17503_11_gram1702_left.bind (run row17503Orientation.signs 8 0xa28591a4904182a021a0a28582a0a28582a054a1a9814081a25153a851a882a591a484a1a381)) = box17503_11_gram1703_run0 := by decide +kernel

private def box17503_11_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1703_run0.bind (run row17503Orientation.signs 8 0xa28591a4904182a021a0a28582a0a28582a054a1a981))).map Grid.toRows)
private def box17503_11_gram1703_run8 : Option (Grid 11) := box17503_11_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1703_run8_eq : (box17503_11_gram1703_run0.bind (run row17503Orientation.signs 8 0xa28591a4904182a021a0a28582a0a28582a054a1a981)) = box17503_11_gram1703_run8 := by decide +kernel

private def box17503_11_gram1703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1703_run8.bind (run row17503Orientation.signs 3 0xa28591a49041))).map Grid.toRows)
private def box17503_11_gram1703_run16 : Option (Grid 11) := box17503_11_gram1703_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1703_run16_eq : (box17503_11_gram1703_run8.bind (run row17503Orientation.signs 3 0xa28591a49041)) = box17503_11_gram1703_run16 := by decide +kernel

private theorem box17503_11_gram1703_run : box17503_11_gram1702_left.bind (run row17503Orientation.signs 19 0xa28591a4904182a021a0a28582a0a28582a054a1a9814081a25153a851a882a591a484a1a381) = box17503_11_gram1703_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa28591a4904182a021a0a28582a0a28582a054a1a9814081a25153a851a882a591a484a1a381 box17503_11_gram1703_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa28591a4904182a021a0a28582a0a28582a054a1a981 box17503_11_gram1703_run8_eq (box17503_11_gram1703_run16_eq))

private def box17503_11_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1703_run16 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1703_left : Option (Grid 11) := box17503_11_gram1703_leftRows.map Grid.ofRows
private theorem box17503_11_gram1703_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1703_run16 0 0 1 8 (114613570270901) false = box17503_11_gram1703_left := by decide +kernel

private def box17503_11_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1703_run16 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1703_right : Option (Grid 11) := box17503_11_gram1703_rightRows.map Grid.ofRows
private theorem box17503_11_gram1703_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1703_run16 0 0 1 8 (114613570270901) true = box17503_11_gram1703_right := by decide +kernel

private def box17503_11_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1703_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081958050a89184908484a1a0818031))).map Grid.toRows)
private def box17503_11_gram1704_run0 : Option (Grid 11) := box17503_11_gram1704_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1704_run0_eq : (box17503_11_gram1703_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a9819081958050a89184908484a1a0818031)) = box17503_11_gram1704_run0 := by decide +kernel

private def box17503_11_gram1704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1704_run0.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a981))).map Grid.toRows)
private def box17503_11_gram1704_run8 : Option (Grid 11) := box17503_11_gram1704_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1704_run8_eq : (box17503_11_gram1704_run0.bind (run row17503Orientation.signs 5 0x90a2a092905292a1a981)) = box17503_11_gram1704_run8 := by decide +kernel

private theorem box17503_11_gram1704_run : box17503_11_gram1703_left.bind (run row17503Orientation.signs 13 0x90a2a092905292a1a9819081958050a89184908484a1a0818031) = box17503_11_gram1704_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a2a092905292a1a9819081958050a89184908484a1a0818031 box17503_11_gram1704_run0_eq (box17503_11_gram1704_run8_eq)

def box17503_11_gram1704 : Tree 11 := .close 13 0x90a2a092905292a1a9819081958050a89184908484a1a0818031
private theorem box17503_11_gram1704_checked : box17503_11_gram1704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1703_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1704_run (by decide +kernel)

private def box17503_11_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1703_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a050a89184a943954391a284a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1705_run0 : Option (Grid 11) := box17503_11_gram1705_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1705_run0_eq : (box17503_11_gram1703_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a050a89184a943954391a284a1a981a38193814381a0818031)) = box17503_11_gram1705_run0 := by decide +kernel

private def box17503_11_gram1705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1705_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a050a89184a9439543))).map Grid.toRows)
private def box17503_11_gram1705_run8 : Option (Grid 11) := box17503_11_gram1705_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1705_run8_eq : (box17503_11_gram1705_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a050a89184a9439543)) = box17503_11_gram1705_run8 := by decide +kernel

private def box17503_11_gram1705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1705_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram1705_run16 : Option (Grid 11) := box17503_11_gram1705_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1705_run16_eq : (box17503_11_gram1705_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram1705_run16 := by decide +kernel

private theorem box17503_11_gram1705_run : box17503_11_gram1703_right.bind (run row17503Orientation.signs 17 0x809490a2905292a121a050a89184a943954391a284a1a981a38193814381a0818031) = box17503_11_gram1705_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a121a050a89184a943954391a284a1a981a38193814381a0818031 box17503_11_gram1705_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a121a050a89184a9439543 box17503_11_gram1705_run8_eq (box17503_11_gram1705_run16_eq))

def box17503_11_gram1705 : Tree 11 := .close 17 0x809490a2905292a121a050a89184a943954391a284a1a981a38193814381a0818031
private theorem box17503_11_gram1705_checked : box17503_11_gram1705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1703_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1705_run (by decide +kernel)

def box17503_11_gram1703 : Tree 11 := .split 19 0xa28591a4904182a021a0a28582a0a28582a054a1a9814081a25153a851a882a591a484a1a381 1 8 (114613570270901) box17503_11_gram1704 box17503_11_gram1705
private theorem box17503_11_gram1703_checked : box17503_11_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1702_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1703_run box17503_11_gram1703_left_eq box17503_11_gram1703_right_eq box17503_11_gram1704_checked box17503_11_gram1705_checked

private def box17503_11_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1702_right.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251904184a051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1706_run0 : Option (Grid 11) := box17503_11_gram1706_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1706_run0_eq : (box17503_11_gram1702_right.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251904184a051a850a8918484a140a1a081)) = box17503_11_gram1706_run0 := by decide +kernel

private def box17503_11_gram1706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1706_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251))).map Grid.toRows)
private def box17503_11_gram1706_run8 : Option (Grid 11) := box17503_11_gram1706_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1706_run8_eq : (box17503_11_gram1706_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251)) = box17503_11_gram1706_run8 := by decide +kernel

private def box17503_11_gram1706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1706_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a285))).map Grid.toRows)
private def box17503_11_gram1706_run16 : Option (Grid 11) := box17503_11_gram1706_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1706_run16_eq : (box17503_11_gram1706_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a285)) = box17503_11_gram1706_run16 := by decide +kernel

private def box17503_11_gram1706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1706_run16.bind (run row17503Orientation.signs 7 0xa941a921918091a490a4905292a1))).map Grid.toRows)
private def box17503_11_gram1706_run24 : Option (Grid 11) := box17503_11_gram1706_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1706_run24_eq : (box17503_11_gram1706_run16.bind (run row17503Orientation.signs 7 0xa941a921918091a490a4905292a1)) = box17503_11_gram1706_run24 := by decide +kernel

private theorem box17503_11_gram1706_run : box17503_11_gram1702_right.bind (run row17503Orientation.signs 31 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251904184a051a850a8918484a140a1a081) = box17503_11_gram1706_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251904184a051a850a8918484a140a1a081 box17503_11_gram1706_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251 box17503_11_gram1706_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a285 box17503_11_gram1706_run16_eq (box17503_11_gram1706_run24_eq)))

def box17503_11_gram1706 : Tree 11 := .close 31 0xa941a921918091a490a4905292a1a980a920905292a1908121a0a980a28582a0a28582a09580918490844081a251904184a051a850a8918484a140a1a081
private theorem box17503_11_gram1706_checked : box17503_11_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1702_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1706_run (by decide +kernel)

def box17503_11_gram1702 : Tree 11 := .split 2 0x51a4a081 8 10 (-87089276379344) box17503_11_gram1703 box17503_11_gram1706
private theorem box17503_11_gram1702_checked : box17503_11_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1701_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1702_run box17503_11_gram1702_left_eq box17503_11_gram1702_right_eq box17503_11_gram1703_checked box17503_11_gram1706_checked

private def box17503_11_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1701_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
private def box17503_11_gram1707_run0 : Option (Grid 11) := box17503_11_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1707_run0_eq : (box17503_11_gram1701_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_11_gram1707_run0 := by decide +kernel

private theorem box17503_11_gram1707_run : box17503_11_gram1701_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_11_gram1707_run0 :=
  box17503_11_gram1707_run0_eq

private def box17503_11_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1707_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1707_left : Option (Grid 11) := box17503_11_gram1707_leftRows.map Grid.ofRows
private theorem box17503_11_gram1707_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1707_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1707_left := by decide +kernel

private def box17503_11_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1707_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1707_right : Option (Grid 11) := box17503_11_gram1707_rightRows.map Grid.ofRows
private theorem box17503_11_gram1707_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1707_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1707_right := by decide +kernel

private def box17503_11_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1707_left.bind (run row17503Orientation.signs 5 0x903191a4a981938191a8))).map Grid.toRows)
private def box17503_11_gram1708_run0 : Option (Grid 11) := box17503_11_gram1708_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1708_run0_eq : (box17503_11_gram1707_left.bind (run row17503Orientation.signs 5 0x903191a4a981938191a8)) = box17503_11_gram1708_run0 := by decide +kernel

private theorem box17503_11_gram1708_run : box17503_11_gram1707_left.bind (run row17503Orientation.signs 5 0x903191a4a981938191a8) = box17503_11_gram1708_run0 :=
  box17503_11_gram1708_run0_eq

private def box17503_11_gram1708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1708_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1708_left : Option (Grid 11) := box17503_11_gram1708_leftRows.map Grid.ofRows
private theorem box17503_11_gram1708_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1708_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1708_left := by decide +kernel

private def box17503_11_gram1708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1708_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1708_right : Option (Grid 11) := box17503_11_gram1708_rightRows.map Grid.ofRows
private theorem box17503_11_gram1708_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1708_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1708_right := by decide +kernel

private def box17503_11_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1708_left.bind (run row17503Orientation.signs 8 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a25053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1709_run0 : Option (Grid 11) := box17503_11_gram1709_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1709_run0_eq : (box17503_11_gram1708_left.bind (run row17503Orientation.signs 8 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a25053a851a850a8918484a1a381a0818031)) = box17503_11_gram1709_run0 := by decide +kernel

private def box17503_11_gram1709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1709_run0.bind (run row17503Orientation.signs 8 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a250))).map Grid.toRows)
private def box17503_11_gram1709_run8 : Option (Grid 11) := box17503_11_gram1709_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1709_run8_eq : (box17503_11_gram1709_run0.bind (run row17503Orientation.signs 8 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a250)) = box17503_11_gram1709_run8 := by decide +kernel

private def box17503_11_gram1709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1709_run8.bind (run row17503Orientation.signs 8 0x90a290529081a285928591a282a021a0))).map Grid.toRows)
private def box17503_11_gram1709_run16 : Option (Grid 11) := box17503_11_gram1709_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1709_run16_eq : (box17503_11_gram1709_run8.bind (run row17503Orientation.signs 8 0x90a290529081a285928591a282a021a0)) = box17503_11_gram1709_run16 := by decide +kernel

private theorem box17503_11_gram1709_run : box17503_11_gram1708_left.bind (run row17503Orientation.signs 24 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a25053a851a850a8918484a1a381a0818031) = box17503_11_gram1709_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a25053a851a850a8918484a1a381a0818031 box17503_11_gram1709_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a250 box17503_11_gram1709_run8_eq (box17503_11_gram1709_run16_eq))

def box17503_11_gram1709 : Tree 11 := .close 24 0x90a290529081a285928591a282a021a0a285a943954354a19381438182a0a25053a851a850a8918484a1a381a0818031
private theorem box17503_11_gram1709_checked : box17503_11_gram1709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1708_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1709_run (by decide +kernel)

private def box17503_11_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1708_right.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a851a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1710_run0 : Option (Grid 11) := box17503_11_gram1710_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1710_run0_eq : (box17503_11_gram1708_right.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a851a850a891a484a1a981a381a0818031)) = box17503_11_gram1710_run0 := by decide +kernel

private def box17503_11_gram1710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1710_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a8))).map Grid.toRows)
private def box17503_11_gram1710_run8 : Option (Grid 11) := box17503_11_gram1710_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1710_run8_eq : (box17503_11_gram1710_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a8)) = box17503_11_gram1710_run8 := by decide +kernel

private def box17503_11_gram1710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1710_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a1))).map Grid.toRows)
private def box17503_11_gram1710_run16 : Option (Grid 11) := box17503_11_gram1710_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1710_run16_eq : (box17503_11_gram1710_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a1)) = box17503_11_gram1710_run16 := by decide +kernel

private def box17503_11_gram1710_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1710_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a12130321032a9))).map Grid.toRows)
private def box17503_11_gram1710_run24 : Option (Grid 11) := box17503_11_gram1710_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1710_run24_eq : (box17503_11_gram1710_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a12130321032a9)) = box17503_11_gram1710_run24 := by decide +kernel

private theorem box17503_11_gram1710_run : box17503_11_gram1708_right.bind (run row17503Orientation.signs 31 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a851a850a891a484a1a981a381a0818031) = box17503_11_gram1710_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a851a850a891a484a1a981a381a0818031 box17503_11_gram1710_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a8 box17503_11_gram1710_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a1 box17503_11_gram1710_run16_eq (box17503_11_gram1710_run24_eq)))

def box17503_11_gram1710 : Tree 11 := .close 31 0x809490a2905292a12130321032a9a285938182a0a28591a4a943954354a193814381408182a0a250215053a891a851a850a891a484a1a981a381a0818031
private theorem box17503_11_gram1710_checked : box17503_11_gram1710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1708_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1710_run (by decide +kernel)

def box17503_11_gram1708 : Tree 11 := .split 5 0x903191a4a981938191a8 1 8 (114613570270901) box17503_11_gram1709 box17503_11_gram1710
private theorem box17503_11_gram1708_checked : box17503_11_gram1708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1707_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1708_run box17503_11_gram1708_left_eq box17503_11_gram1708_right_eq box17503_11_gram1709_checked box17503_11_gram1710_checked

private def box17503_11_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1707_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a884a1a081))).map Grid.toRows)
private def box17503_11_gram1711_run0 : Option (Grid 11) := box17503_11_gram1711_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1711_run0_eq : (box17503_11_gram1707_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a884a1a081)) = box17503_11_gram1711_run0 := by decide +kernel

private theorem box17503_11_gram1711_run : box17503_11_gram1707_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a25151a884a1a081) = box17503_11_gram1711_run0 :=
  box17503_11_gram1711_run0_eq

private def box17503_11_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1711_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1711_left : Option (Grid 11) := box17503_11_gram1711_leftRows.map Grid.ofRows
private theorem box17503_11_gram1711_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1711_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1711_left := by decide +kernel

private def box17503_11_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1711_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1711_right : Option (Grid 11) := box17503_11_gram1711_rightRows.map Grid.ofRows
private theorem box17503_11_gram1711_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1711_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1711_right := by decide +kernel

private def box17503_11_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1711_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_11_gram1712_run0 : Option (Grid 11) := box17503_11_gram1712_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1712_run0_eq : (box17503_11_gram1711_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a19381a08140818031)) = box17503_11_gram1712_run0 := by decide +kernel

private def box17503_11_gram1712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1712_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a8))).map Grid.toRows)
private def box17503_11_gram1712_run8 : Option (Grid 11) := box17503_11_gram1712_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1712_run8_eq : (box17503_11_gram1712_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a8)) = box17503_11_gram1712_run8 := by decide +kernel

private def box17503_11_gram1712_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1712_run8.bind (run row17503Orientation.signs 5 0xa940a920a285905292a1))).map Grid.toRows)
private def box17503_11_gram1712_run16 : Option (Grid 11) := box17503_11_gram1712_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1712_run16_eq : (box17503_11_gram1712_run8.bind (run row17503Orientation.signs 5 0xa940a920a285905292a1)) = box17503_11_gram1712_run16 := by decide +kernel

private theorem box17503_11_gram1712_run : box17503_11_gram1711_left.bind (run row17503Orientation.signs 21 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a19381a08140818031) = box17503_11_gram1712_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a19381a08140818031 box17503_11_gram1712_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa940a920a285905292a1a9819081408184a082a021a0958050a8 box17503_11_gram1712_run8_eq (box17503_11_gram1712_run16_eq))

def box17503_11_gram1712 : Tree 11 := .close 21 0xa940a920a285905292a1a9819081408184a082a021a0958050a891849084908384a19381a08140818031
private theorem box17503_11_gram1712_checked : box17503_11_gram1712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1711_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1712_run (by decide +kernel)

private def box17503_11_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1711_right.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a193814381408182a053a891a851a850a8918484a1a981a3818031))).map Grid.toRows)
private def box17503_11_gram1713_run0 : Option (Grid 11) := box17503_11_gram1713_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1713_run0_eq : (box17503_11_gram1711_right.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a193814381408182a053a891a851a850a8918484a1a981a3818031)) = box17503_11_gram1713_run0 := by decide +kernel

private def box17503_11_gram1713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1713_run0.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a193814381408182a053a8))).map Grid.toRows)
private def box17503_11_gram1713_run8 : Option (Grid 11) := box17503_11_gram1713_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1713_run8_eq : (box17503_11_gram1713_run0.bind (run row17503Orientation.signs 8 0x809490a290529285a943954354a193814381408182a053a8)) = box17503_11_gram1713_run8 := by decide +kernel

private def box17503_11_gram1713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1713_run8.bind (run row17503Orientation.signs 4 0x809490a290529285))).map Grid.toRows)
private def box17503_11_gram1713_run16 : Option (Grid 11) := box17503_11_gram1713_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1713_run16_eq : (box17503_11_gram1713_run8.bind (run row17503Orientation.signs 4 0x809490a290529285)) = box17503_11_gram1713_run16 := by decide +kernel

private theorem box17503_11_gram1713_run : box17503_11_gram1711_right.bind (run row17503Orientation.signs 20 0x809490a290529285a943954354a193814381408182a053a891a851a850a8918484a1a981a3818031) = box17503_11_gram1713_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a290529285a943954354a193814381408182a053a891a851a850a8918484a1a981a3818031 box17503_11_gram1713_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a290529285a943954354a193814381408182a053a8 box17503_11_gram1713_run8_eq (box17503_11_gram1713_run16_eq))

def box17503_11_gram1713 : Tree 11 := .close 20 0x809490a290529285a943954354a193814381408182a053a891a851a850a8918484a1a981a3818031
private theorem box17503_11_gram1713_checked : box17503_11_gram1713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1711_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1713_run (by decide +kernel)

def box17503_11_gram1711 : Tree 11 := .split 8 0xa28582a0a28582a0a25151a884a1a081 1 8 (114613570270901) box17503_11_gram1712 box17503_11_gram1713
private theorem box17503_11_gram1711_checked : box17503_11_gram1711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1707_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1711_run box17503_11_gram1711_left_eq box17503_11_gram1711_right_eq box17503_11_gram1712_checked box17503_11_gram1713_checked

def box17503_11_gram1707 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-87089276379344) box17503_11_gram1708 box17503_11_gram1711
private theorem box17503_11_gram1707_checked : box17503_11_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1701_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1707_run box17503_11_gram1707_left_eq box17503_11_gram1707_right_eq box17503_11_gram1708_checked box17503_11_gram1711_checked

def box17503_11_gram1701 : Tree 11 := .split 1 0x8031 1 10 (161947168607978) box17503_11_gram1702 box17503_11_gram1707
private theorem box17503_11_gram1701_checked : box17503_11_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1700_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1701_run box17503_11_gram1701_left_eq box17503_11_gram1701_right_eq box17503_11_gram1702_checked box17503_11_gram1707_checked

private def box17503_11_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1700_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1714_run0 : Option (Grid 11) := box17503_11_gram1714_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1714_run0_eq : (box17503_11_gram1700_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1714_run0 := by decide +kernel

private theorem box17503_11_gram1714_run : box17503_11_gram1700_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1714_run0 :=
  box17503_11_gram1714_run0_eq

private def box17503_11_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1714_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1714_left : Option (Grid 11) := box17503_11_gram1714_leftRows.map Grid.ofRows
private theorem box17503_11_gram1714_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1714_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1714_left := by decide +kernel

private def box17503_11_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1714_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1714_right : Option (Grid 11) := box17503_11_gram1714_rightRows.map Grid.ofRows
private theorem box17503_11_gram1714_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1714_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1714_right := by decide +kernel

private def box17503_11_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1714_left.bind (run row17503Orientation.signs 5 0x938191a451a4a981a031))).map Grid.toRows)
private def box17503_11_gram1715_run0 : Option (Grid 11) := box17503_11_gram1715_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1715_run0_eq : (box17503_11_gram1714_left.bind (run row17503Orientation.signs 5 0x938191a451a4a981a031)) = box17503_11_gram1715_run0 := by decide +kernel

private theorem box17503_11_gram1715_run : box17503_11_gram1714_left.bind (run row17503Orientation.signs 5 0x938191a451a4a981a031) = box17503_11_gram1715_run0 :=
  box17503_11_gram1715_run0_eq

private def box17503_11_gram1715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1715_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1715_left : Option (Grid 11) := box17503_11_gram1715_leftRows.map Grid.ofRows
private theorem box17503_11_gram1715_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1715_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1715_left := by decide +kernel

private def box17503_11_gram1715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1715_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1715_right : Option (Grid 11) := box17503_11_gram1715_rightRows.map Grid.ofRows
private theorem box17503_11_gram1715_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1715_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1715_right := by decide +kernel

private def box17503_11_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1715_left.bind (run row17503Orientation.signs 4 0x903191a891a4a981))).map Grid.toRows)
private def box17503_11_gram1716_run0 : Option (Grid 11) := box17503_11_gram1716_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1716_run0_eq : (box17503_11_gram1715_left.bind (run row17503Orientation.signs 4 0x903191a891a4a981)) = box17503_11_gram1716_run0 := by decide +kernel

private theorem box17503_11_gram1716_run : box17503_11_gram1715_left.bind (run row17503Orientation.signs 4 0x903191a891a4a981) = box17503_11_gram1716_run0 :=
  box17503_11_gram1716_run0_eq

private def box17503_11_gram1716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1716_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1716_left : Option (Grid 11) := box17503_11_gram1716_leftRows.map Grid.ofRows
private theorem box17503_11_gram1716_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1716_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1716_left := by decide +kernel

private def box17503_11_gram1716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1716_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1716_right : Option (Grid 11) := box17503_11_gram1716_rightRows.map Grid.ofRows
private theorem box17503_11_gram1716_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1716_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1716_right := by decide +kernel

private def box17503_11_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1716_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a251215053a851a850a884a1a381a08190818031))).map Grid.toRows)
private def box17503_11_gram1717_run0 : Option (Grid 11) := box17503_11_gram1717_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1717_run0_eq : (box17503_11_gram1716_left.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a251215053a851a850a884a1a381a08190818031)) = box17503_11_gram1717_run0 := by decide +kernel

private def box17503_11_gram1717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1717_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a2512150))).map Grid.toRows)
private def box17503_11_gram1717_run8 : Option (Grid 11) := box17503_11_gram1717_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1717_run8_eq : (box17503_11_gram1717_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a2512150)) = box17503_11_gram1717_run8 := by decide +kernel

private def box17503_11_gram1717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1717_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a285))).map Grid.toRows)
private def box17503_11_gram1717_run16 : Option (Grid 11) := box17503_11_gram1717_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1717_run16_eq : (box17503_11_gram1717_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a285)) = box17503_11_gram1717_run16 := by decide +kernel

private def box17503_11_gram1717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1717_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a14081a94121a0))).map Grid.toRows)
private def box17503_11_gram1717_run24 : Option (Grid 11) := box17503_11_gram1717_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1717_run24_eq : (box17503_11_gram1717_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a14081a94121a0)) = box17503_11_gram1717_run24 := by decide +kernel

private theorem box17503_11_gram1717_run : box17503_11_gram1716_left.bind (run row17503Orientation.signs 31 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a251215053a851a850a884a1a381a08190818031) = box17503_11_gram1717_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a251215053a851a850a884a1a381a08190818031 box17503_11_gram1717_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a2512150 box17503_11_gram1717_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a285 box17503_11_gram1717_run16_eq (box17503_11_gram1717_run24_eq)))

def box17503_11_gram1717 : Tree 11 := .close 31 0x809490a2905292a14081a94121a09180a28591a4905292a182a021a0a28582a0a943954354a193814381a251215053a851a850a884a1a381a08190818031
private theorem box17503_11_gram1717_checked : box17503_11_gram1717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1716_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1717_run (by decide +kernel)

private def box17503_11_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1716_right.bind (run row17503Orientation.signs 8 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a4718387a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_11_gram1718_run0 : Option (Grid 11) := box17503_11_gram1718_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1718_run0_eq : (box17503_11_gram1716_right.bind (run row17503Orientation.signs 8 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a4718387a1a981a38193814381a08190818031)) = box17503_11_gram1718_run0 := by decide +kernel

private def box17503_11_gram1718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1718_run0.bind (run row17503Orientation.signs 8 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a47183))).map Grid.toRows)
private def box17503_11_gram1718_run8 : Option (Grid 11) := box17503_11_gram1718_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1718_run8_eq : (box17503_11_gram1718_run0.bind (run row17503Orientation.signs 8 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a47183)) = box17503_11_gram1718_run8 := by decide +kernel

private def box17503_11_gram1718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1718_run8.bind (run row17503Orientation.signs 8 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a1))).map Grid.toRows)
private def box17503_11_gram1718_run16 : Option (Grid 11) := box17503_11_gram1718_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1718_run16_eq : (box17503_11_gram1718_run8.bind (run row17503Orientation.signs 8 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a1)) = box17503_11_gram1718_run16 := by decide +kernel

private def box17503_11_gram1718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1718_run16.bind (run row17503Orientation.signs 7 0x6194905292a1a2512150519891a4))).map Grid.toRows)
private def box17503_11_gram1718_run24 : Option (Grid 11) := box17503_11_gram1718_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1718_run24_eq : (box17503_11_gram1718_run16.bind (run row17503Orientation.signs 7 0x6194905292a1a2512150519891a4)) = box17503_11_gram1718_run24 := by decide +kernel

private theorem box17503_11_gram1718_run : box17503_11_gram1716_right.bind (run row17503Orientation.signs 31 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a4718387a1a981a38193814381a08190818031) = box17503_11_gram1718_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a4718387a1a981a38193814381a08190818031 box17503_11_gram1718_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a47183 box17503_11_gram1718_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a1 box17503_11_gram1718_run16_eq (box17503_11_gram1718_run24_eq)))

private def box17503_11_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1718_run24 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1718_left : Option (Grid 11) := box17503_11_gram1718_leftRows.map Grid.ofRows
private theorem box17503_11_gram1718_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1718_run24 0 0 1 10 (155709010922258) false = box17503_11_gram1718_left := by decide +kernel

private def box17503_11_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1718_run24 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1718_right : Option (Grid 11) := box17503_11_gram1718_rightRows.map Grid.ofRows
private theorem box17503_11_gram1718_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1718_run24 0 0 1 10 (155709010922258) true = box17503_11_gram1718_right := by decide +kernel

private def box17503_11_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1718_left.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a140a1a3819381a0818671a25142519180))).map Grid.toRows)
private def box17503_11_gram1719_run0 : Option (Grid 11) := box17503_11_gram1719_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1719_run0_eq : (box17503_11_gram1718_left.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a140a1a3819381a0818671a25142519180)) = box17503_11_gram1719_run0 := by decide +kernel

private def box17503_11_gram1719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1719_run0.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a1))).map Grid.toRows)
private def box17503_11_gram1719_run8 : Option (Grid 11) := box17503_11_gram1719_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1719_run8_eq : (box17503_11_gram1719_run0.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a1)) = box17503_11_gram1719_run8 := by decide +kernel

private def box17503_11_gram1719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1719_run8.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a0))).map Grid.toRows)
private def box17503_11_gram1719_run16 : Option (Grid 11) := box17503_11_gram1719_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1719_run16_eq : (box17503_11_gram1719_run8.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a0)) = box17503_11_gram1719_run16 := by decide +kernel

private def box17503_11_gram1719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1719_run16.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a8))).map Grid.toRows)
private def box17503_11_gram1719_run24 : Option (Grid 11) := box17503_11_gram1719_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1719_run24_eq : (box17503_11_gram1719_run16.bind (run row17503Orientation.signs 8 0x90525042953292a13240213032a995a8)) = box17503_11_gram1719_run24 := by decide +kernel

private theorem box17503_11_gram1719_run : box17503_11_gram1718_left.bind (run row17503Orientation.signs 32 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a140a1a3819381a0818671a25142519180) = box17503_11_gram1719_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a140a1a3819381a0818671a25142519180 box17503_11_gram1719_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a1 box17503_11_gram1719_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a0 box17503_11_gram1719_run16_eq (box17503_11_gram1719_run24_eq)))

def box17503_11_gram1719 : Tree 11 := .close 32 0x90525042953292a13240213032a995a84296a2859285a94393814381908182a06480918064a9a943905284a154a192a140a1a3819381a0818671a25142519180
private theorem box17503_11_gram1719_checked : box17503_11_gram1719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1718_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1719_run (by decide +kernel)

private def box17503_11_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1718_right.bind (run row17503Orientation.signs 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a94387a184a140a1a3819381a08142519180))).map Grid.toRows)
private def box17503_11_gram1720_run0 : Option (Grid 11) := box17503_11_gram1720_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1720_run0_eq : (box17503_11_gram1718_right.bind (run row17503Orientation.signs 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a94387a184a140a1a3819381a08142519180)) = box17503_11_gram1720_run0 := by decide +kernel

private def box17503_11_gram1720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1720_run0.bind (run row17503Orientation.signs 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a943))).map Grid.toRows)
private def box17503_11_gram1720_run8 : Option (Grid 11) := box17503_11_gram1720_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1720_run8_eq : (box17503_11_gram1720_run0.bind (run row17503Orientation.signs 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a943)) = box17503_11_gram1720_run8 := by decide +kernel

private def box17503_11_gram1720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1720_run8.bind (run row17503Orientation.signs 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a8))).map Grid.toRows)
private def box17503_11_gram1720_run16 : Option (Grid 11) := box17503_11_gram1720_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1720_run16_eq : (box17503_11_gram1720_run8.bind (run row17503Orientation.signs 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a8)) = box17503_11_gram1720_run16 := by decide +kernel

private def box17503_11_gram1720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1720_run16.bind (run row17503Orientation.signs 8 0x80525042428042508240542042968295))).map Grid.toRows)
private def box17503_11_gram1720_run24 : Option (Grid 11) := box17503_11_gram1720_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1720_run24_eq : (box17503_11_gram1720_run16.bind (run row17503Orientation.signs 8 0x80525042428042508240542042968295)) = box17503_11_gram1720_run24 := by decide +kernel

private theorem box17503_11_gram1720_run : box17503_11_gram1718_right.bind (run row17503Orientation.signs 32 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a94387a184a140a1a3819381a08142519180) = box17503_11_gram1720_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a94387a184a140a1a3819381a08142519180 box17503_11_gram1720_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a943 box17503_11_gram1720_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8052504242804250824054204296829554a392a14381a371a2516480215095a8 box17503_11_gram1720_run16_eq (box17503_11_gram1720_run24_eq)))

def box17503_11_gram1720 : Tree 11 := .close 32 0x8052504242804250824054204296829554a392a14381a371a2516480215095a853a851a850a8519886a791a47183a94387a184a140a1a3819381a08142519180
private theorem box17503_11_gram1720_checked : box17503_11_gram1720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1718_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1720_run (by decide +kernel)

def box17503_11_gram1718 : Tree 11 := .split 31 0x6194905292a1a2512150519891a464a995a8a943938143819543605284a154a1849053a891a851a850a891a4718387a1a981a38193814381a08190818031 1 10 (155709010922258) box17503_11_gram1719 box17503_11_gram1720
private theorem box17503_11_gram1718_checked : box17503_11_gram1718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1716_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1718_run box17503_11_gram1718_left_eq box17503_11_gram1718_right_eq box17503_11_gram1719_checked box17503_11_gram1720_checked

def box17503_11_gram1716 : Tree 11 := .split 4 0x903191a891a4a981 1 8 (138831440114157) box17503_11_gram1717 box17503_11_gram1718
private theorem box17503_11_gram1716_checked : box17503_11_gram1716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1715_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1716_run box17503_11_gram1716_left_eq box17503_11_gram1716_right_eq box17503_11_gram1717_checked box17503_11_gram1718_checked

private def box17503_11_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1715_right.bind (run row17503Orientation.signs 3 0x9031a25151a8))).map Grid.toRows)
private def box17503_11_gram1721_run0 : Option (Grid 11) := box17503_11_gram1721_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1721_run0_eq : (box17503_11_gram1715_right.bind (run row17503Orientation.signs 3 0x9031a25151a8)) = box17503_11_gram1721_run0 := by decide +kernel

private theorem box17503_11_gram1721_run : box17503_11_gram1715_right.bind (run row17503Orientation.signs 3 0x9031a25151a8) = box17503_11_gram1721_run0 :=
  box17503_11_gram1721_run0_eq

private def box17503_11_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1721_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1721_left : Option (Grid 11) := box17503_11_gram1721_leftRows.map Grid.ofRows
private theorem box17503_11_gram1721_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1721_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1721_left := by decide +kernel

private def box17503_11_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1721_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1721_right : Option (Grid 11) := box17503_11_gram1721_rightRows.map Grid.ofRows
private theorem box17503_11_gram1721_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1721_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1721_right := by decide +kernel

private def box17503_11_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1721_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1722_run0 : Option (Grid 11) := box17503_11_gram1722_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1722_run0_eq : (box17503_11_gram1721_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031)) = box17503_11_gram1722_run0 := by decide +kernel

private def box17503_11_gram1722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1722_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a8))).map Grid.toRows)
private def box17503_11_gram1722_run8 : Option (Grid 11) := box17503_11_gram1722_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1722_run8_eq : (box17503_11_gram1722_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a8)) = box17503_11_gram1722_run8 := by decide +kernel

private def box17503_11_gram1722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1722_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8))).map Grid.toRows)
private def box17503_11_gram1722_run16 : Option (Grid 11) := box17503_11_gram1722_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1722_run16_eq : (box17503_11_gram1722_run8.bind (run row17503Orientation.signs 7 0x809490a29052a285928582a095a8)) = box17503_11_gram1722_run16 := by decide +kernel

private theorem box17503_11_gram1722_run : box17503_11_gram1721_left.bind (run row17503Orientation.signs 23 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031) = box17503_11_gram1722_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031 box17503_11_gram1722_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a8 box17503_11_gram1722_run8_eq (box17503_11_gram1722_run16_eq))

def box17503_11_gram1722 : Tree 11 := .close 23 0x809490a29052a285928582a095a8a285a943954354a19381438182a053a851a850a884a140a1a981a381a0818031
private theorem box17503_11_gram1722_checked : box17503_11_gram1722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1721_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1722_run (by decide +kernel)

private def box17503_11_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1721_right.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1723_run0 : Option (Grid 11) := box17503_11_gram1723_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1723_run0_eq : (box17503_11_gram1721_right.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a190a1a981a381a0818031)) = box17503_11_gram1723_run0 := by decide +kernel

private def box17503_11_gram1723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1723_run0.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a8))).map Grid.toRows)
private def box17503_11_gram1723_run8 : Option (Grid 11) := box17503_11_gram1723_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1723_run8_eq : (box17503_11_gram1723_run0.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a8)) = box17503_11_gram1723_run8 := by decide +kernel

private def box17503_11_gram1723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1723_run8.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285))).map Grid.toRows)
private def box17503_11_gram1723_run16 : Option (Grid 11) := box17503_11_gram1723_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1723_run16_eq : (box17503_11_gram1723_run8.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285)) = box17503_11_gram1723_run16 := by decide +kernel

private def box17503_11_gram1723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1723_run16.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8))).map Grid.toRows)
private def box17503_11_gram1723_run24 : Option (Grid 11) := box17503_11_gram1723_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1723_run24_eq : (box17503_11_gram1723_run16.bind (run row17503Orientation.signs 8 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8)) = box17503_11_gram1723_run24 := by decide +kernel

private def box17503_11_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1723_run24.bind (run row17503Orientation.signs 7 0xa932a291a9212130321032a921a9))).map Grid.toRows)
private def box17503_11_gram1723_run32 : Option (Grid 11) := box17503_11_gram1723_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1723_run32_eq : (box17503_11_gram1723_run24.bind (run row17503Orientation.signs 7 0xa932a291a9212130321032a921a9)) = box17503_11_gram1723_run32 := by decide +kernel

private theorem box17503_11_gram1723_run : box17503_11_gram1721_right.bind (run row17503Orientation.signs 39 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a190a1a981a381a0818031) = box17503_11_gram1723_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a190a1a981a381a0818031 box17503_11_gram1723_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a8 box17503_11_gram1723_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285 box17503_11_gram1723_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8 box17503_11_gram1723_run24_eq (box17503_11_gram1723_run32_eq))))

def box17503_11_gram1723 : Tree 11 := .close 39 0xa932a291a9212130321032a921a993a891a4a94191809052908121a095a8a285928591a4a94382a095a893a8a285a943954354a19381438182a053a891a850a891a484a190a1a981a381a0818031
private theorem box17503_11_gram1723_checked : box17503_11_gram1723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1721_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1723_run (by decide +kernel)

def box17503_11_gram1721 : Tree 11 := .split 3 0x9031a25151a8 1 8 (138831440114157) box17503_11_gram1722 box17503_11_gram1723
private theorem box17503_11_gram1721_checked : box17503_11_gram1721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1715_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1721_run box17503_11_gram1721_left_eq box17503_11_gram1721_right_eq box17503_11_gram1722_checked box17503_11_gram1723_checked

def box17503_11_gram1715 : Tree 11 := .split 5 0x938191a451a4a981a031 8 10 (-87089276379344) box17503_11_gram1716 box17503_11_gram1721
private theorem box17503_11_gram1715_checked : box17503_11_gram1715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1714_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1715_run box17503_11_gram1715_left_eq box17503_11_gram1715_right_eq box17503_11_gram1716_checked box17503_11_gram1721_checked

private def box17503_11_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1714_right.bind (run row17503Orientation.signs 8 0x504354a1903153a891a451a4a98193814381a37191a851a891a4718387a184a140a1a981a031))).map Grid.toRows)
private def box17503_11_gram1724_run0 : Option (Grid 11) := box17503_11_gram1724_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1724_run0_eq : (box17503_11_gram1714_right.bind (run row17503Orientation.signs 8 0x504354a1903153a891a451a4a98193814381a37191a851a891a4718387a184a140a1a981a031)) = box17503_11_gram1724_run0 := by decide +kernel

private def box17503_11_gram1724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1724_run0.bind (run row17503Orientation.signs 8 0x504354a1903153a891a451a4a98193814381a37191a8))).map Grid.toRows)
private def box17503_11_gram1724_run8 : Option (Grid 11) := box17503_11_gram1724_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1724_run8_eq : (box17503_11_gram1724_run0.bind (run row17503Orientation.signs 8 0x504354a1903153a891a451a4a98193814381a37191a8)) = box17503_11_gram1724_run8 := by decide +kernel

private def box17503_11_gram1724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1724_run8.bind (run row17503Orientation.signs 3 0x504354a19031))).map Grid.toRows)
private def box17503_11_gram1724_run16 : Option (Grid 11) := box17503_11_gram1724_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1724_run16_eq : (box17503_11_gram1724_run8.bind (run row17503Orientation.signs 3 0x504354a19031)) = box17503_11_gram1724_run16 := by decide +kernel

private theorem box17503_11_gram1724_run : box17503_11_gram1714_right.bind (run row17503Orientation.signs 19 0x504354a1903153a891a451a4a98193814381a37191a851a891a4718387a184a140a1a981a031) = box17503_11_gram1724_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x504354a1903153a891a451a4a98193814381a37191a851a891a4718387a184a140a1a981a031 box17503_11_gram1724_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x504354a1903153a891a451a4a98193814381a37191a8 box17503_11_gram1724_run8_eq (box17503_11_gram1724_run16_eq))

private def box17503_11_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1724_run16 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1724_left : Option (Grid 11) := box17503_11_gram1724_leftRows.map Grid.ofRows
private theorem box17503_11_gram1724_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1724_run16 0 0 8 10 (-87089276379344) false = box17503_11_gram1724_left := by decide +kernel

private def box17503_11_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1724_run16 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1724_right : Option (Grid 11) := box17503_11_gram1724_rightRows.map Grid.ofRows
private theorem box17503_11_gram1724_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1724_run16 0 0 8 10 (-87089276379344) true = box17503_11_gram1724_right := by decide +kernel

private def box17503_11_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1724_left.bind (run row17503Orientation.signs 8 0x95a8849153a891a495a36052a371a94153a891a850a891a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_11_gram1725_run0 : Option (Grid 11) := box17503_11_gram1725_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1725_run0_eq : (box17503_11_gram1724_left.bind (run row17503Orientation.signs 8 0x95a8849153a891a495a36052a371a94153a891a850a891a4718387a184a140a1a981a081)) = box17503_11_gram1725_run0 := by decide +kernel

private def box17503_11_gram1725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1725_run0.bind (run row17503Orientation.signs 8 0x95a8849153a891a495a36052a371a94153a891a8))).map Grid.toRows)
private def box17503_11_gram1725_run8 : Option (Grid 11) := box17503_11_gram1725_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1725_run8_eq : (box17503_11_gram1725_run0.bind (run row17503Orientation.signs 8 0x95a8849153a891a495a36052a371a94153a891a8)) = box17503_11_gram1725_run8 := by decide +kernel

private def box17503_11_gram1725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1725_run8.bind (run row17503Orientation.signs 2 0x95a88491))).map Grid.toRows)
private def box17503_11_gram1725_run16 : Option (Grid 11) := box17503_11_gram1725_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1725_run16_eq : (box17503_11_gram1725_run8.bind (run row17503Orientation.signs 2 0x95a88491)) = box17503_11_gram1725_run16 := by decide +kernel

private theorem box17503_11_gram1725_run : box17503_11_gram1724_left.bind (run row17503Orientation.signs 18 0x95a8849153a891a495a36052a371a94153a891a850a891a4718387a184a140a1a981a081) = box17503_11_gram1725_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x95a8849153a891a495a36052a371a94153a891a850a891a4718387a184a140a1a981a081 box17503_11_gram1725_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x95a8849153a891a495a36052a371a94153a891a8 box17503_11_gram1725_run8_eq (box17503_11_gram1725_run16_eq))

private def box17503_11_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1725_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1725_left : Option (Grid 11) := box17503_11_gram1725_leftRows.map Grid.ofRows
private theorem box17503_11_gram1725_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1725_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1725_left := by decide +kernel

private def box17503_11_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1725_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1725_right : Option (Grid 11) := box17503_11_gram1725_rightRows.map Grid.ofRows
private theorem box17503_11_gram1725_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1725_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1725_right := by decide +kernel

private def box17503_11_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1725_left.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3a94384a140a1978193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1726_run0 : Option (Grid 11) := box17503_11_gram1726_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1726_run0_eq : (box17503_11_gram1725_left.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3a94384a140a1978193814381a0818031)) = box17503_11_gram1726_run0 := by decide +kernel

private def box17503_11_gram1726_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1726_run0.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3))).map Grid.toRows)
private def box17503_11_gram1726_run8 : Option (Grid 11) := box17503_11_gram1726_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1726_run8_eq : (box17503_11_gram1726_run0.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3)) = box17503_11_gram1726_run8 := by decide +kernel

private def box17503_11_gram1726_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1726_run8.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a2514251))).map Grid.toRows)
private def box17503_11_gram1726_run16 : Option (Grid 11) := box17503_11_gram1726_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1726_run16_eq : (box17503_11_gram1726_run8.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a2514251)) = box17503_11_gram1726_run16 := by decide +kernel

private def box17503_11_gram1726_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1726_run16.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a4))).map Grid.toRows)
private def box17503_11_gram1726_run24 : Option (Grid 11) := box17503_11_gram1726_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1726_run24_eq : (box17503_11_gram1726_run16.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943924393819271648042503210429691a4)) = box17503_11_gram1726_run24 := by decide +kernel

private def box17503_11_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1726_run24.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943))).map Grid.toRows)
private def box17503_11_gram1726_run32 : Option (Grid 11) := box17503_11_gram1726_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1726_run32_eq : (box17503_11_gram1726_run24.bind (run row17503Orientation.signs 8 0x9085504390524052504295a84296a943)) = box17503_11_gram1726_run32 := by decide +kernel

private theorem box17503_11_gram1726_run : box17503_11_gram1725_left.bind (run row17503Orientation.signs 40 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3a94384a140a1978193814381a0818031) = box17503_11_gram1726_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3a94384a140a1978193814381a0818031 box17503_11_gram1726_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3 box17503_11_gram1726_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a2514251 box17503_11_gram1726_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9085504390524052504295a84296a943924393819271648042503210429691a4 box17503_11_gram1726_run24_eq (box17503_11_gram1726_run32_eq))))

def box17503_11_gram1726 : Tree 11 := .close 40 0x9085504390524052504295a84296a943924393819271648042503210429691a454a3a943605292a143814081a25142516480215051a850a8519886a791a454a3a94384a140a1978193814381a0818031
private theorem box17503_11_gram1726_checked : box17503_11_gram1726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1725_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1726_run (by decide +kernel)

private def box17503_11_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1725_right.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1727_run0 : Option (Grid 11) := box17503_11_gram1727_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1727_run0_eq : (box17503_11_gram1725_right.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031)) = box17503_11_gram1727_run0 := by decide +kernel

private def box17503_11_gram1727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1727_run0.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a1))).map Grid.toRows)
private def box17503_11_gram1727_run8 : Option (Grid 11) := box17503_11_gram1727_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1727_run8_eq : (box17503_11_gram1727_run0.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a1)) = box17503_11_gram1727_run8 := by decide +kernel

private def box17503_11_gram1727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1727_run8.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a8))).map Grid.toRows)
private def box17503_11_gram1727_run16 : Option (Grid 11) := box17503_11_gram1727_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1727_run16_eq : (box17503_11_gram1727_run8.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a8)) = box17503_11_gram1727_run16 := by decide +kernel

private def box17503_11_gram1727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1727_run16.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a943849193814381))).map Grid.toRows)
private def box17503_11_gram1727_run24 : Option (Grid 11) := box17503_11_gram1727_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1727_run24_eq : (box17503_11_gram1727_run16.bind (run row17503Orientation.signs 8 0xa098a085a943905250429381438195a8429691a454a3a943849193814381)) = box17503_11_gram1727_run24 := by decide +kernel

private def box17503_11_gram1727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1727_run24.bind (run row17503Orientation.signs 7 0xa098a085a9439052504293814381))).map Grid.toRows)
private def box17503_11_gram1727_run32 : Option (Grid 11) := box17503_11_gram1727_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1727_run32_eq : (box17503_11_gram1727_run24.bind (run row17503Orientation.signs 7 0xa098a085a9439052504293814381)) = box17503_11_gram1727_run32 := by decide +kernel

private theorem box17503_11_gram1727_run : box17503_11_gram1725_right.bind (run row17503Orientation.signs 39 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031) = box17503_11_gram1727_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031 box17503_11_gram1727_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a1 box17503_11_gram1727_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a8 box17503_11_gram1727_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa098a085a943905250429381438195a8429691a454a3a943849193814381 box17503_11_gram1727_run24_eq (box17503_11_gram1727_run32_eq))))

def box17503_11_gram1727 : Tree 11 := .close 39 0xa098a085a943905250429381438195a8429691a454a3a9438491938143819271425192316480215053a891a851a850a886a791a451a454a37183a94387a184a184919781a38193814381a0818031
private theorem box17503_11_gram1727_checked : box17503_11_gram1727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1725_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1727_run (by decide +kernel)

def box17503_11_gram1725 : Tree 11 := .split 18 0x95a8849153a891a495a36052a371a94153a891a850a891a4718387a184a140a1a981a081 1 8 (138831440114157) box17503_11_gram1726 box17503_11_gram1727
private theorem box17503_11_gram1725_checked : box17503_11_gram1725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1724_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1725_run box17503_11_gram1725_left_eq box17503_11_gram1725_right_eq box17503_11_gram1726_checked box17503_11_gram1727_checked

private def box17503_11_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1724_right.bind (run row17503Orientation.signs 7 0x849091a49081a94191a4a94191a8))).map Grid.toRows)
private def box17503_11_gram1728_run0 : Option (Grid 11) := box17503_11_gram1728_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1728_run0_eq : (box17503_11_gram1724_right.bind (run row17503Orientation.signs 7 0x849091a49081a94191a4a94191a8)) = box17503_11_gram1728_run0 := by decide +kernel

private theorem box17503_11_gram1728_run : box17503_11_gram1724_right.bind (run row17503Orientation.signs 7 0x849091a49081a94191a4a94191a8) = box17503_11_gram1728_run0 :=
  box17503_11_gram1728_run0_eq

private def box17503_11_gram1728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1728_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1728_left : Option (Grid 11) := box17503_11_gram1728_leftRows.map Grid.ofRows
private theorem box17503_11_gram1728_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1728_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1728_left := by decide +kernel

private def box17503_11_gram1728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1728_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1728_right : Option (Grid 11) := box17503_11_gram1728_rightRows.map Grid.ofRows
private theorem box17503_11_gram1728_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1728_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1728_right := by decide +kernel

private def box17503_11_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1728_left.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a891a4a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1729_run0 : Option (Grid 11) := box17503_11_gram1729_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1729_run0_eq : (box17503_11_gram1728_left.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a891a4a94384a1a38193814381a0818031)) = box17503_11_gram1729_run0 := by decide +kernel

private def box17503_11_gram1729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1729_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a8))).map Grid.toRows)
private def box17503_11_gram1729_run8 : Option (Grid 11) := box17503_11_gram1729_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1729_run8_eq : (box17503_11_gram1729_run0.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a8)) = box17503_11_gram1729_run8 := by decide +kernel

private def box17503_11_gram1729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1729_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943))).map Grid.toRows)
private def box17503_11_gram1729_run16 : Option (Grid 11) := box17503_11_gram1729_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1729_run16_eq : (box17503_11_gram1729_run8.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943)) = box17503_11_gram1729_run16 := by decide +kernel

private def box17503_11_gram1729_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1729_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4))).map Grid.toRows)
private def box17503_11_gram1729_run24 : Option (Grid 11) := box17503_11_gram1729_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1729_run24_eq : (box17503_11_gram1729_run16.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4)) = box17503_11_gram1729_run24 := by decide +kernel

private def box17503_11_gram1729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1729_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a285))).map Grid.toRows)
private def box17503_11_gram1729_run32 : Option (Grid 11) := box17503_11_gram1729_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1729_run32_eq : (box17503_11_gram1729_run24.bind (run row17503Orientation.signs 8 0x809490a290524081a94191809520a285)) = box17503_11_gram1729_run32 := by decide +kernel

private theorem box17503_11_gram1729_run : box17503_11_gram1728_left.bind (run row17503Orientation.signs 40 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a891a4a94384a1a38193814381a0818031) = box17503_11_gram1729_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a891a4a94384a1a38193814381a0818031 box17503_11_gram1729_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a8 box17503_11_gram1729_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943 box17503_11_gram1729_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4 box17503_11_gram1729_run24_eq (box17503_11_gram1729_run32_eq))))

def box17503_11_gram1729 : Tree 11 := .close 40 0x809490a290524081a94191809520a28592859052908182a09180a285928591a4a943905292a182a095a893a891a4a943954354a193814381a251215051a850a891a4a94384a1a38193814381a0818031
private theorem box17503_11_gram1729_checked : box17503_11_gram1729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1728_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1729_run (by decide +kernel)

private def box17503_11_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1728_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1730_run0 : Option (Grid 11) := box17503_11_gram1730_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run0_eq : (box17503_11_gram1728_right.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a94387a184a140a1a38193814381a0818031)) = box17503_11_gram1730_run0 := by decide +kernel

private def box17503_11_gram1730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a943))).map Grid.toRows)
private def box17503_11_gram1730_run8 : Option (Grid 11) := box17503_11_gram1730_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run8_eq : (box17503_11_gram1730_run0.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a943)) = box17503_11_gram1730_run8 := by decide +kernel

private def box17503_11_gram1730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1730_run16 : Option (Grid 11) := box17503_11_gram1730_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run16_eq : (box17503_11_gram1730_run8.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a8)) = box17503_11_gram1730_run16 := by decide +kernel

private def box17503_11_gram1730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a18491))).map Grid.toRows)
private def box17503_11_gram1730_run24 : Option (Grid 11) := box17503_11_gram1730_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run24_eq : (box17503_11_gram1730_run16.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a18491)) = box17503_11_gram1730_run24 := by decide +kernel

private def box17503_11_gram1730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run24.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a251648021503210))).map Grid.toRows)
private def box17503_11_gram1730_run32 : Option (Grid 11) := box17503_11_gram1730_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run32_eq : (box17503_11_gram1730_run24.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a251648021503210)) = box17503_11_gram1730_run32 := by decide +kernel

private def box17503_11_gram1730_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run32.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a943))).map Grid.toRows)
private def box17503_11_gram1730_run40 : Option (Grid 11) := box17503_11_gram1730_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run40_eq : (box17503_11_gram1730_run32.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a943)) = box17503_11_gram1730_run40 := by decide +kernel

private def box17503_11_gram1730_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run40.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a8))).map Grid.toRows)
private def box17503_11_gram1730_run48 : Option (Grid 11) := box17503_11_gram1730_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run48_eq : (box17503_11_gram1730_run40.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a8)) = box17503_11_gram1730_run48 := by decide +kernel

private def box17503_11_gram1730_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run48.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a84296))).map Grid.toRows)
private def box17503_11_gram1730_run56 : Option (Grid 11) := box17503_11_gram1730_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run56_eq : (box17503_11_gram1730_run48.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a84296)) = box17503_11_gram1730_run56 := by decide +kernel

private def box17503_11_gram1730_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1730_run56.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253))).map Grid.toRows)
private def box17503_11_gram1730_run64 : Option (Grid 11) := box17503_11_gram1730_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1730_run64_eq : (box17503_11_gram1730_run56.bind (run row17503Orientation.signs 8 0x321032a9a28521a482a3a2934293a253)) = box17503_11_gram1730_run64 := by decide +kernel

private theorem box17503_11_gram1730_run : box17503_11_gram1728_right.bind (run row17503Orientation.signs 72 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a94387a184a140a1a38193814381a0818031) = box17503_11_gram1730_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a94387a184a140a1a38193814381a0818031 box17503_11_gram1730_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a943 box17503_11_gram1730_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a8 box17503_11_gram1730_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a18491 box17503_11_gram1730_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a251648021503210 box17503_11_gram1730_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a943 box17503_11_gram1730_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a8 box17503_11_gram1730_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a84296 box17503_11_gram1730_run56_eq (box17503_11_gram1730_run64_eq))))))))

def box17503_11_gram1730 : Tree 11 := .close 72 0x321032a9a28521a482a3a2934293a2539253a943924342513240213093a842963295a9439243927142516480321095a893a886a7a6974296608454a392a3a9439781938143814081a25164802150321053a891a451a454a3a943605284a1849193814381a371215053a891a851a850a886a791a451a495a384a354a37183a94387a184a140a1a38193814381a0818031
private theorem box17503_11_gram1730_checked : box17503_11_gram1730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1728_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1730_run (by decide +kernel)

def box17503_11_gram1728 : Tree 11 := .split 7 0x849091a49081a94191a4a94191a8 1 8 (138831440114157) box17503_11_gram1729 box17503_11_gram1730
private theorem box17503_11_gram1728_checked : box17503_11_gram1728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1724_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1728_run box17503_11_gram1728_left_eq box17503_11_gram1728_right_eq box17503_11_gram1729_checked box17503_11_gram1730_checked

def box17503_11_gram1724 : Tree 11 := .split 19 0x504354a1903153a891a451a4a98193814381a37191a851a891a4718387a184a140a1a981a031 8 10 (-87089276379344) box17503_11_gram1725 box17503_11_gram1728
private theorem box17503_11_gram1724_checked : box17503_11_gram1724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1714_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1724_run box17503_11_gram1724_left_eq box17503_11_gram1724_right_eq box17503_11_gram1725_checked box17503_11_gram1728_checked

def box17503_11_gram1714 : Tree 11 := .split 1 0x8031 1 10 (161947168607978) box17503_11_gram1715 box17503_11_gram1724
private theorem box17503_11_gram1714_checked : box17503_11_gram1714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1700_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1714_run box17503_11_gram1714_left_eq box17503_11_gram1714_right_eq box17503_11_gram1715_checked box17503_11_gram1724_checked

def box17503_11_gram1700 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1701 box17503_11_gram1714
theorem box17503_11_gram1700_checked : box17503_11_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1699_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1700_run box17503_11_gram1700_left_eq box17503_11_gram1700_right_eq box17503_11_gram1701_checked box17503_11_gram1714_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
