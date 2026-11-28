module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1988_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1989_run0 : Option (Grid 11) := box17503_13_gram1989_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1989_run0_eq : (box17503_13_gram1988_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1989_run0 := by decide +kernel

private theorem box17503_13_gram1989_run : box17503_13_gram1988_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1989_run0 :=
  box17503_13_gram1989_run0_eq

private def box17503_13_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1989_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram1989_left : Option (Grid 11) := box17503_13_gram1989_leftRows.map Grid.ofRows
private theorem box17503_13_gram1989_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1989_run0 0 0 1 10 (163102426405524) false = box17503_13_gram1989_left := by decide +kernel

private def box17503_13_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1989_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram1989_right : Option (Grid 11) := box17503_13_gram1989_rightRows.map Grid.ofRows
private theorem box17503_13_gram1989_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1989_run0 0 0 1 10 (163102426405524) true = box17503_13_gram1989_right := by decide +kernel

private def box17503_13_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1989_left.bind (run row17503Orientation.signs 4 0x91a451a4a081a031))).map Grid.toRows)
private def box17503_13_gram1990_run0 : Option (Grid 11) := box17503_13_gram1990_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1990_run0_eq : (box17503_13_gram1989_left.bind (run row17503Orientation.signs 4 0x91a451a4a081a031)) = box17503_13_gram1990_run0 := by decide +kernel

private theorem box17503_13_gram1990_run : box17503_13_gram1989_left.bind (run row17503Orientation.signs 4 0x91a451a4a081a031) = box17503_13_gram1990_run0 :=
  box17503_13_gram1990_run0_eq

private def box17503_13_gram1990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1990_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1990_left : Option (Grid 11) := box17503_13_gram1990_leftRows.map Grid.ofRows
private theorem box17503_13_gram1990_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1990_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1990_left := by decide +kernel

private def box17503_13_gram1990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1990_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1990_right : Option (Grid 11) := box17503_13_gram1990_rightRows.map Grid.ofRows
private theorem box17503_13_gram1990_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1990_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1990_right := by decide +kernel

private def box17503_13_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1990_left.bind (run row17503Orientation.signs 8 0xa285904182a0a28591a482a0a28582a054a14081a25153a851a882a584a1a981a381))).map Grid.toRows)
private def box17503_13_gram1991_run0 : Option (Grid 11) := box17503_13_gram1991_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1991_run0_eq : (box17503_13_gram1990_left.bind (run row17503Orientation.signs 8 0xa285904182a0a28591a482a0a28582a054a14081a25153a851a882a584a1a981a381)) = box17503_13_gram1991_run0 := by decide +kernel

private def box17503_13_gram1991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1991_run0.bind (run row17503Orientation.signs 8 0xa285904182a0a28591a482a0a28582a054a1))).map Grid.toRows)
private def box17503_13_gram1991_run8 : Option (Grid 11) := box17503_13_gram1991_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1991_run8_eq : (box17503_13_gram1991_run0.bind (run row17503Orientation.signs 8 0xa285904182a0a28591a482a0a28582a054a1)) = box17503_13_gram1991_run8 := by decide +kernel

private def box17503_13_gram1991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1991_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram1991_run16 : Option (Grid 11) := box17503_13_gram1991_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1991_run16_eq : (box17503_13_gram1991_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram1991_run16 := by decide +kernel

private theorem box17503_13_gram1991_run : box17503_13_gram1990_left.bind (run row17503Orientation.signs 17 0xa285904182a0a28591a482a0a28582a054a14081a25153a851a882a584a1a981a381) = box17503_13_gram1991_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa285904182a0a28591a482a0a28582a054a14081a25153a851a882a584a1a981a381 box17503_13_gram1991_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa285904182a0a28591a482a0a28582a054a1 box17503_13_gram1991_run8_eq (box17503_13_gram1991_run16_eq))

private def box17503_13_gram1991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1991_run16 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1991_left : Option (Grid 11) := box17503_13_gram1991_leftRows.map Grid.ofRows
private theorem box17503_13_gram1991_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1991_run16 0 0 1 8 (116080718971593) false = box17503_13_gram1991_left := by decide +kernel

private def box17503_13_gram1991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1991_run16 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1991_right : Option (Grid 11) := box17503_13_gram1991_rightRows.map Grid.ofRows
private theorem box17503_13_gram1991_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1991_run16 0 0 1 8 (116080718971593) true = box17503_13_gram1991_right := by decide +kernel

private def box17503_13_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1991_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a8918484a1a081908140818031))).map Grid.toRows)
private def box17503_13_gram1992_run0 : Option (Grid 11) := box17503_13_gram1992_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1992_run0_eq : (box17503_13_gram1991_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0958050a8918484a1a081908140818031)) = box17503_13_gram1992_run0 := by decide +kernel

private def box17503_13_gram1992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1992_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0))).map Grid.toRows)
private def box17503_13_gram1992_run8 : Option (Grid 11) := box17503_13_gram1992_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1992_run8_eq : (box17503_13_gram1992_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a1a9819081408184a082a021a0)) = box17503_13_gram1992_run8 := by decide +kernel

private def box17503_13_gram1992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1992_run8.bind (run row17503Orientation.signs 3 0xa940a920a285))).map Grid.toRows)
private def box17503_13_gram1992_run16 : Option (Grid 11) := box17503_13_gram1992_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1992_run16_eq : (box17503_13_gram1992_run8.bind (run row17503Orientation.signs 3 0xa940a920a285)) = box17503_13_gram1992_run16 := by decide +kernel

private theorem box17503_13_gram1992_run : box17503_13_gram1991_left.bind (run row17503Orientation.signs 19 0xa940a920a285905292a1a9819081408184a082a021a0958050a8918484a1a081908140818031) = box17503_13_gram1992_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa940a920a285905292a1a9819081408184a082a021a0958050a8918484a1a081908140818031 box17503_13_gram1992_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa940a920a285905292a1a9819081408184a082a021a0 box17503_13_gram1992_run8_eq (box17503_13_gram1992_run16_eq))

def box17503_13_gram1992 : Tree 11 := .close 19 0xa940a920a285905292a1a9819081408184a082a021a0958050a8918484a1a081908140818031
private theorem box17503_13_gram1992_checked : box17503_13_gram1992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1991_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1992_run (by decide +kernel)

private def box17503_13_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1991_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4a9439543a981a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram1993_run0 : Option (Grid 11) := box17503_13_gram1993_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1993_run0_eq : (box17503_13_gram1991_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4a9439543a981a38193814381a0818031)) = box17503_13_gram1993_run0 := by decide +kernel

private def box17503_13_gram1993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1993_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4))).map Grid.toRows)
private def box17503_13_gram1993_run8 : Option (Grid 11) := box17503_13_gram1993_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1993_run8_eq : (box17503_13_gram1993_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4)) = box17503_13_gram1993_run8 := by decide +kernel

private def box17503_13_gram1993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1993_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285))).map Grid.toRows)
private def box17503_13_gram1993_run16 : Option (Grid 11) := box17503_13_gram1993_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1993_run16_eq : (box17503_13_gram1993_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a9419180a920a285)) = box17503_13_gram1993_run16 := by decide +kernel

private def box17503_13_gram1993_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1993_run16.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_13_gram1993_run24 : Option (Grid 11) := box17503_13_gram1993_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1993_run24_eq : (box17503_13_gram1993_run16.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_13_gram1993_run24 := by decide +kernel

private theorem box17503_13_gram1993_run : box17503_13_gram1991_right.bind (run row17503Orientation.signs 25 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4a9439543a981a38193814381a0818031) = box17503_13_gram1993_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4a9439543a981a38193814381a0818031 box17503_13_gram1993_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4 box17503_13_gram1993_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a092905292a19081a9419180a920a285 box17503_13_gram1993_run16_eq (box17503_13_gram1993_run24_eq)))

def box17503_13_gram1993 : Tree 11 := .close 25 0x90a2a092905292a19081a9419180a920a285905292a1908182a021a091a850a891a4a9439543a981a38193814381a0818031
private theorem box17503_13_gram1993_checked : box17503_13_gram1993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1991_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1993_run (by decide +kernel)

def box17503_13_gram1991 : Tree 11 := .split 17 0xa285904182a0a28591a482a0a28582a054a14081a25153a851a882a584a1a981a381 1 8 (116080718971593) box17503_13_gram1992 box17503_13_gram1993
private theorem box17503_13_gram1991_checked : box17503_13_gram1991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1990_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1991_run box17503_13_gram1991_left_eq box17503_13_gram1991_right_eq box17503_13_gram1992_checked box17503_13_gram1993_checked

private def box17503_13_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1990_right.bind (run row17503Orientation.signs 8 0xa28582a0a28584a082a0a28582a054a1a251904153a851a840a1a381a081))).map Grid.toRows)
private def box17503_13_gram1994_run0 : Option (Grid 11) := box17503_13_gram1994_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1994_run0_eq : (box17503_13_gram1990_right.bind (run row17503Orientation.signs 8 0xa28582a0a28584a082a0a28582a054a1a251904153a851a840a1a381a081)) = box17503_13_gram1994_run0 := by decide +kernel

private def box17503_13_gram1994_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1994_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28584a082a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1994_run8 : Option (Grid 11) := box17503_13_gram1994_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1994_run8_eq : (box17503_13_gram1994_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28584a082a0a28582a0)) = box17503_13_gram1994_run8 := by decide +kernel

private theorem box17503_13_gram1994_run : box17503_13_gram1990_right.bind (run row17503Orientation.signs 15 0xa28582a0a28584a082a0a28582a054a1a251904153a851a840a1a381a081) = box17503_13_gram1994_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28584a082a0a28582a054a1a251904153a851a840a1a381a081 box17503_13_gram1994_run0_eq (box17503_13_gram1994_run8_eq)

private def box17503_13_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1994_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1994_left : Option (Grid 11) := box17503_13_gram1994_leftRows.map Grid.ofRows
private theorem box17503_13_gram1994_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1994_run8 0 0 1 8 (116080718971593) false = box17503_13_gram1994_left := by decide +kernel

private def box17503_13_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1994_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1994_right : Option (Grid 11) := box17503_13_gram1994_rightRows.map Grid.ofRows
private theorem box17503_13_gram1994_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1994_run8 0 0 1 8 (116080718971593) true = box17503_13_gram1994_right := by decide +kernel

private def box17503_13_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1994_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0958050a89184908484a1a081))).map Grid.toRows)
private def box17503_13_gram1995_run0 : Option (Grid 11) := box17503_13_gram1995_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1995_run0_eq : (box17503_13_gram1994_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0958050a89184908484a1a081)) = box17503_13_gram1995_run0 := by decide +kernel

private def box17503_13_gram1995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1995_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_13_gram1995_run8 : Option (Grid 11) := box17503_13_gram1995_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1995_run8_eq : (box17503_13_gram1995_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_13_gram1995_run8 := by decide +kernel

private theorem box17503_13_gram1995_run : box17503_13_gram1994_left.bind (run row17503Orientation.signs 12 0x809490a2905292a1a98121a0958050a89184908484a1a081) = box17503_13_gram1995_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a98121a0958050a89184908484a1a081 box17503_13_gram1995_run0_eq (box17503_13_gram1995_run8_eq)

def box17503_13_gram1995 : Tree 11 := .close 12 0x809490a2905292a1a98121a0958050a89184908484a1a081
private theorem box17503_13_gram1995_checked : box17503_13_gram1995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1994_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1995_run (by decide +kernel)

private def box17503_13_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1994_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a891849084954384a193814381a0818031))).map Grid.toRows)
private def box17503_13_gram1996_run0 : Option (Grid 11) := box17503_13_gram1996_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1996_run0_eq : (box17503_13_gram1994_right.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a891849084954384a193814381a0818031)) = box17503_13_gram1996_run0 := by decide +kernel

private def box17503_13_gram1996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1996_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a8))).map Grid.toRows)
private def box17503_13_gram1996_run8 : Option (Grid 11) := box17503_13_gram1996_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1996_run8_eq : (box17503_13_gram1996_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a8)) = box17503_13_gram1996_run8 := by decide +kernel

private def box17503_13_gram1996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1996_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28595439052))).map Grid.toRows)
private def box17503_13_gram1996_run16 : Option (Grid 11) := box17503_13_gram1996_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1996_run16_eq : (box17503_13_gram1996_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a9419180a920a28595439052)) = box17503_13_gram1996_run16 := by decide +kernel

private def box17503_13_gram1996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1996_run16.bind (run row17503Orientation.signs 2 0xa0929052))).map Grid.toRows)
private def box17503_13_gram1996_run24 : Option (Grid 11) := box17503_13_gram1996_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1996_run24_eq : (box17503_13_gram1996_run16.bind (run row17503Orientation.signs 2 0xa0929052)) = box17503_13_gram1996_run24 := by decide +kernel

private theorem box17503_13_gram1996_run : box17503_13_gram1994_right.bind (run row17503Orientation.signs 26 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a891849084954384a193814381a0818031) = box17503_13_gram1996_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a891849084954384a193814381a0818031 box17503_13_gram1996_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a8 box17503_13_gram1996_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa092905292a19081a9419180a920a28595439052 box17503_13_gram1996_run16_eq (box17503_13_gram1996_run24_eq)))

def box17503_13_gram1996 : Tree 11 := .close 26 0xa092905292a19081a9419180a920a2859543905292a1a9819381908182a021a091a850a891849084954384a193814381a0818031
private theorem box17503_13_gram1996_checked : box17503_13_gram1996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1994_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1996_run (by decide +kernel)

def box17503_13_gram1994 : Tree 11 := .split 15 0xa28582a0a28584a082a0a28582a054a1a251904153a851a840a1a381a081 1 8 (116080718971593) box17503_13_gram1995 box17503_13_gram1996
private theorem box17503_13_gram1994_checked : box17503_13_gram1994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1990_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1994_run box17503_13_gram1994_left_eq box17503_13_gram1994_right_eq box17503_13_gram1995_checked box17503_13_gram1996_checked

def box17503_13_gram1990 : Tree 11 := .split 4 0x91a451a4a081a031 8 10 (-88835589508002) box17503_13_gram1991 box17503_13_gram1994
private theorem box17503_13_gram1990_checked : box17503_13_gram1990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1989_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1990_run box17503_13_gram1990_left_eq box17503_13_gram1990_right_eq box17503_13_gram1991_checked box17503_13_gram1994_checked

private def box17503_13_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1989_right.bind (run row17503Orientation.signs 8 0x91a451a4a98191a4a98191a4a981a041))).map Grid.toRows)
private def box17503_13_gram1997_run0 : Option (Grid 11) := box17503_13_gram1997_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1997_run0_eq : (box17503_13_gram1989_right.bind (run row17503Orientation.signs 8 0x91a451a4a98191a4a98191a4a981a041)) = box17503_13_gram1997_run0 := by decide +kernel

private theorem box17503_13_gram1997_run : box17503_13_gram1989_right.bind (run row17503Orientation.signs 8 0x91a451a4a98191a4a98191a4a981a041) = box17503_13_gram1997_run0 :=
  box17503_13_gram1997_run0_eq

private def box17503_13_gram1997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1997_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram1997_left : Option (Grid 11) := box17503_13_gram1997_leftRows.map Grid.ofRows
private theorem box17503_13_gram1997_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1997_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram1997_left := by decide +kernel

private def box17503_13_gram1997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1997_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram1997_right : Option (Grid 11) := box17503_13_gram1997_rightRows.map Grid.ofRows
private theorem box17503_13_gram1997_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1997_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram1997_right := by decide +kernel

private def box17503_13_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1997_left.bind (run row17503Orientation.signs 2 0x91a882a5))).map Grid.toRows)
private def box17503_13_gram1998_run0 : Option (Grid 11) := box17503_13_gram1998_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1998_run0_eq : (box17503_13_gram1997_left.bind (run row17503Orientation.signs 2 0x91a882a5)) = box17503_13_gram1998_run0 := by decide +kernel

private theorem box17503_13_gram1998_run : box17503_13_gram1997_left.bind (run row17503Orientation.signs 2 0x91a882a5) = box17503_13_gram1998_run0 :=
  box17503_13_gram1998_run0_eq

private def box17503_13_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1998_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram1998_left : Option (Grid 11) := box17503_13_gram1998_leftRows.map Grid.ofRows
private theorem box17503_13_gram1998_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1998_run0 0 0 1 8 (116080718971593) false = box17503_13_gram1998_left := by decide +kernel

private def box17503_13_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1998_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram1998_right : Option (Grid 11) := box17503_13_gram1998_rightRows.map Grid.ofRows
private theorem box17503_13_gram1998_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1998_run0 0 0 1 8 (116080718971593) true = box17503_13_gram1998_right := by decide +kernel

private def box17503_13_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1998_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a891a484a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram1999_run0 : Option (Grid 11) := box17503_13_gram1999_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1999_run0_eq : (box17503_13_gram1998_left.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a891a484a1a981a381a0818031)) = box17503_13_gram1999_run0 := by decide +kernel

private def box17503_13_gram1999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1999_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a8))).map Grid.toRows)
private def box17503_13_gram1999_run8 : Option (Grid 11) := box17503_13_gram1999_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1999_run8_eq : (box17503_13_gram1999_run0.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a8)) = box17503_13_gram1999_run8 := by decide +kernel

private def box17503_13_gram1999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1999_run8.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943))).map Grid.toRows)
private def box17503_13_gram1999_run16 : Option (Grid 11) := box17503_13_gram1999_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1999_run16_eq : (box17503_13_gram1999_run8.bind (run row17503Orientation.signs 8 0x809490a29052a285928582a095a8a285a943)) = box17503_13_gram1999_run16 := by decide +kernel

private def box17503_13_gram1999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1999_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1999_run24 : Option (Grid 11) := box17503_13_gram1999_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1999_run24_eq : (box17503_13_gram1999_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1999_run24 := by decide +kernel

private theorem box17503_13_gram1999_run : box17503_13_gram1998_left.bind (run row17503Orientation.signs 25 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a891a484a1a981a381a0818031) = box17503_13_gram1999_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a891a484a1a981a381a0818031 box17503_13_gram1999_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a8 box17503_13_gram1999_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a29052a285928582a095a8a285a943 box17503_13_gram1999_run16_eq (box17503_13_gram1999_run24_eq)))

def box17503_13_gram1999 : Tree 11 := .close 25 0x809490a29052a285928582a095a8a285a943954354a193814381408182a0a25053a851a850a891a484a1a981a381a0818031
private theorem box17503_13_gram1999_checked : box17503_13_gram1999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1998_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1999_run (by decide +kernel)

private def box17503_13_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1998_right.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a851a850a886a787a184a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2000_run0 : Option (Grid 11) := box17503_13_gram2000_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2000_run0_eq : (box17503_13_gram1998_right.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a851a850a886a787a184a1a381a0818031)) = box17503_13_gram2000_run0 := by decide +kernel

private def box17503_13_gram2000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2000_run0.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a8))).map Grid.toRows)
private def box17503_13_gram2000_run8 : Option (Grid 11) := box17503_13_gram2000_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2000_run8_eq : (box17503_13_gram2000_run0.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a8)) = box17503_13_gram2000_run8 := by decide +kernel

private def box17503_13_gram2000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2000_run8.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a854a3a94395436052))).map Grid.toRows)
private def box17503_13_gram2000_run16 : Option (Grid 11) := box17503_13_gram2000_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2000_run16_eq : (box17503_13_gram2000_run8.bind (run row17503Orientation.signs 8 0x504242a04296928582a0648095a854a3a94395436052)) = box17503_13_gram2000_run16 := by decide +kernel

private def box17503_13_gram2000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2000_run16.bind (run row17503Orientation.signs 3 0x504242a04296))).map Grid.toRows)
private def box17503_13_gram2000_run24 : Option (Grid 11) := box17503_13_gram2000_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2000_run24_eq : (box17503_13_gram2000_run16.bind (run row17503Orientation.signs 3 0x504242a04296)) = box17503_13_gram2000_run24 := by decide +kernel

private theorem box17503_13_gram2000_run : box17503_13_gram1998_right.bind (run row17503Orientation.signs 27 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a851a850a886a787a184a1a381a0818031) = box17503_13_gram2000_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a851a850a886a787a184a1a381a0818031 box17503_13_gram2000_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a8 box17503_13_gram2000_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x504242a04296928582a0648095a854a3a94395436052 box17503_13_gram2000_run16_eq (box17503_13_gram2000_run24_eq)))

def box17503_13_gram2000 : Tree 11 := .close 27 0x504242a04296928582a0648095a854a3a9439543605254a1938143814081a251215053a891a851a850a886a787a184a1a381a0818031
private theorem box17503_13_gram2000_checked : box17503_13_gram2000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1998_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2000_run (by decide +kernel)

def box17503_13_gram1998 : Tree 11 := .split 2 0x91a882a5 1 8 (116080718971593) box17503_13_gram1999 box17503_13_gram2000
private theorem box17503_13_gram1998_checked : box17503_13_gram1998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1997_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1998_run box17503_13_gram1998_left_eq box17503_13_gram1998_right_eq box17503_13_gram1999_checked box17503_13_gram2000_checked

private def box17503_13_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1997_right.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_13_gram2001_run0 : Option (Grid 11) := box17503_13_gram2001_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2001_run0_eq : (box17503_13_gram1997_right.bind (run row17503Orientation.signs 8 0xa28582a0a285904182a04081a25151a884a1a081)) = box17503_13_gram2001_run0 := by decide +kernel

private def box17503_13_gram2001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2001_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram2001_run8 : Option (Grid 11) := box17503_13_gram2001_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2001_run8_eq : (box17503_13_gram2001_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram2001_run8 := by decide +kernel

private theorem box17503_13_gram2001_run : box17503_13_gram1997_right.bind (run row17503Orientation.signs 10 0xa28582a0a285904182a04081a25151a884a1a081) = box17503_13_gram2001_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a285904182a04081a25151a884a1a081 box17503_13_gram2001_run0_eq (box17503_13_gram2001_run8_eq)

private def box17503_13_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2001_run8 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram2001_left : Option (Grid 11) := box17503_13_gram2001_leftRows.map Grid.ofRows
private theorem box17503_13_gram2001_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2001_run8 0 0 1 8 (116080718971593) false = box17503_13_gram2001_left := by decide +kernel

private def box17503_13_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2001_run8 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram2001_right : Option (Grid 11) := box17503_13_gram2001_rightRows.map Grid.ofRows
private theorem box17503_13_gram2001_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2001_run8 0 0 1 8 (116080718971593) true = box17503_13_gram2001_right := by decide +kernel

private def box17503_13_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2001_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram2002_run0 : Option (Grid 11) := box17503_13_gram2002_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2002_run0_eq : (box17503_13_gram2001_left.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a053a851a850a8918484a1a381a0818031)) = box17503_13_gram2002_run0 := by decide +kernel

private def box17503_13_gram2002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2002_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a0))).map Grid.toRows)
private def box17503_13_gram2002_run8 : Option (Grid 11) := box17503_13_gram2002_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2002_run8_eq : (box17503_13_gram2002_run0.bind (run row17503Orientation.signs 8 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a0)) = box17503_13_gram2002_run8 := by decide +kernel

private def box17503_13_gram2002_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2002_run8.bind (run row17503Orientation.signs 7 0x90a2a0929052a920a2859285a943))).map Grid.toRows)
private def box17503_13_gram2002_run16 : Option (Grid 11) := box17503_13_gram2002_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2002_run16_eq : (box17503_13_gram2002_run8.bind (run row17503Orientation.signs 7 0x90a2a0929052a920a2859285a943)) = box17503_13_gram2002_run16 := by decide +kernel

private theorem box17503_13_gram2002_run : box17503_13_gram2001_left.bind (run row17503Orientation.signs 23 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a053a851a850a8918484a1a381a0818031) = box17503_13_gram2002_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a053a851a850a8918484a1a381a0818031 box17503_13_gram2002_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a0 box17503_13_gram2002_run8_eq (box17503_13_gram2002_run16_eq))

def box17503_13_gram2002 : Tree 11 := .close 23 0x90a2a0929052a920a2859285a94395439062605254a193814381908182a053a851a850a8918484a1a381a0818031
private theorem box17503_13_gram2002_checked : box17503_13_gram2002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2001_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2002_run (by decide +kernel)

private def box17503_13_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2001_right.bind (run row17503Orientation.signs 8 0x809490a29052928595a8a285a943954354a19381438182a053a891a851a850a884a1a38140818031))).map Grid.toRows)
private def box17503_13_gram2003_run0 : Option (Grid 11) := box17503_13_gram2003_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2003_run0_eq : (box17503_13_gram2001_right.bind (run row17503Orientation.signs 8 0x809490a29052928595a8a285a943954354a19381438182a053a891a851a850a884a1a38140818031)) = box17503_13_gram2003_run0 := by decide +kernel

private def box17503_13_gram2003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2003_run0.bind (run row17503Orientation.signs 8 0x809490a29052928595a8a285a943954354a19381438182a0))).map Grid.toRows)
private def box17503_13_gram2003_run8 : Option (Grid 11) := box17503_13_gram2003_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2003_run8_eq : (box17503_13_gram2003_run0.bind (run row17503Orientation.signs 8 0x809490a29052928595a8a285a943954354a19381438182a0)) = box17503_13_gram2003_run8 := by decide +kernel

private def box17503_13_gram2003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2003_run8.bind (run row17503Orientation.signs 4 0x809490a290529285))).map Grid.toRows)
private def box17503_13_gram2003_run16 : Option (Grid 11) := box17503_13_gram2003_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2003_run16_eq : (box17503_13_gram2003_run8.bind (run row17503Orientation.signs 4 0x809490a290529285)) = box17503_13_gram2003_run16 := by decide +kernel

private theorem box17503_13_gram2003_run : box17503_13_gram2001_right.bind (run row17503Orientation.signs 20 0x809490a29052928595a8a285a943954354a19381438182a053a891a851a850a884a1a38140818031) = box17503_13_gram2003_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a29052928595a8a285a943954354a19381438182a053a891a851a850a884a1a38140818031 box17503_13_gram2003_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a29052928595a8a285a943954354a19381438182a0 box17503_13_gram2003_run8_eq (box17503_13_gram2003_run16_eq))

def box17503_13_gram2003 : Tree 11 := .close 20 0x809490a29052928595a8a285a943954354a19381438182a053a891a851a850a884a1a38140818031
private theorem box17503_13_gram2003_checked : box17503_13_gram2003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2001_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2003_run (by decide +kernel)

def box17503_13_gram2001 : Tree 11 := .split 10 0xa28582a0a285904182a04081a25151a884a1a081 1 8 (116080718971593) box17503_13_gram2002 box17503_13_gram2003
private theorem box17503_13_gram2001_checked : box17503_13_gram2001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1997_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2001_run box17503_13_gram2001_left_eq box17503_13_gram2001_right_eq box17503_13_gram2002_checked box17503_13_gram2003_checked

def box17503_13_gram1997 : Tree 11 := .split 8 0x91a451a4a98191a4a98191a4a981a041 8 10 (-88835589508002) box17503_13_gram1998 box17503_13_gram2001
private theorem box17503_13_gram1997_checked : box17503_13_gram1997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1989_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1997_run box17503_13_gram1997_left_eq box17503_13_gram1997_right_eq box17503_13_gram1998_checked box17503_13_gram2001_checked

def box17503_13_gram1989 : Tree 11 := .split 1 0x8031 1 10 (163102426405524) box17503_13_gram1990 box17503_13_gram1997
theorem box17503_13_gram1989_checked : box17503_13_gram1989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1988_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1989_run box17503_13_gram1989_left_eq box17503_13_gram1989_right_eq box17503_13_gram1990_checked box17503_13_gram1997_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
