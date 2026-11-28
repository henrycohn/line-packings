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
private def box17503_15_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2370_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2371_run0 : Option (Grid 11) := box17503_15_gram2371_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2371_run0_eq : (box17503_15_gram2370_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2371_run0 := by decide +kernel

private theorem box17503_15_gram2371_run : box17503_15_gram2370_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2371_run0 :=
  box17503_15_gram2371_run0_eq

private def box17503_15_gram2371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2371_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram2371_left : Option (Grid 11) := box17503_15_gram2371_leftRows.map Grid.ofRows
private theorem box17503_15_gram2371_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2371_run0 0 0 1 10 (164259653656738) false = box17503_15_gram2371_left := by decide +kernel

private def box17503_15_gram2371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2371_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram2371_right : Option (Grid 11) := box17503_15_gram2371_rightRows.map Grid.ofRows
private theorem box17503_15_gram2371_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2371_run0 0 0 1 10 (164259653656738) true = box17503_15_gram2371_right := by decide +kernel

private def box17503_15_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2371_left.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_15_gram2372_run0 : Option (Grid 11) := box17503_15_gram2372_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2372_run0_eq : (box17503_15_gram2371_left.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_15_gram2372_run0 := by decide +kernel

private theorem box17503_15_gram2372_run : box17503_15_gram2371_left.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_15_gram2372_run0 :=
  box17503_15_gram2372_run0_eq

private def box17503_15_gram2372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2372_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram2372_left : Option (Grid 11) := box17503_15_gram2372_leftRows.map Grid.ofRows
private theorem box17503_15_gram2372_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2372_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram2372_left := by decide +kernel

private def box17503_15_gram2372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2372_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram2372_right : Option (Grid 11) := box17503_15_gram2372_rightRows.map Grid.ofRows
private theorem box17503_15_gram2372_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2372_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram2372_right := by decide +kernel

private def box17503_15_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2372_left.bind (run row17503Orientation.signs 8 0x904191a4a9814081a25191a851a882a5))).map Grid.toRows)
private def box17503_15_gram2373_run0 : Option (Grid 11) := box17503_15_gram2373_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2373_run0_eq : (box17503_15_gram2372_left.bind (run row17503Orientation.signs 8 0x904191a4a9814081a25191a851a882a5)) = box17503_15_gram2373_run0 := by decide +kernel

private theorem box17503_15_gram2373_run : box17503_15_gram2372_left.bind (run row17503Orientation.signs 8 0x904191a4a9814081a25191a851a882a5) = box17503_15_gram2373_run0 :=
  box17503_15_gram2373_run0_eq

private def box17503_15_gram2373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2373_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2373_left : Option (Grid 11) := box17503_15_gram2373_leftRows.map Grid.ofRows
private theorem box17503_15_gram2373_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2373_run0 0 0 1 8 (117554285930045) false = box17503_15_gram2373_left := by decide +kernel

private def box17503_15_gram2373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2373_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2373_right : Option (Grid 11) := box17503_15_gram2373_rightRows.map Grid.ofRows
private theorem box17503_15_gram2373_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2373_run0 0 0 1 8 (117554285930045) true = box17503_15_gram2373_right := by decide +kernel

private def box17503_15_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2373_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a28582a0a285a943954354a19381438182a053a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2374_run0 : Option (Grid 11) := box17503_15_gram2374_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2374_run0_eq : (box17503_15_gram2373_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a28582a0a285a943954354a19381438182a053a850a8918484a1a381a0818031)) = box17503_15_gram2374_run0 := by decide +kernel

private def box17503_15_gram2374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2374_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a28582a0a285a943954354a193814381))).map Grid.toRows)
private def box17503_15_gram2374_run8 : Option (Grid 11) := box17503_15_gram2374_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2374_run8_eq : (box17503_15_gram2374_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a0a28582a0a285a943954354a193814381)) = box17503_15_gram2374_run8 := by decide +kernel

private def box17503_15_gram2374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2374_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1408121a0))).map Grid.toRows)
private def box17503_15_gram2374_run16 : Option (Grid 11) := box17503_15_gram2374_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2374_run16_eq : (box17503_15_gram2374_run8.bind (run row17503Orientation.signs 6 0x809490a2905292a1408121a0)) = box17503_15_gram2374_run16 := by decide +kernel

private theorem box17503_15_gram2374_run : box17503_15_gram2373_left.bind (run row17503Orientation.signs 22 0x809490a2905292a1408121a0a28582a0a285a943954354a19381438182a053a850a8918484a1a381a0818031) = box17503_15_gram2374_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490a2905292a1408121a0a28582a0a285a943954354a19381438182a053a850a8918484a1a381a0818031 box17503_15_gram2374_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a2905292a1408121a0a28582a0a285a943954354a193814381 box17503_15_gram2374_run8_eq (box17503_15_gram2374_run16_eq))

def box17503_15_gram2374 : Tree 11 := .close 22 0x809490a2905292a1408121a0a28582a0a285a943954354a19381438182a053a850a8918484a1a381a0818031
private theorem box17503_15_gram2374_checked : box17503_15_gram2374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2373_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2374_run (by decide +kernel)

private def box17503_15_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2373_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a891a484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_15_gram2375_run0 : Option (Grid 11) := box17503_15_gram2375_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2375_run0_eq : (box17503_15_gram2373_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a891a484a190a1a981a381a0818031)) = box17503_15_gram2375_run0 := by decide +kernel

private def box17503_15_gram2375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2375_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a8))).map Grid.toRows)
private def box17503_15_gram2375_run8 : Option (Grid 11) := box17503_15_gram2375_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2375_run8_eq : (box17503_15_gram2375_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a8)) = box17503_15_gram2375_run8 := by decide +kernel

private def box17503_15_gram2375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2375_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943))).map Grid.toRows)
private def box17503_15_gram2375_run16 : Option (Grid 11) := box17503_15_gram2375_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2375_run16_eq : (box17503_15_gram2375_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943)) = box17503_15_gram2375_run16 := by decide +kernel

private def box17503_15_gram2375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2375_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a0929052))).map Grid.toRows)
private def box17503_15_gram2375_run24 : Option (Grid 11) := box17503_15_gram2375_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2375_run24_eq : (box17503_15_gram2375_run16.bind (run row17503Orientation.signs 7 0x809490a2905292a121a0a0929052)) = box17503_15_gram2375_run24 := by decide +kernel

private theorem box17503_15_gram2375_run : box17503_15_gram2373_right.bind (run row17503Orientation.signs 31 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a891a484a190a1a981a381a0818031) = box17503_15_gram2375_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a891a484a190a1a981a381a0818031 box17503_15_gram2375_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a8 box17503_15_gram2375_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943 box17503_15_gram2375_run16_eq (box17503_15_gram2375_run24_eq)))

def box17503_15_gram2375 : Tree 11 := .close 31 0x809490a2905292a121a0a092905292a1908121a0a28582a0a28591a4a943954354a193814381408182a053a891a850a891a484a190a1a981a381a0818031
private theorem box17503_15_gram2375_checked : box17503_15_gram2375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2373_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2375_run (by decide +kernel)

def box17503_15_gram2373 : Tree 11 := .split 8 0x904191a4a9814081a25191a851a882a5 1 8 (117554285930045) box17503_15_gram2374 box17503_15_gram2375
private theorem box17503_15_gram2373_checked : box17503_15_gram2373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2372_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2373_run box17503_15_gram2373_left_eq box17503_15_gram2373_right_eq box17503_15_gram2374_checked box17503_15_gram2375_checked

private def box17503_15_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2372_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a04081a25151a884a1a081))).map Grid.toRows)
private def box17503_15_gram2376_run0 : Option (Grid 11) := box17503_15_gram2376_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2376_run0_eq : (box17503_15_gram2372_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a285904182a04081a25151a884a1a081)) = box17503_15_gram2376_run0 := by decide +kernel

private def box17503_15_gram2376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2376_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_15_gram2376_run8 : Option (Grid 11) := box17503_15_gram2376_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2376_run8_eq : (box17503_15_gram2376_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_15_gram2376_run8 := by decide +kernel

private theorem box17503_15_gram2376_run : box17503_15_gram2372_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a285904182a04081a25151a884a1a081) = box17503_15_gram2376_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a285904182a04081a25151a884a1a081 box17503_15_gram2376_run0_eq (box17503_15_gram2376_run8_eq)

private def box17503_15_gram2376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2376_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2376_left : Option (Grid 11) := box17503_15_gram2376_leftRows.map Grid.ofRows
private theorem box17503_15_gram2376_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2376_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2376_left := by decide +kernel

private def box17503_15_gram2376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2376_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2376_right : Option (Grid 11) := box17503_15_gram2376_rightRows.map Grid.ofRows
private theorem box17503_15_gram2376_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2376_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2376_right := by decide +kernel

private def box17503_15_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2376_left.bind (run row17503Orientation.signs 8 0x905295a192a190819180a9409184905292a1a9819081408184a021a0958050a89184908484a1a0818031))).map Grid.toRows)
private def box17503_15_gram2377_run0 : Option (Grid 11) := box17503_15_gram2377_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2377_run0_eq : (box17503_15_gram2376_left.bind (run row17503Orientation.signs 8 0x905295a192a190819180a9409184905292a1a9819081408184a021a0958050a89184908484a1a0818031)) = box17503_15_gram2377_run0 := by decide +kernel

private def box17503_15_gram2377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2377_run0.bind (run row17503Orientation.signs 8 0x905295a192a190819180a9409184905292a1a9819081408184a0))).map Grid.toRows)
private def box17503_15_gram2377_run8 : Option (Grid 11) := box17503_15_gram2377_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2377_run8_eq : (box17503_15_gram2377_run0.bind (run row17503Orientation.signs 8 0x905295a192a190819180a9409184905292a1a9819081408184a0)) = box17503_15_gram2377_run8 := by decide +kernel

private def box17503_15_gram2377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2377_run8.bind (run row17503Orientation.signs 5 0x905295a192a190819180))).map Grid.toRows)
private def box17503_15_gram2377_run16 : Option (Grid 11) := box17503_15_gram2377_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2377_run16_eq : (box17503_15_gram2377_run8.bind (run row17503Orientation.signs 5 0x905295a192a190819180)) = box17503_15_gram2377_run16 := by decide +kernel

private theorem box17503_15_gram2377_run : box17503_15_gram2376_left.bind (run row17503Orientation.signs 21 0x905295a192a190819180a9409184905292a1a9819081408184a021a0958050a89184908484a1a0818031) = box17503_15_gram2377_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905295a192a190819180a9409184905292a1a9819081408184a021a0958050a89184908484a1a0818031 box17503_15_gram2377_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a192a190819180a9409184905292a1a9819081408184a0 box17503_15_gram2377_run8_eq (box17503_15_gram2377_run16_eq))

def box17503_15_gram2377 : Tree 11 := .close 21 0x905295a192a190819180a9409184905292a1a9819081408184a021a0958050a89184908484a1a0818031
private theorem box17503_15_gram2377_checked : box17503_15_gram2377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2376_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2377_run (by decide +kernel)

private def box17503_15_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2376_right.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a851a850a89184908484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2378_run0 : Option (Grid 11) := box17503_15_gram2378_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2378_run0_eq : (box17503_15_gram2376_right.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a851a850a89184908484a1a381a0818031)) = box17503_15_gram2378_run0 := by decide +kernel

private def box17503_15_gram2378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2378_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a8))).map Grid.toRows)
private def box17503_15_gram2378_run8 : Option (Grid 11) := box17503_15_gram2378_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2378_run8_eq : (box17503_15_gram2378_run0.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a8)) = box17503_15_gram2378_run8 := by decide +kernel

private def box17503_15_gram2378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2378_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a920a28592859543905254a192a1a981))).map Grid.toRows)
private def box17503_15_gram2378_run16 : Option (Grid 11) := box17503_15_gram2378_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2378_run16_eq : (box17503_15_gram2378_run8.bind (run row17503Orientation.signs 8 0xa941a921918091a49052a920a28592859543905254a192a1a981)) = box17503_15_gram2378_run16 := by decide +kernel

private def box17503_15_gram2378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2378_run16.bind (run row17503Orientation.signs 5 0xa941a921918091a49052))).map Grid.toRows)
private def box17503_15_gram2378_run24 : Option (Grid 11) := box17503_15_gram2378_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2378_run24_eq : (box17503_15_gram2378_run16.bind (run row17503Orientation.signs 5 0xa941a921918091a49052)) = box17503_15_gram2378_run24 := by decide +kernel

private theorem box17503_15_gram2378_run : box17503_15_gram2376_right.bind (run row17503Orientation.signs 29 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a851a850a89184908484a1a381a0818031) = box17503_15_gram2378_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a851a850a89184908484a1a381a0818031 box17503_15_gram2378_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a8 box17503_15_gram2378_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa941a921918091a49052a920a28592859543905254a192a1a981 box17503_15_gram2378_run16_eq (box17503_15_gram2378_run24_eq)))

def box17503_15_gram2378 : Tree 11 := .close 29 0xa941a921918091a49052a920a28592859543905254a192a1a98193814381908182a021a0958053a891a851a850a89184908484a1a381a0818031
private theorem box17503_15_gram2378_checked : box17503_15_gram2378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2376_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2378_run (by decide +kernel)

def box17503_15_gram2376 : Tree 11 := .split 12 0xa28582a0a28582a0a285904182a04081a25151a884a1a081 1 8 (117554285930045) box17503_15_gram2377 box17503_15_gram2378
private theorem box17503_15_gram2376_checked : box17503_15_gram2376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2372_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2376_run box17503_15_gram2376_left_eq box17503_15_gram2376_right_eq box17503_15_gram2377_checked box17503_15_gram2378_checked

def box17503_15_gram2372 : Tree 11 := .split 2 0x91a451a4 8 10 (-90587810997658) box17503_15_gram2373 box17503_15_gram2376
private theorem box17503_15_gram2372_checked : box17503_15_gram2372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2371_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2372_run box17503_15_gram2372_left_eq box17503_15_gram2372_right_eq box17503_15_gram2373_checked box17503_15_gram2376_checked

private def box17503_15_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2371_right.bind (run row17503Orientation.signs 5 0x91a451a4a98191a4a031))).map Grid.toRows)
private def box17503_15_gram2379_run0 : Option (Grid 11) := box17503_15_gram2379_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2379_run0_eq : (box17503_15_gram2371_right.bind (run row17503Orientation.signs 5 0x91a451a4a98191a4a031)) = box17503_15_gram2379_run0 := by decide +kernel

private theorem box17503_15_gram2379_run : box17503_15_gram2371_right.bind (run row17503Orientation.signs 5 0x91a451a4a98191a4a031) = box17503_15_gram2379_run0 :=
  box17503_15_gram2379_run0_eq

private def box17503_15_gram2379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2379_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram2379_left : Option (Grid 11) := box17503_15_gram2379_leftRows.map Grid.ofRows
private theorem box17503_15_gram2379_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2379_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram2379_left := by decide +kernel

private def box17503_15_gram2379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2379_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram2379_right : Option (Grid 11) := box17503_15_gram2379_rightRows.map Grid.ofRows
private theorem box17503_15_gram2379_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2379_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram2379_right := by decide +kernel

private def box17503_15_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2379_left.bind (run row17503Orientation.signs 8 0x605254a191a851a850a886a787a184a1a081))).map Grid.toRows)
private def box17503_15_gram2380_run0 : Option (Grid 11) := box17503_15_gram2380_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2380_run0_eq : (box17503_15_gram2379_left.bind (run row17503Orientation.signs 8 0x605254a191a851a850a886a787a184a1a081)) = box17503_15_gram2380_run0 := by decide +kernel

private def box17503_15_gram2380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2380_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_15_gram2380_run8 : Option (Grid 11) := box17503_15_gram2380_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2380_run8_eq : (box17503_15_gram2380_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_15_gram2380_run8 := by decide +kernel

private theorem box17503_15_gram2380_run : box17503_15_gram2379_left.bind (run row17503Orientation.signs 9 0x605254a191a851a850a886a787a184a1a081) = box17503_15_gram2380_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605254a191a851a850a886a787a184a1a081 box17503_15_gram2380_run0_eq (box17503_15_gram2380_run8_eq)

private def box17503_15_gram2380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2380_run8 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2380_left : Option (Grid 11) := box17503_15_gram2380_leftRows.map Grid.ofRows
private theorem box17503_15_gram2380_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2380_run8 0 0 1 8 (117554285930045) false = box17503_15_gram2380_left := by decide +kernel

private def box17503_15_gram2380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2380_run8 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2380_right : Option (Grid 11) := box17503_15_gram2380_rightRows.map Grid.ofRows
private theorem box17503_15_gram2380_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2380_run8 0 0 1 8 (117554285930045) true = box17503_15_gram2380_right := by decide +kernel

private def box17503_15_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2380_left.bind (run row17503Orientation.signs 8 0x50424296928582a06480a2859543605254a1938143814081425182a0a25093a853a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2381_run0 : Option (Grid 11) := box17503_15_gram2381_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2381_run0_eq : (box17503_15_gram2380_left.bind (run row17503Orientation.signs 8 0x50424296928582a06480a2859543605254a1938143814081425182a0a25093a853a851a850a884a1a381a0818031)) = box17503_15_gram2381_run0 := by decide +kernel

private def box17503_15_gram2381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2381_run0.bind (run row17503Orientation.signs 8 0x50424296928582a06480a2859543605254a1938143814081425182a0a250))).map Grid.toRows)
private def box17503_15_gram2381_run8 : Option (Grid 11) := box17503_15_gram2381_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2381_run8_eq : (box17503_15_gram2381_run0.bind (run row17503Orientation.signs 8 0x50424296928582a06480a2859543605254a1938143814081425182a0a250)) = box17503_15_gram2381_run8 := by decide +kernel

private def box17503_15_gram2381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2381_run8.bind (run row17503Orientation.signs 7 0x50424296928582a06480a2859543))).map Grid.toRows)
private def box17503_15_gram2381_run16 : Option (Grid 11) := box17503_15_gram2381_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2381_run16_eq : (box17503_15_gram2381_run8.bind (run row17503Orientation.signs 7 0x50424296928582a06480a2859543)) = box17503_15_gram2381_run16 := by decide +kernel

private theorem box17503_15_gram2381_run : box17503_15_gram2380_left.bind (run row17503Orientation.signs 23 0x50424296928582a06480a2859543605254a1938143814081425182a0a25093a853a851a850a884a1a381a0818031) = box17503_15_gram2381_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x50424296928582a06480a2859543605254a1938143814081425182a0a25093a853a851a850a884a1a381a0818031 box17503_15_gram2381_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x50424296928582a06480a2859543605254a1938143814081425182a0a250 box17503_15_gram2381_run8_eq (box17503_15_gram2381_run16_eq))

def box17503_15_gram2381 : Tree 11 := .close 23 0x50424296928582a06480a2859543605254a1938143814081425182a0a25093a853a851a850a884a1a381a0818031
private theorem box17503_15_gram2381_checked : box17503_15_gram2381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2380_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2381_run (by decide +kernel)

private def box17503_15_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2380_right.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4718387a184a1a981a381a08140818031))).map Grid.toRows)
private def box17503_15_gram2382_run0 : Option (Grid 11) := box17503_15_gram2382_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2382_run0_eq : (box17503_15_gram2380_right.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4718387a184a1a981a381a08140818031)) = box17503_15_gram2382_run0 := by decide +kernel

private def box17503_15_gram2382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2382_run0.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_15_gram2382_run8 : Option (Grid 11) := box17503_15_gram2382_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2382_run8_eq : (box17503_15_gram2382_run0.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4)) = box17503_15_gram2382_run8 := by decide +kernel

private def box17503_15_gram2382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2382_run8.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a2514251))).map Grid.toRows)
private def box17503_15_gram2382_run16 : Option (Grid 11) := box17503_15_gram2382_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2382_run16_eq : (box17503_15_gram2382_run8.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a2514251)) = box17503_15_gram2382_run16 := by decide +kernel

private def box17503_15_gram2382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2382_run16.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a3))).map Grid.toRows)
private def box17503_15_gram2382_run24 : Option (Grid 11) := box17503_15_gram2382_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2382_run24_eq : (box17503_15_gram2382_run16.bind (run row17503Orientation.signs 8 0x5042429692a3a2536480324042969285867182a06480612095a8619495a3)) = box17503_15_gram2382_run24 := by decide +kernel

private def box17503_15_gram2382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2382_run24.bind (run row17503Orientation.signs 7 0x5042429692a3a253648032404296))).map Grid.toRows)
private def box17503_15_gram2382_run32 : Option (Grid 11) := box17503_15_gram2382_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2382_run32_eq : (box17503_15_gram2382_run24.bind (run row17503Orientation.signs 7 0x5042429692a3a253648032404296)) = box17503_15_gram2382_run32 := by decide +kernel

private theorem box17503_15_gram2382_run : box17503_15_gram2380_right.bind (run row17503Orientation.signs 39 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4718387a184a1a981a381a08140818031) = box17503_15_gram2382_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4718387a184a1a981a381a08140818031 box17503_15_gram2382_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4 box17503_15_gram2382_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a2514251 box17503_15_gram2382_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x5042429692a3a2536480324042969285867182a06480612095a8619495a3 box17503_15_gram2382_run24_eq (box17503_15_gram2382_run32_eq))))

def box17503_15_gram2382 : Tree 11 := .close 39 0x5042429692a3a2536480324042969285867182a06480612095a8619495a354a3a9436052938143814081a25142516480215053a891a851a850a886a791a4718387a184a1a981a381a08140818031
private theorem box17503_15_gram2382_checked : box17503_15_gram2382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2380_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2382_run (by decide +kernel)

def box17503_15_gram2380 : Tree 11 := .split 9 0x605254a191a851a850a886a787a184a1a081 1 8 (117554285930045) box17503_15_gram2381 box17503_15_gram2382
private theorem box17503_15_gram2380_checked : box17503_15_gram2380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2379_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2380_run box17503_15_gram2380_left_eq box17503_15_gram2380_right_eq box17503_15_gram2381_checked box17503_15_gram2382_checked

private def box17503_15_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2379_right.bind (run row17503Orientation.signs 6 0x90414081a25191a851a884a1))).map Grid.toRows)
private def box17503_15_gram2383_run0 : Option (Grid 11) := box17503_15_gram2383_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2383_run0_eq : (box17503_15_gram2379_right.bind (run row17503Orientation.signs 6 0x90414081a25191a851a884a1)) = box17503_15_gram2383_run0 := by decide +kernel

private theorem box17503_15_gram2383_run : box17503_15_gram2379_right.bind (run row17503Orientation.signs 6 0x90414081a25191a851a884a1) = box17503_15_gram2383_run0 :=
  box17503_15_gram2383_run0_eq

private def box17503_15_gram2383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2383_run0 0 0 1 8 (117554285930045) false).map Grid.toRows)
private def box17503_15_gram2383_left : Option (Grid 11) := box17503_15_gram2383_leftRows.map Grid.ofRows
private theorem box17503_15_gram2383_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2383_run0 0 0 1 8 (117554285930045) false = box17503_15_gram2383_left := by decide +kernel

private def box17503_15_gram2383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2383_run0 0 0 1 8 (117554285930045) true).map Grid.toRows)
private def box17503_15_gram2383_right : Option (Grid 11) := box17503_15_gram2383_rightRows.map Grid.ofRows
private theorem box17503_15_gram2383_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2383_run0 0 0 1 8 (117554285930045) true = box17503_15_gram2383_right := by decide +kernel

private def box17503_15_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2383_left.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2384_run0 : Option (Grid 11) := box17503_15_gram2384_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2384_run0_eq : (box17503_15_gram2383_left.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a053a851a850a8918484a1a381a0818031)) = box17503_15_gram2384_run0 := by decide +kernel

private def box17503_15_gram2384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2384_run0.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a0))).map Grid.toRows)
private def box17503_15_gram2384_run8 : Option (Grid 11) := box17503_15_gram2384_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2384_run8_eq : (box17503_15_gram2384_run0.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a0)) = box17503_15_gram2384_run8 := by decide +kernel

private def box17503_15_gram2384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2384_run8.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0))).map Grid.toRows)
private def box17503_15_gram2384_run16 : Option (Grid 11) := box17503_15_gram2384_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2384_run16_eq : (box17503_15_gram2384_run8.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0)) = box17503_15_gram2384_run16 := by decide +kernel

private def box17503_15_gram2384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2384_run16.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2))).map Grid.toRows)
private def box17503_15_gram2384_run24 : Option (Grid 11) := box17503_15_gram2384_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2384_run24_eq : (box17503_15_gram2384_run16.bind (run row17503Orientation.signs 8 0x932121a0a210321021a993a891a491a2)) = box17503_15_gram2384_run24 := by decide +kernel

private theorem box17503_15_gram2384_run : box17503_15_gram2383_left.bind (run row17503Orientation.signs 32 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a053a851a850a8918484a1a381a0818031) = box17503_15_gram2384_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a053a851a850a8918484a1a381a0818031 box17503_15_gram2384_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a0 box17503_15_gram2384_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0 box17503_15_gram2384_run16_eq (box17503_15_gram2384_run24_eq)))

def box17503_15_gram2384 : Tree 11 := .close 32 0x932121a0a210321021a993a891a491a2a920a285905282a021a0a285928582a0a285a943954354a193814381908182a053a851a850a8918484a1a381a0818031
private theorem box17503_15_gram2384_checked : box17503_15_gram2384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2383_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2384_run (by decide +kernel)

private def box17503_15_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2383_right.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031))).map Grid.toRows)
private def box17503_15_gram2385_run0 : Option (Grid 11) := box17503_15_gram2385_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2385_run0_eq : (box17503_15_gram2383_right.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031)) = box17503_15_gram2385_run0 := by decide +kernel

private def box17503_15_gram2385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2385_run0.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a8))).map Grid.toRows)
private def box17503_15_gram2385_run8 : Option (Grid 11) := box17503_15_gram2385_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2385_run8_eq : (box17503_15_gram2385_run0.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a8)) = box17503_15_gram2385_run8 := by decide +kernel

private def box17503_15_gram2385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2385_run8.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543))).map Grid.toRows)
private def box17503_15_gram2385_run16 : Option (Grid 11) := box17503_15_gram2385_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2385_run16_eq : (box17503_15_gram2385_run8.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543)) = box17503_15_gram2385_run16 := by decide +kernel

private def box17503_15_gram2385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2385_run16.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943))).map Grid.toRows)
private def box17503_15_gram2385_run24 : Option (Grid 11) := box17503_15_gram2385_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2385_run24_eq : (box17503_15_gram2385_run16.bind (run row17503Orientation.signs 8 0x809490a290524052a04250424296a2859285a943)) = box17503_15_gram2385_run24 := by decide +kernel

private def box17503_15_gram2385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2385_run24.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_15_gram2385_run32 : Option (Grid 11) := box17503_15_gram2385_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2385_run32_eq : (box17503_15_gram2385_run24.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_15_gram2385_run32 := by decide +kernel

private theorem box17503_15_gram2385_run : box17503_15_gram2383_right.bind (run row17503Orientation.signs 34 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031) = box17503_15_gram2385_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031 box17503_15_gram2385_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a8 box17503_15_gram2385_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543 box17503_15_gram2385_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a290524052a04250424296a2859285a943 box17503_15_gram2385_run24_eq (box17503_15_gram2385_run32_eq))))

def box17503_15_gram2385 : Tree 11 := .close 34 0x809490a290524052a04250424296a2859285a943938182a0648095a8a28591a4a9439543605254a193814381408182a053a891a851a850a886a787a184a1a381a0818031
private theorem box17503_15_gram2385_checked : box17503_15_gram2385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2383_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2385_run (by decide +kernel)

def box17503_15_gram2383 : Tree 11 := .split 6 0x90414081a25191a851a884a1 1 8 (117554285930045) box17503_15_gram2384 box17503_15_gram2385
private theorem box17503_15_gram2383_checked : box17503_15_gram2383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2379_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2383_run box17503_15_gram2383_left_eq box17503_15_gram2383_right_eq box17503_15_gram2384_checked box17503_15_gram2385_checked

def box17503_15_gram2379 : Tree 11 := .split 5 0x91a451a4a98191a4a031 8 10 (-90587810997658) box17503_15_gram2380 box17503_15_gram2383
private theorem box17503_15_gram2379_checked : box17503_15_gram2379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2371_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2379_run box17503_15_gram2379_left_eq box17503_15_gram2379_right_eq box17503_15_gram2380_checked box17503_15_gram2383_checked

def box17503_15_gram2371 : Tree 11 := .split 1 0x8031 1 10 (164259653656738) box17503_15_gram2372 box17503_15_gram2379
theorem box17503_15_gram2371_checked : box17503_15_gram2371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2370_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2371_run box17503_15_gram2371_left_eq box17503_15_gram2371_right_eq box17503_15_gram2372_checked box17503_15_gram2379_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
