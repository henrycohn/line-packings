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
private def box17503_11_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1171_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_11_gram1193_run0 : Option (Grid 11) := box17503_11_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1193_run0_eq : (box17503_11_gram1171_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_11_gram1193_run0 := by decide +kernel

private theorem box17503_11_gram1193_run : box17503_11_gram1171_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_11_gram1193_run0 :=
  box17503_11_gram1193_run0_eq

private def box17503_11_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1193_run0 0 0 8 10 (-74612961007905) false).map Grid.toRows)
private def box17503_11_gram1193_left : Option (Grid 11) := box17503_11_gram1193_leftRows.map Grid.ofRows
private theorem box17503_11_gram1193_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1193_run0 0 0 8 10 (-74612961007905) false = box17503_11_gram1193_left := by decide +kernel

private def box17503_11_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1193_run0 0 0 8 10 (-74612961007905) true).map Grid.toRows)
private def box17503_11_gram1193_right : Option (Grid 11) := box17503_11_gram1193_rightRows.map Grid.ofRows
private theorem box17503_11_gram1193_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1193_run0 0 0 8 10 (-74612961007905) true = box17503_11_gram1193_right := by decide +kernel

private theorem box17503_11_gram1194_run : box17503_11_gram1193_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1193_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1193_left

private def box17503_11_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1193_left 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1194_left : Option (Grid 11) := box17503_11_gram1194_leftRows.map Grid.ofRows
private theorem box17503_11_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1193_left 0 0 1 8 (126722505192529) false = box17503_11_gram1194_left := by decide +kernel

private def box17503_11_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1193_left 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1194_right : Option (Grid 11) := box17503_11_gram1194_rightRows.map Grid.ofRows
private theorem box17503_11_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1193_left 0 0 1 8 (126722505192529) true = box17503_11_gram1194_right := by decide +kernel

private def box17503_11_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1194_left.bind (run row17503Orientation.signs 8 0x40819041918484a0a0814081a08384a1a3818031))).map Grid.toRows)
private def box17503_11_gram1195_run0 : Option (Grid 11) := box17503_11_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1195_run0_eq : (box17503_11_gram1194_left.bind (run row17503Orientation.signs 8 0x40819041918484a0a0814081a08384a1a3818031)) = box17503_11_gram1195_run0 := by decide +kernel

private def box17503_11_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1195_run0.bind (run row17503Orientation.signs 2 0x40819041))).map Grid.toRows)
private def box17503_11_gram1195_run8 : Option (Grid 11) := box17503_11_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1195_run8_eq : (box17503_11_gram1195_run0.bind (run row17503Orientation.signs 2 0x40819041)) = box17503_11_gram1195_run8 := by decide +kernel

private theorem box17503_11_gram1195_run : box17503_11_gram1194_left.bind (run row17503Orientation.signs 10 0x40819041918484a0a0814081a08384a1a3818031) = box17503_11_gram1195_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x40819041918484a0a0814081a08384a1a3818031 box17503_11_gram1195_run0_eq (box17503_11_gram1195_run8_eq)

private def box17503_11_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1195_run8 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1195_left : Option (Grid 11) := box17503_11_gram1195_leftRows.map Grid.ofRows
private theorem box17503_11_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1195_run8 0 0 1 10 (136994537865100) false = box17503_11_gram1195_left := by decide +kernel

private def box17503_11_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1195_run8 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1195_right : Option (Grid 11) := box17503_11_gram1195_rightRows.map Grid.ofRows
private theorem box17503_11_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1195_run8 0 0 1 10 (136994537865100) true = box17503_11_gram1195_right := by decide +kernel

private def box17503_11_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1195_left.bind (run row17503Orientation.signs 8 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a051989184408184a095809084408184a051a850a8a081))).map Grid.toRows)
private def box17503_11_gram1196_run0 : Option (Grid 11) := box17503_11_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1196_run0_eq : (box17503_11_gram1195_left.bind (run row17503Orientation.signs 8 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a051989184408184a095809084408184a051a850a8a081)) = box17503_11_gram1196_run0 := by decide +kernel

private def box17503_11_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1196_run0.bind (run row17503Orientation.signs 8 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a0519891844081))).map Grid.toRows)
private def box17503_11_gram1196_run8 : Option (Grid 11) := box17503_11_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1196_run8_eq : (box17503_11_gram1196_run0.bind (run row17503Orientation.signs 8 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a0519891844081)) = box17503_11_gram1196_run8 := by decide +kernel

private def box17503_11_gram1196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1196_run8.bind (run row17503Orientation.signs 8 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1196_run16 : Option (Grid 11) := box17503_11_gram1196_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1196_run16_eq : (box17503_11_gram1196_run8.bind (run row17503Orientation.signs 8 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0)) = box17503_11_gram1196_run16 := by decide +kernel

private def box17503_11_gram1196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1196_run16.bind (run row17503Orientation.signs 6 0x809490a29052a940a28550a2))).map Grid.toRows)
private def box17503_11_gram1196_run24 : Option (Grid 11) := box17503_11_gram1196_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1196_run24_eq : (box17503_11_gram1196_run16.bind (run row17503Orientation.signs 6 0x809490a29052a940a28550a2)) = box17503_11_gram1196_run24 := by decide +kernel

private theorem box17503_11_gram1196_run : box17503_11_gram1195_left.bind (run row17503Orientation.signs 30 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a051989184408184a095809084408184a051a850a8a081) = box17503_11_gram1196_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a051989184408184a095809084408184a051a850a8a081 box17503_11_gram1196_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a0519891844081 box17503_11_gram1196_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0 box17503_11_gram1196_run16_eq (box17503_11_gram1196_run24_eq)))

def box17503_11_gram1196 : Tree 11 := .close 30 0x809490a29052a940a28550a29582905292a1a98182a021a0a28582a0a285918482a0a25184a051989184408184a095809084408184a051a850a8a081
private theorem box17503_11_gram1196_checked : box17503_11_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1195_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1196_run (by decide +kernel)

private def box17503_11_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1195_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram1197_run0 : Option (Grid 11) := box17503_11_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1197_run0_eq : (box17503_11_gram1195_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1197_run0 := by decide +kernel

private theorem box17503_11_gram1197_run : box17503_11_gram1195_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1197_run0 :=
  box17503_11_gram1197_run0_eq

private def box17503_11_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1197_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1197_left : Option (Grid 11) := box17503_11_gram1197_leftRows.map Grid.ofRows
private theorem box17503_11_gram1197_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1197_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1197_left := by decide +kernel

private def box17503_11_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1197_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1197_right : Option (Grid 11) := box17503_11_gram1197_rightRows.map Grid.ofRows
private theorem box17503_11_gram1197_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1197_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1197_right := by decide +kernel

private def box17503_11_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1197_left.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1938143814081a25184a053a851a850a8))).map Grid.toRows)
private def box17503_11_gram1198_run0 : Option (Grid 11) := box17503_11_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1198_run0_eq : (box17503_11_gram1197_left.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1938143814081a25184a053a851a850a8)) = box17503_11_gram1198_run0 := by decide +kernel

private def box17503_11_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1198_run0.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1))).map Grid.toRows)
private def box17503_11_gram1198_run8 : Option (Grid 11) := box17503_11_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1198_run8_eq : (box17503_11_gram1198_run0.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1)) = box17503_11_gram1198_run8 := by decide +kernel

private def box17503_11_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1198_run8.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a9419180905292a121a0a980a285))).map Grid.toRows)
private def box17503_11_gram1198_run16 : Option (Grid 11) := box17503_11_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1198_run16_eq : (box17503_11_gram1198_run8.bind (run row17503Orientation.signs 8 0xa092905295a192a19081a9419180905292a121a0a980a285)) = box17503_11_gram1198_run16 := by decide +kernel

private def box17503_11_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1198_run16.bind (run row17503Orientation.signs 4 0xa092905295a192a1))).map Grid.toRows)
private def box17503_11_gram1198_run24 : Option (Grid 11) := box17503_11_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1198_run24_eq : (box17503_11_gram1198_run16.bind (run row17503Orientation.signs 4 0xa092905295a192a1)) = box17503_11_gram1198_run24 := by decide +kernel

private theorem box17503_11_gram1198_run : box17503_11_gram1197_left.bind (run row17503Orientation.signs 28 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1938143814081a25184a053a851a850a8) = box17503_11_gram1198_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1938143814081a25184a053a851a850a8 box17503_11_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1 box17503_11_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa092905295a192a19081a9419180905292a121a0a980a285 box17503_11_gram1198_run16_eq (box17503_11_gram1198_run24_eq)))

def box17503_11_gram1198 : Tree 11 := .close 28 0xa092905295a192a19081a9419180905292a121a0a980a28591849084954384a082a0a28582a054a1938143814081a25184a053a851a850a8
private theorem box17503_11_gram1198_checked : box17503_11_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1197_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1198_run (by decide +kernel)

private def box17503_11_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1197_right.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a0a285918484a082a095804081a251215051a850a89084a08184a0))).map Grid.toRows)
private def box17503_11_gram1199_run0 : Option (Grid 11) := box17503_11_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1199_run0_eq : (box17503_11_gram1197_right.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a0a285918484a082a095804081a251215051a850a89084a08184a0)) = box17503_11_gram1199_run0 := by decide +kernel

private def box17503_11_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1199_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a0a285918484a082a09580))).map Grid.toRows)
private def box17503_11_gram1199_run8 : Option (Grid 11) := box17503_11_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1199_run8_eq : (box17503_11_gram1199_run0.bind (run row17503Orientation.signs 8 0x4098905292a1a981408121a0a285918484a082a09580)) = box17503_11_gram1199_run8 := by decide +kernel

private def box17503_11_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1199_run8.bind (run row17503Orientation.signs 3 0x4098905292a1))).map Grid.toRows)
private def box17503_11_gram1199_run16 : Option (Grid 11) := box17503_11_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1199_run16_eq : (box17503_11_gram1199_run8.bind (run row17503Orientation.signs 3 0x4098905292a1)) = box17503_11_gram1199_run16 := by decide +kernel

private theorem box17503_11_gram1199_run : box17503_11_gram1197_right.bind (run row17503Orientation.signs 19 0x4098905292a1a981408121a0a285918484a082a095804081a251215051a850a89084a08184a0) = box17503_11_gram1199_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4098905292a1a981408121a0a285918484a082a095804081a251215051a850a89084a08184a0 box17503_11_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4098905292a1a981408121a0a285918484a082a09580 box17503_11_gram1199_run8_eq (box17503_11_gram1199_run16_eq))

def box17503_11_gram1199 : Tree 11 := .close 19 0x4098905292a1a981408121a0a285918484a082a095804081a251215051a850a89084a08184a0
private theorem box17503_11_gram1199_checked : box17503_11_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1197_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1199_run (by decide +kernel)

def box17503_11_gram1197 : Tree 11 := .split 1 0xa041 8 10 (-87089276379344) box17503_11_gram1198 box17503_11_gram1199
private theorem box17503_11_gram1197_checked : box17503_11_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1197_run box17503_11_gram1197_left_eq box17503_11_gram1197_right_eq box17503_11_gram1198_checked box17503_11_gram1199_checked

def box17503_11_gram1195 : Tree 11 := .split 10 0x40819041918484a0a0814081a08384a1a3818031 1 10 (136994537865100) box17503_11_gram1196 box17503_11_gram1197
private theorem box17503_11_gram1195_checked : box17503_11_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1194_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1195_run box17503_11_gram1195_left_eq box17503_11_gram1195_right_eq box17503_11_gram1196_checked box17503_11_gram1197_checked

private def box17503_11_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1194_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1200_run0 : Option (Grid 11) := box17503_11_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1200_run0_eq : (box17503_11_gram1194_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1200_run0 := by decide +kernel

private theorem box17503_11_gram1200_run : box17503_11_gram1194_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1200_run0 :=
  box17503_11_gram1200_run0_eq

private def box17503_11_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1200_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1200_left : Option (Grid 11) := box17503_11_gram1200_leftRows.map Grid.ofRows
private theorem box17503_11_gram1200_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1200_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1200_left := by decide +kernel

private def box17503_11_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1200_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1200_right : Option (Grid 11) := box17503_11_gram1200_rightRows.map Grid.ofRows
private theorem box17503_11_gram1200_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1200_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1200_right := by decide +kernel

private def box17503_11_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1200_left.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_11_gram1201_run0 : Option (Grid 11) := box17503_11_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1201_run0_eq : (box17503_11_gram1200_left.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_11_gram1201_run0 := by decide +kernel

private theorem box17503_11_gram1201_run : box17503_11_gram1200_left.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_11_gram1201_run0 :=
  box17503_11_gram1201_run0_eq

private def box17503_11_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1201_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1201_left : Option (Grid 11) := box17503_11_gram1201_leftRows.map Grid.ofRows
private theorem box17503_11_gram1201_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1201_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1201_left := by decide +kernel

private def box17503_11_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1201_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1201_right : Option (Grid 11) := box17503_11_gram1201_rightRows.map Grid.ofRows
private theorem box17503_11_gram1201_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1201_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1201_right := by decide +kernel

private def box17503_11_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1201_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_11_gram1202_run0 : Option (Grid 11) := box17503_11_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1202_run0_eq : (box17503_11_gram1201_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081)) = box17503_11_gram1202_run0 := by decide +kernel

private def box17503_11_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1202_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1202_run8 : Option (Grid 11) := box17503_11_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1202_run8_eq : (box17503_11_gram1202_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1202_run8 := by decide +kernel

private theorem box17503_11_gram1202_run : box17503_11_gram1201_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081) = box17503_11_gram1202_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081 box17503_11_gram1202_run0_eq (box17503_11_gram1202_run8_eq)

private def box17503_11_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1202_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1202_left : Option (Grid 11) := box17503_11_gram1202_leftRows.map Grid.ofRows
private theorem box17503_11_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1202_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1202_left := by decide +kernel

private def box17503_11_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1202_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1202_right : Option (Grid 11) := box17503_11_gram1202_rightRows.map Grid.ofRows
private theorem box17503_11_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1202_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1202_right := by decide +kernel

private def box17503_11_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1202_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a891849083954384a193814381a081))).map Grid.toRows)
private def box17503_11_gram1203_run0 : Option (Grid 11) := box17503_11_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1203_run0_eq : (box17503_11_gram1202_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a891849083954384a193814381a081)) = box17503_11_gram1203_run0 := by decide +kernel

private def box17503_11_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1203_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_11_gram1203_run8 : Option (Grid 11) := box17503_11_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1203_run8_eq : (box17503_11_gram1203_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_11_gram1203_run8 := by decide +kernel

private theorem box17503_11_gram1203_run : box17503_11_gram1202_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a891849083954384a193814381a081) = box17503_11_gram1203_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a891849083954384a193814381a081 box17503_11_gram1203_run0_eq (box17503_11_gram1203_run8_eq)

def box17503_11_gram1203 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a891849083954384a193814381a081
private theorem box17503_11_gram1203_checked : box17503_11_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1202_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1203_run (by decide +kernel)

private def box17503_11_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1202_right.bind (run row17503Orientation.signs 8 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a49184954384a193814381a08140818031))).map Grid.toRows)
private def box17503_11_gram1204_run0 : Option (Grid 11) := box17503_11_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1204_run0_eq : (box17503_11_gram1202_right.bind (run row17503Orientation.signs 8 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a49184954384a193814381a08140818031)) = box17503_11_gram1204_run0 := by decide +kernel

private def box17503_11_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1204_run0.bind (run row17503Orientation.signs 8 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a4))).map Grid.toRows)
private def box17503_11_gram1204_run8 : Option (Grid 11) := box17503_11_gram1204_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1204_run8_eq : (box17503_11_gram1204_run0.bind (run row17503Orientation.signs 8 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a4)) = box17503_11_gram1204_run8 := by decide +kernel

private def box17503_11_gram1204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1204_run8.bind (run row17503Orientation.signs 8 0x90a2a0929081a9419180a28591a29052))).map Grid.toRows)
private def box17503_11_gram1204_run16 : Option (Grid 11) := box17503_11_gram1204_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1204_run16_eq : (box17503_11_gram1204_run8.bind (run row17503Orientation.signs 8 0x90a2a0929081a9419180a28591a29052)) = box17503_11_gram1204_run16 := by decide +kernel

private theorem box17503_11_gram1204_run : box17503_11_gram1202_right.bind (run row17503Orientation.signs 24 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a49184954384a193814381a08140818031) = box17503_11_gram1204_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a49184954384a193814381a08140818031 box17503_11_gram1204_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a4 box17503_11_gram1204_run8_eq (box17503_11_gram1204_run16_eq))

def box17503_11_gram1204 : Tree 11 := .close 24 0x90a2a0929081a9419180a28591a2905292a190a1a98182a021a091a850a890a49184954384a193814381a08140818031
private theorem box17503_11_gram1204_checked : box17503_11_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1202_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1204_run (by decide +kernel)

def box17503_11_gram1202 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a081 1 8 (138831440114157) box17503_11_gram1203 box17503_11_gram1204
private theorem box17503_11_gram1202_checked : box17503_11_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1201_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1202_run box17503_11_gram1202_left_eq box17503_11_gram1202_right_eq box17503_11_gram1203_checked box17503_11_gram1204_checked

private def box17503_11_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1201_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a140a1a081))).map Grid.toRows)
private def box17503_11_gram1205_run0 : Option (Grid 11) := box17503_11_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1205_run0_eq : (box17503_11_gram1201_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a140a1a081)) = box17503_11_gram1205_run0 := by decide +kernel

private def box17503_11_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1205_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a054a1))).map Grid.toRows)
private def box17503_11_gram1205_run8 : Option (Grid 11) := box17503_11_gram1205_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1205_run8_eq : (box17503_11_gram1205_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a054a1)) = box17503_11_gram1205_run8 := by decide +kernel

private theorem box17503_11_gram1205_run : box17503_11_gram1201_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a140a1a081) = box17503_11_gram1205_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a140a1a081 box17503_11_gram1205_run0_eq (box17503_11_gram1205_run8_eq)

private def box17503_11_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1205_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1205_left : Option (Grid 11) := box17503_11_gram1205_leftRows.map Grid.ofRows
private theorem box17503_11_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1205_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1205_left := by decide +kernel

private def box17503_11_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1205_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1205_right : Option (Grid 11) := box17503_11_gram1205_rightRows.map Grid.ofRows
private theorem box17503_11_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1205_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1205_right := by decide +kernel

private def box17503_11_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1205_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram1206_run0 : Option (Grid 11) := box17503_11_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1206_run0_eq : (box17503_11_gram1205_left.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0958050a89184908484a1a08140818031)) = box17503_11_gram1206_run0 := by decide +kernel

private def box17503_11_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1206_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a98121a0))).map Grid.toRows)
private def box17503_11_gram1206_run8 : Option (Grid 11) := box17503_11_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1206_run8_eq : (box17503_11_gram1206_run0.bind (run row17503Orientation.signs 5 0x8094905292a1a98121a0)) = box17503_11_gram1206_run8 := by decide +kernel

private theorem box17503_11_gram1206_run : box17503_11_gram1205_left.bind (run row17503Orientation.signs 13 0x8094905292a1a98121a0958050a89184908484a1a08140818031) = box17503_11_gram1206_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905292a1a98121a0958050a89184908484a1a08140818031 box17503_11_gram1206_run0_eq (box17503_11_gram1206_run8_eq)

def box17503_11_gram1206 : Tree 11 := .close 13 0x8094905292a1a98121a0958050a89184908484a1a08140818031
private theorem box17503_11_gram1206_checked : box17503_11_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1205_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1206_run (by decide +kernel)

private def box17503_11_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1205_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1207_run0 : Option (Grid 11) := box17503_11_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1207_run0_eq : (box17503_11_gram1205_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_11_gram1207_run0 := by decide +kernel

private def box17503_11_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1207_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_11_gram1207_run8 : Option (Grid 11) := box17503_11_gram1207_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1207_run8_eq : (box17503_11_gram1207_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_11_gram1207_run8 := by decide +kernel

private theorem box17503_11_gram1207_run : box17503_11_gram1205_right.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031) = box17503_11_gram1207_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031 box17503_11_gram1207_run0_eq (box17503_11_gram1207_run8_eq)

def box17503_11_gram1207 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_11_gram1207_checked : box17503_11_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1205_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1207_run (by decide +kernel)

def box17503_11_gram1205 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a054a1a251904153a851a8918484a140a1a081 1 8 (138831440114157) box17503_11_gram1206 box17503_11_gram1207
private theorem box17503_11_gram1205_checked : box17503_11_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1201_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1205_run box17503_11_gram1205_left_eq box17503_11_gram1205_right_eq box17503_11_gram1206_checked box17503_11_gram1207_checked

def box17503_11_gram1201 : Tree 11 := .split 2 0xa083a381 8 10 (-87089276379344) box17503_11_gram1202 box17503_11_gram1205
private theorem box17503_11_gram1201_checked : box17503_11_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1200_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1201_run box17503_11_gram1201_left_eq box17503_11_gram1201_right_eq box17503_11_gram1202_checked box17503_11_gram1205_checked

private def box17503_11_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1200_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_11_gram1208_run0 : Option (Grid 11) := box17503_11_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1208_run0_eq : (box17503_11_gram1200_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_11_gram1208_run0 := by decide +kernel

private theorem box17503_11_gram1208_run : box17503_11_gram1200_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_11_gram1208_run0 :=
  box17503_11_gram1208_run0_eq

private def box17503_11_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1208_run0 0 0 8 10 (-87089276379344) false).map Grid.toRows)
private def box17503_11_gram1208_left : Option (Grid 11) := box17503_11_gram1208_leftRows.map Grid.ofRows
private theorem box17503_11_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1208_run0 0 0 8 10 (-87089276379344) false = box17503_11_gram1208_left := by decide +kernel

private def box17503_11_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1208_run0 0 0 8 10 (-87089276379344) true).map Grid.toRows)
private def box17503_11_gram1208_right : Option (Grid 11) := box17503_11_gram1208_rightRows.map Grid.ofRows
private theorem box17503_11_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1208_run0 0 0 8 10 (-87089276379344) true = box17503_11_gram1208_right := by decide +kernel

private def box17503_11_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1208_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8))).map Grid.toRows)
private def box17503_11_gram1209_run0 : Option (Grid 11) := box17503_11_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1209_run0_eq : (box17503_11_gram1208_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8)) = box17503_11_gram1209_run0 := by decide +kernel

private theorem box17503_11_gram1209_run : box17503_11_gram1208_left.bind (run row17503Orientation.signs 5 0x90319381a25191a851a8) = box17503_11_gram1209_run0 :=
  box17503_11_gram1209_run0_eq

private def box17503_11_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1209_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1209_left : Option (Grid 11) := box17503_11_gram1209_leftRows.map Grid.ofRows
private theorem box17503_11_gram1209_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1209_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1209_left := by decide +kernel

private def box17503_11_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1209_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1209_right : Option (Grid 11) := box17503_11_gram1209_rightRows.map Grid.ofRows
private theorem box17503_11_gram1209_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1209_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1209_right := by decide +kernel

private def box17503_11_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1209_left.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1210_run0 : Option (Grid 11) := box17503_11_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1210_run0_eq : (box17503_11_gram1209_left.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031)) = box17503_11_gram1210_run0 := by decide +kernel

private def box17503_11_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1210_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a8))).map Grid.toRows)
private def box17503_11_gram1210_run8 : Option (Grid 11) := box17503_11_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1210_run8_eq : (box17503_11_gram1210_run0.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a8)) = box17503_11_gram1210_run8 := by decide +kernel

private def box17503_11_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1210_run8.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a285905292a182a021a0a285))).map Grid.toRows)
private def box17503_11_gram1210_run16 : Option (Grid 11) := box17503_11_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1210_run16_eq : (box17503_11_gram1210_run8.bind (run row17503Orientation.signs 8 0x90a2a09292a19081a9419180a285905292a182a021a0a285)) = box17503_11_gram1210_run16 := by decide +kernel

private def box17503_11_gram1210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1210_run16.bind (run row17503Orientation.signs 4 0x90a2a09292a19081))).map Grid.toRows)
private def box17503_11_gram1210_run24 : Option (Grid 11) := box17503_11_gram1210_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1210_run24_eq : (box17503_11_gram1210_run16.bind (run row17503Orientation.signs 4 0x90a2a09292a19081)) = box17503_11_gram1210_run24 := by decide +kernel

private theorem box17503_11_gram1210_run : box17503_11_gram1209_left.bind (run row17503Orientation.signs 28 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031) = box17503_11_gram1210_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031 box17503_11_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a8 box17503_11_gram1210_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a09292a19081a9419180a285905292a182a021a0a285 box17503_11_gram1210_run16_eq (box17503_11_gram1210_run24_eq)))

def box17503_11_gram1210 : Tree 11 := .close 28 0x90a2a09292a19081a9419180a285905292a182a021a0a285a943954354a19381438182a053a850a89184908484a140a1a981a381a0818031
private theorem box17503_11_gram1210_checked : box17503_11_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1209_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1210_run (by decide +kernel)

private def box17503_11_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1209_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1211_run0 : Option (Grid 11) := box17503_11_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1211_run0_eq : (box17503_11_gram1209_right.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031)) = box17503_11_gram1211_run0 := by decide +kernel

private def box17503_11_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1211_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a0))).map Grid.toRows)
private def box17503_11_gram1211_run8 : Option (Grid 11) := box17503_11_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1211_run8_eq : (box17503_11_gram1211_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a0)) = box17503_11_gram1211_run8 := by decide +kernel

private def box17503_11_gram1211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1211_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1908121a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1211_run16 : Option (Grid 11) := box17503_11_gram1211_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1211_run16_eq : (box17503_11_gram1211_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180905292a1908121a0a28582a0)) = box17503_11_gram1211_run16 := by decide +kernel

private def box17503_11_gram1211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1211_run16.bind (run row17503Orientation.signs 2 0x809490a2))).map Grid.toRows)
private def box17503_11_gram1211_run24 : Option (Grid 11) := box17503_11_gram1211_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1211_run24_eq : (box17503_11_gram1211_run16.bind (run row17503Orientation.signs 2 0x809490a2)) = box17503_11_gram1211_run24 := by decide +kernel

private theorem box17503_11_gram1211_run : box17503_11_gram1209_right.bind (run row17503Orientation.signs 26 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031) = box17503_11_gram1211_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031 box17503_11_gram1211_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a0 box17503_11_gram1211_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x809490a2a9419180905292a1908121a0a28582a0 box17503_11_gram1211_run16_eq (box17503_11_gram1211_run24_eq)))

def box17503_11_gram1211 : Tree 11 := .close 26 0x809490a2a9419180905292a1908121a0a28582a0a285a943954354a193814381408182a053a891a850a884a1a981a381a0818031
private theorem box17503_11_gram1211_checked : box17503_11_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1209_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1211_run (by decide +kernel)

def box17503_11_gram1209 : Tree 11 := .split 5 0x90319381a25191a851a8 1 8 (138831440114157) box17503_11_gram1210 box17503_11_gram1211
private theorem box17503_11_gram1209_checked : box17503_11_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1208_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1209_run box17503_11_gram1209_left_eq box17503_11_gram1209_right_eq box17503_11_gram1210_checked box17503_11_gram1211_checked

private def box17503_11_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1208_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram1212_run0 : Option (Grid 11) := box17503_11_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1212_run0_eq : (box17503_11_gram1208_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a8a381a081)) = box17503_11_gram1212_run0 := by decide +kernel

private def box17503_11_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1212_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1212_run8 : Option (Grid 11) := box17503_11_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1212_run8_eq : (box17503_11_gram1212_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1212_run8 := by decide +kernel

private theorem box17503_11_gram1212_run : box17503_11_gram1208_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a054a1a25153a851a8a381a081) = box17503_11_gram1212_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a054a1a25153a851a8a381a081 box17503_11_gram1212_run0_eq (box17503_11_gram1212_run8_eq)

private def box17503_11_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1212_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1212_left : Option (Grid 11) := box17503_11_gram1212_leftRows.map Grid.ofRows
private theorem box17503_11_gram1212_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1212_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1212_left := by decide +kernel

private def box17503_11_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1212_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1212_right : Option (Grid 11) := box17503_11_gram1212_rightRows.map Grid.ofRows
private theorem box17503_11_gram1212_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1212_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1212_right := by decide +kernel

private def box17503_11_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1212_left.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_11_gram1213_run0 : Option (Grid 11) := box17503_11_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1213_run0_eq : (box17503_11_gram1212_left.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083954384a1a38193814381a08140818031)) = box17503_11_gram1213_run0 := by decide +kernel

private def box17503_11_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1213_run0.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083))).map Grid.toRows)
private def box17503_11_gram1213_run8 : Option (Grid 11) := box17503_11_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1213_run8_eq : (box17503_11_gram1213_run0.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083)) = box17503_11_gram1213_run8 := by decide +kernel

private def box17503_11_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1213_run8.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543905254a192a1a9819381438190814081))).map Grid.toRows)
private def box17503_11_gram1213_run16 : Option (Grid 11) := box17503_11_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1213_run16_eq : (box17503_11_gram1213_run8.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543905254a192a1a9819381438190814081)) = box17503_11_gram1213_run16 := by decide +kernel

private def box17503_11_gram1213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1213_run16.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543))).map Grid.toRows)
private def box17503_11_gram1213_run24 : Option (Grid 11) := box17503_11_gram1213_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1213_run24_eq : (box17503_11_gram1213_run16.bind (run row17503Orientation.signs 8 0xa0929052a042a940a9204298a28592859543)) = box17503_11_gram1213_run24 := by decide +kernel

private def box17503_11_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1213_run24.bind (run row17503Orientation.signs 1 0xa092))).map Grid.toRows)
private def box17503_11_gram1213_run32 : Option (Grid 11) := box17503_11_gram1213_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1213_run32_eq : (box17503_11_gram1213_run24.bind (run row17503Orientation.signs 1 0xa092)) = box17503_11_gram1213_run32 := by decide +kernel

private theorem box17503_11_gram1213_run : box17503_11_gram1212_left.bind (run row17503Orientation.signs 33 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083954384a1a38193814381a08140818031) = box17503_11_gram1213_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083954384a1a38193814381a08140818031 box17503_11_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083 box17503_11_gram1213_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa0929052a042a940a9204298a28592859543905254a192a1a9819381438190814081 box17503_11_gram1213_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa0929052a042a940a9204298a28592859543 box17503_11_gram1213_run24_eq (box17503_11_gram1213_run32_eq))))

def box17503_11_gram1213 : Tree 11 := .close 33 0xa0929052a042a940a9204298a28592859543905254a192a1a981938143819081408182a021a053a851a850a8918490849083954384a1a38193814381a08140818031
private theorem box17503_11_gram1213_checked : box17503_11_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1212_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1213_run (by decide +kernel)

private def box17503_11_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1212_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1214_run0 : Option (Grid 11) := box17503_11_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1214_run0_eq : (box17503_11_gram1212_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031)) = box17503_11_gram1214_run0 := by decide +kernel

private def box17503_11_gram1214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1214_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_11_gram1214_run8 : Option (Grid 11) := box17503_11_gram1214_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1214_run8_eq : (box17503_11_gram1214_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954354a1a98193814381408182a0)) = box17503_11_gram1214_run8 := by decide +kernel

private def box17503_11_gram1214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1214_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285))).map Grid.toRows)
private def box17503_11_gram1214_run16 : Option (Grid 11) := box17503_11_gram1214_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1214_run16_eq : (box17503_11_gram1214_run8.bind (run row17503Orientation.signs 5 0x809490a29052a2859285)) = box17503_11_gram1214_run16 := by decide +kernel

private theorem box17503_11_gram1214_run : box17503_11_gram1212_right.bind (run row17503Orientation.signs 21 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031) = box17503_11_gram1214_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031 box17503_11_gram1214_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a29052a2859285a943954354a1a98193814381408182a0 box17503_11_gram1214_run8_eq (box17503_11_gram1214_run16_eq))

def box17503_11_gram1214 : Tree 11 := .close 21 0x809490a29052a2859285a943954354a1a98193814381408182a053a891a851a850a884a1a381a0818031
private theorem box17503_11_gram1214_checked : box17503_11_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1212_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1214_run (by decide +kernel)

def box17503_11_gram1212 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a054a1a25153a851a8a381a081 1 8 (138831440114157) box17503_11_gram1213 box17503_11_gram1214
private theorem box17503_11_gram1212_checked : box17503_11_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1208_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1212_run box17503_11_gram1212_left_eq box17503_11_gram1212_right_eq box17503_11_gram1213_checked box17503_11_gram1214_checked

def box17503_11_gram1208 : Tree 11 := .split 2 0x91a451a4 8 10 (-87089276379344) box17503_11_gram1209 box17503_11_gram1212
private theorem box17503_11_gram1208_checked : box17503_11_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1200_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1208_run box17503_11_gram1208_left_eq box17503_11_gram1208_right_eq box17503_11_gram1209_checked box17503_11_gram1212_checked

def box17503_11_gram1200 : Tree 11 := .split 1 0x8031 1 10 (136994537865100) box17503_11_gram1201 box17503_11_gram1208
private theorem box17503_11_gram1200_checked : box17503_11_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1194_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1200_run box17503_11_gram1200_left_eq box17503_11_gram1200_right_eq box17503_11_gram1201_checked box17503_11_gram1208_checked

def box17503_11_gram1194 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1195 box17503_11_gram1200
private theorem box17503_11_gram1194_checked : box17503_11_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1193_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1194_run box17503_11_gram1194_left_eq box17503_11_gram1194_right_eq box17503_11_gram1195_checked box17503_11_gram1200_checked

private theorem box17503_11_gram1215_run : box17503_11_gram1193_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1193_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1193_right

private def box17503_11_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1193_right 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1215_left : Option (Grid 11) := box17503_11_gram1215_leftRows.map Grid.ofRows
private theorem box17503_11_gram1215_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1193_right 0 0 1 8 (126722505192529) false = box17503_11_gram1215_left := by decide +kernel

private def box17503_11_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1193_right 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1215_right : Option (Grid 11) := box17503_11_gram1215_rightRows.map Grid.ofRows
private theorem box17503_11_gram1215_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1193_right 0 0 1 8 (126722505192529) true = box17503_11_gram1215_right := by decide +kernel

private def box17503_11_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1215_left.bind (run row17503Orientation.signs 6 0x9041918484a040a1a0818031))).map Grid.toRows)
private def box17503_11_gram1216_run0 : Option (Grid 11) := box17503_11_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1216_run0_eq : (box17503_11_gram1215_left.bind (run row17503Orientation.signs 6 0x9041918484a040a1a0818031)) = box17503_11_gram1216_run0 := by decide +kernel

private theorem box17503_11_gram1216_run : box17503_11_gram1215_left.bind (run row17503Orientation.signs 6 0x9041918484a040a1a0818031) = box17503_11_gram1216_run0 :=
  box17503_11_gram1216_run0_eq

private def box17503_11_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1216_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1216_left : Option (Grid 11) := box17503_11_gram1216_leftRows.map Grid.ofRows
private theorem box17503_11_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1216_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1216_left := by decide +kernel

private def box17503_11_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1216_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1216_right : Option (Grid 11) := box17503_11_gram1216_rightRows.map Grid.ofRows
private theorem box17503_11_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1216_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1216_right := by decide +kernel

private def box17503_11_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1216_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a2859184938184a082a04081a25151a850a8a381a081))).map Grid.toRows)
private def box17503_11_gram1217_run0 : Option (Grid 11) := box17503_11_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1217_run0_eq : (box17503_11_gram1216_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a2859184938184a082a04081a25151a850a8a381a081)) = box17503_11_gram1217_run0 := by decide +kernel

private def box17503_11_gram1217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1217_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a28591849381))).map Grid.toRows)
private def box17503_11_gram1217_run8 : Option (Grid 11) := box17503_11_gram1217_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1217_run8_eq : (box17503_11_gram1217_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a28591849381)) = box17503_11_gram1217_run8 := by decide +kernel

private def box17503_11_gram1217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1217_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a09580324043104298a285938143819081))).map Grid.toRows)
private def box17503_11_gram1217_run16 : Option (Grid 11) := box17503_11_gram1217_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1217_run16_eq : (box17503_11_gram1217_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a09580324043104298a285938143819081)) = box17503_11_gram1217_run16 := by decide +kernel

private def box17503_11_gram1217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1217_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a0))).map Grid.toRows)
private def box17503_11_gram1217_run24 : Option (Grid 11) := box17503_11_gram1217_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1217_run24_eq : (box17503_11_gram1217_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939052923142a021a0)) = box17503_11_gram1217_run24 := by decide +kernel

private theorem box17503_11_gram1217_run : box17503_11_gram1216_left.bind (run row17503Orientation.signs 32 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a2859184938184a082a04081a25151a850a8a381a081) = box17503_11_gram1217_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a2859184938184a082a04081a25151a850a8a381a081 box17503_11_gram1217_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a28591849381 box17503_11_gram1217_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4210409821a442939052923142a021a09580324043104298a285938143819081 box17503_11_gram1217_run16_eq (box17503_11_gram1217_run24_eq)))

def box17503_11_gram1217 : Tree 11 := .close 32 0x4210409821a442939052923142a021a09580324043104298a2859381438190814081923182a042a032a0a2859184938184a082a04081a25151a850a8a381a081
private theorem box17503_11_gram1217_checked : box17503_11_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1216_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1217_run (by decide +kernel)

private def box17503_11_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1216_right.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a2859184408184a082a04081a25151a850a851a4a041))).map Grid.toRows)
private def box17503_11_gram1218_run0 : Option (Grid 11) := box17503_11_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1218_run0_eq : (box17503_11_gram1216_right.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a2859184408184a082a04081a25151a850a851a4a041)) = box17503_11_gram1218_run0 := by decide +kernel

private def box17503_11_gram1218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1218_run0.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a28591844081))).map Grid.toRows)
private def box17503_11_gram1218_run8 : Option (Grid 11) := box17503_11_gram1218_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1218_run8_eq : (box17503_11_gram1218_run0.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a28591844081)) = box17503_11_gram1218_run8 := by decide +kernel

private def box17503_11_gram1218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1218_run8.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081))).map Grid.toRows)
private def box17503_11_gram1218_run16 : Option (Grid 11) := box17503_11_gram1218_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1218_run16_eq : (box17503_11_gram1218_run8.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081)) = box17503_11_gram1218_run16 := by decide +kernel

private def box17503_11_gram1218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1218_run16.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a8))).map Grid.toRows)
private def box17503_11_gram1218_run24 : Option (Grid 11) := box17503_11_gram1218_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1218_run24_eq : (box17503_11_gram1218_run16.bind (run row17503Orientation.signs 8 0x841040989052923121a095803240431032a8)) = box17503_11_gram1218_run24 := by decide +kernel

private def box17503_11_gram1218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1218_run24.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_11_gram1218_run32 : Option (Grid 11) := box17503_11_gram1218_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1218_run32_eq : (box17503_11_gram1218_run24.bind (run row17503Orientation.signs 1 0x8410)) = box17503_11_gram1218_run32 := by decide +kernel

private theorem box17503_11_gram1218_run : box17503_11_gram1216_right.bind (run row17503Orientation.signs 33 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a2859184408184a082a04081a25151a850a851a4a041) = box17503_11_gram1218_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a2859184408184a082a04081a25151a850a851a4a041 box17503_11_gram1218_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a28591844081 box17503_11_gram1218_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081 box17503_11_gram1218_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x841040989052923121a095803240431032a8 box17503_11_gram1218_run24_eq (box17503_11_gram1218_run32_eq))))

def box17503_11_gram1218 : Tree 11 := .close 33 0x841040989052923121a095803240431032a84298a285918492a1a981938143819081408184a082a042a021a0a2859184408184a082a04081a25151a850a851a4a041
private theorem box17503_11_gram1218_checked : box17503_11_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1216_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1218_run (by decide +kernel)

def box17503_11_gram1216 : Tree 11 := .split 6 0x9041918484a040a1a0818031 1 10 (136994537865100) box17503_11_gram1217 box17503_11_gram1218
private theorem box17503_11_gram1216_checked : box17503_11_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1215_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1216_run box17503_11_gram1216_left_eq box17503_11_gram1216_right_eq box17503_11_gram1217_checked box17503_11_gram1218_checked

private def box17503_11_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1215_right.bind (run row17503Orientation.signs 3 0xa081a0838031))).map Grid.toRows)
private def box17503_11_gram1219_run0 : Option (Grid 11) := box17503_11_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1219_run0_eq : (box17503_11_gram1215_right.bind (run row17503Orientation.signs 3 0xa081a0838031)) = box17503_11_gram1219_run0 := by decide +kernel

private theorem box17503_11_gram1219_run : box17503_11_gram1215_right.bind (run row17503Orientation.signs 3 0xa081a0838031) = box17503_11_gram1219_run0 :=
  box17503_11_gram1219_run0_eq

private def box17503_11_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1219_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1219_left : Option (Grid 11) := box17503_11_gram1219_leftRows.map Grid.ofRows
private theorem box17503_11_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1219_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1219_left := by decide +kernel

private def box17503_11_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1219_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1219_right : Option (Grid 11) := box17503_11_gram1219_rightRows.map Grid.ofRows
private theorem box17503_11_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1219_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1219_right := by decide +kernel

private def box17503_11_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1219_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0425154a1a25151a884a1a081))).map Grid.toRows)
private def box17503_11_gram1220_run0 : Option (Grid 11) := box17503_11_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1220_run0_eq : (box17503_11_gram1219_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0425154a1a25151a884a1a081)) = box17503_11_gram1220_run0 := by decide +kernel

private def box17503_11_gram1220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1220_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1220_run8 : Option (Grid 11) := box17503_11_gram1220_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1220_run8_eq : (box17503_11_gram1220_run0.bind (run row17503Orientation.signs 6 0xa28582a0a28582a0a28582a0)) = box17503_11_gram1220_run8 := by decide +kernel

private theorem box17503_11_gram1220_run : box17503_11_gram1219_left.bind (run row17503Orientation.signs 14 0xa28582a0a28582a0a28582a0a28582a0425154a1a25151a884a1a081) = box17503_11_gram1220_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa28582a0a28582a0a28582a0a28582a0425154a1a25151a884a1a081 box17503_11_gram1220_run0_eq (box17503_11_gram1220_run8_eq)

private def box17503_11_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1220_run8 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1220_left : Option (Grid 11) := box17503_11_gram1220_leftRows.map Grid.ofRows
private theorem box17503_11_gram1220_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1220_run8 0 0 8 10 (-62136645636466) false = box17503_11_gram1220_left := by decide +kernel

private def box17503_11_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1220_run8 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1220_right : Option (Grid 11) := box17503_11_gram1220_rightRows.map Grid.ofRows
private theorem box17503_11_gram1220_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1220_run8 0 0 8 10 (-62136645636466) true = box17503_11_gram1220_right := by decide +kernel

private def box17503_11_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1220_left.bind (run row17503Orientation.signs 8 0xa285918484a082a053a8a285a381408182a0))).map Grid.toRows)
private def box17503_11_gram1221_run0 : Option (Grid 11) := box17503_11_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1221_run0_eq : (box17503_11_gram1220_left.bind (run row17503Orientation.signs 8 0xa285918484a082a053a8a285a381408182a0)) = box17503_11_gram1221_run0 := by decide +kernel

private def box17503_11_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1221_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram1221_run8 : Option (Grid 11) := box17503_11_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1221_run8_eq : (box17503_11_gram1221_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram1221_run8 := by decide +kernel

private theorem box17503_11_gram1221_run : box17503_11_gram1220_left.bind (run row17503Orientation.signs 9 0xa285918484a082a053a8a285a381408182a0) = box17503_11_gram1221_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa285918484a082a053a8a285a381408182a0 box17503_11_gram1221_run0_eq (box17503_11_gram1221_run8_eq)

private def box17503_11_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1221_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1221_left : Option (Grid 11) := box17503_11_gram1221_leftRows.map Grid.ofRows
private theorem box17503_11_gram1221_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1221_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1221_left := by decide +kernel

private def box17503_11_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1221_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1221_right : Option (Grid 11) := box17503_11_gram1221_rightRows.map Grid.ofRows
private theorem box17503_11_gram1221_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1221_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1221_right := by decide +kernel

private def box17503_11_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1221_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1222_run0 : Option (Grid 11) := box17503_11_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1222_run0_eq : (box17503_11_gram1221_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_11_gram1222_run0 := by decide +kernel

private def box17503_11_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1222_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0))).map Grid.toRows)
private def box17503_11_gram1222_run8 : Option (Grid 11) := box17503_11_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1222_run8_eq : (box17503_11_gram1222_run0.bind (run row17503Orientation.signs 7 0x809490a2905292a1a981408121a0)) = box17503_11_gram1222_run8 := by decide +kernel

private theorem box17503_11_gram1222_run : box17503_11_gram1221_left.bind (run row17503Orientation.signs 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031) = box17503_11_gram1222_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031 box17503_11_gram1222_run0_eq (box17503_11_gram1222_run8_eq)

def box17503_11_gram1222 : Tree 11 := .close 15 0x809490a2905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_11_gram1222_checked : box17503_11_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1221_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1222_run (by decide +kernel)

private def box17503_11_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1221_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408184a021a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1223_run0 : Option (Grid 11) := box17503_11_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1223_run0_eq : (box17503_11_gram1221_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408184a021a050a89184954384a193814381a0818031)) = box17503_11_gram1223_run0 := by decide +kernel

private def box17503_11_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1223_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408184a021a0))).map Grid.toRows)
private def box17503_11_gram1223_run8 : Option (Grid 11) := box17503_11_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1223_run8_eq : (box17503_11_gram1223_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408184a021a0)) = box17503_11_gram1223_run8 := by decide +kernel

private theorem box17503_11_gram1223_run : box17503_11_gram1221_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1a981408184a021a050a89184954384a193814381a0818031) = box17503_11_gram1223_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a981408184a021a050a89184954384a193814381a0818031 box17503_11_gram1223_run0_eq (box17503_11_gram1223_run8_eq)

def box17503_11_gram1223 : Tree 11 := .close 16 0x809490a2905292a1a981408184a021a050a89184954384a193814381a0818031
private theorem box17503_11_gram1223_checked : box17503_11_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1221_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1223_run (by decide +kernel)

def box17503_11_gram1221 : Tree 11 := .split 9 0xa285918484a082a053a8a285a381408182a0 1 8 (138831440114157) box17503_11_gram1222 box17503_11_gram1223
private theorem box17503_11_gram1221_checked : box17503_11_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1220_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1221_run box17503_11_gram1221_left_eq box17503_11_gram1221_right_eq box17503_11_gram1222_checked box17503_11_gram1223_checked

private def box17503_11_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1220_right.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a051a8a285918484a1a381a081408182a0))).map Grid.toRows)
private def box17503_11_gram1224_run0 : Option (Grid 11) := box17503_11_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1224_run0_eq : (box17503_11_gram1220_right.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a051a8a285918484a1a381a081408182a0)) = box17503_11_gram1224_run0 := by decide +kernel

private def box17503_11_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1224_run0.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a0))).map Grid.toRows)
private def box17503_11_gram1224_run8 : Option (Grid 11) := box17503_11_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1224_run8_eq : (box17503_11_gram1224_run0.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a0)) = box17503_11_gram1224_run8 := by decide +kernel

private def box17503_11_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1224_run8.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1224_run16 : Option (Grid 11) := box17503_11_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1224_run16_eq : (box17503_11_gram1224_run8.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0)) = box17503_11_gram1224_run16 := by decide +kernel

private def box17503_11_gram1224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1224_run16.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a4))).map Grid.toRows)
private def box17503_11_gram1224_run24 : Option (Grid 11) := box17503_11_gram1224_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1224_run24_eq : (box17503_11_gram1224_run16.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a4)) = box17503_11_gram1224_run24 := by decide +kernel

private def box17503_11_gram1224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1224_run24.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3))).map Grid.toRows)
private def box17503_11_gram1224_run32 : Option (Grid 11) := box17503_11_gram1224_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1224_run32_eq : (box17503_11_gram1224_run24.bind (run row17503Orientation.signs 8 0x91839342324042989276978187a172a187a5a28575a175a887a3)) = box17503_11_gram1224_run32 := by decide +kernel

private def box17503_11_gram1224_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1224_run32.bind (run row17503Orientation.signs 5 0x91839342324042989276))).map Grid.toRows)
private def box17503_11_gram1224_run40 : Option (Grid 11) := box17503_11_gram1224_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1224_run40_eq : (box17503_11_gram1224_run32.bind (run row17503Orientation.signs 5 0x91839342324042989276)) = box17503_11_gram1224_run40 := by decide +kernel

private theorem box17503_11_gram1224_run : box17503_11_gram1220_right.bind (run row17503Orientation.signs 45 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a051a8a285918484a1a381a081408182a0) = box17503_11_gram1224_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a051a8a285918484a1a381a081408182a0 box17503_11_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a0 box17503_11_gram1224_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0 box17503_11_gram1224_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a4 box17503_11_gram1224_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x91839342324042989276978187a172a187a5a28575a175a887a3 box17503_11_gram1224_run32_eq (box17503_11_gram1224_run40_eq)))))

def box17503_11_gram1224 : Tree 11 := .close 45 0x91839342324042989276978187a172a187a5a28575a175a887a3924342a19381a32182a021a0321021a491844298a28584a082a021a0a28582a0a28592a1a9814381408184a082a021a051a8a285918484a1a381a081408182a0
private theorem box17503_11_gram1224_checked : box17503_11_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1220_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1224_run (by decide +kernel)

def box17503_11_gram1220 : Tree 11 := .split 14 0xa28582a0a28582a0a28582a0a28582a0425154a1a25151a884a1a081 8 10 (-62136645636466) box17503_11_gram1221 box17503_11_gram1224
private theorem box17503_11_gram1220_checked : box17503_11_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1219_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1220_run box17503_11_gram1220_left_eq box17503_11_gram1220_right_eq box17503_11_gram1221_checked box17503_11_gram1224_checked

private def box17503_11_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1219_right.bind (run row17503Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box17503_11_gram1225_run0 : Option (Grid 11) := box17503_11_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1225_run0_eq : (box17503_11_gram1219_right.bind (run row17503Orientation.signs 2 0x91a4a041)) = box17503_11_gram1225_run0 := by decide +kernel

private theorem box17503_11_gram1225_run : box17503_11_gram1219_right.bind (run row17503Orientation.signs 2 0x91a4a041) = box17503_11_gram1225_run0 :=
  box17503_11_gram1225_run0_eq

private def box17503_11_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1225_run0 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1225_left : Option (Grid 11) := box17503_11_gram1225_leftRows.map Grid.ofRows
private theorem box17503_11_gram1225_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1225_run0 0 0 8 10 (-62136645636466) false = box17503_11_gram1225_left := by decide +kernel

private def box17503_11_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1225_run0 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1225_right : Option (Grid 11) := box17503_11_gram1225_rightRows.map Grid.ofRows
private theorem box17503_11_gram1225_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1225_run0 0 0 8 10 (-62136645636466) true = box17503_11_gram1225_right := by decide +kernel

private def box17503_11_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1225_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381))).map Grid.toRows)
private def box17503_11_gram1226_run0 : Option (Grid 11) := box17503_11_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1226_run0_eq : (box17503_11_gram1225_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381)) = box17503_11_gram1226_run0 := by decide +kernel

private def box17503_11_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1226_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1226_run8 : Option (Grid 11) := box17503_11_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1226_run8_eq : (box17503_11_gram1226_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_11_gram1226_run8 := by decide +kernel

private theorem box17503_11_gram1226_run : box17503_11_gram1225_left.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381) = box17503_11_gram1226_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381 box17503_11_gram1226_run0_eq (box17503_11_gram1226_run8_eq)

private def box17503_11_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1226_run8 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1226_left : Option (Grid 11) := box17503_11_gram1226_leftRows.map Grid.ofRows
private theorem box17503_11_gram1226_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1226_run8 0 0 1 8 (138831440114157) false = box17503_11_gram1226_left := by decide +kernel

private def box17503_11_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1226_run8 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1226_right : Option (Grid 11) := box17503_11_gram1226_rightRows.map Grid.ofRows
private theorem box17503_11_gram1226_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1226_run8 0 0 1 8 (138831440114157) true = box17503_11_gram1226_right := by decide +kernel

private def box17503_11_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1226_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a050a891849083954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1227_run0 : Option (Grid 11) := box17503_11_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1227_run0_eq : (box17503_11_gram1226_left.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a050a891849083954384a193814381a0818031)) = box17503_11_gram1227_run0 := by decide +kernel

private def box17503_11_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1227_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a050a8))).map Grid.toRows)
private def box17503_11_gram1227_run8 : Option (Grid 11) := box17503_11_gram1227_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1227_run8_eq : (box17503_11_gram1227_run0.bind (run row17503Orientation.signs 8 0x40988094905292a1a981408121a050a8)) = box17503_11_gram1227_run8 := by decide +kernel

private theorem box17503_11_gram1227_run : box17503_11_gram1226_left.bind (run row17503Orientation.signs 16 0x40988094905292a1a981408121a050a891849083954384a193814381a0818031) = box17503_11_gram1227_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x40988094905292a1a981408121a050a891849083954384a193814381a0818031 box17503_11_gram1227_run0_eq (box17503_11_gram1227_run8_eq)

def box17503_11_gram1227 : Tree 11 := .close 16 0x40988094905292a1a981408121a050a891849083954384a193814381a0818031
private theorem box17503_11_gram1227_checked : box17503_11_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1226_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1227_run (by decide +kernel)

private def box17503_11_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1226_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_11_gram1228_run0 : Option (Grid 11) := box17503_11_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1228_run0_eq : (box17503_11_gram1226_right.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a051a850a8918484a1a0818031)) = box17503_11_gram1228_run0 := by decide +kernel

private def box17503_11_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1228_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381))).map Grid.toRows)
private def box17503_11_gram1228_run8 : Option (Grid 11) := box17503_11_gram1228_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1228_run8_eq : (box17503_11_gram1228_run0.bind (run row17503Orientation.signs 7 0x809490529285954354a193814381)) = box17503_11_gram1228_run8 := by decide +kernel

private theorem box17503_11_gram1228_run : box17503_11_gram1226_right.bind (run row17503Orientation.signs 15 0x809490529285954354a193814381408182a051a850a8918484a1a0818031) = box17503_11_gram1228_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490529285954354a193814381408182a051a850a8918484a1a0818031 box17503_11_gram1228_run0_eq (box17503_11_gram1228_run8_eq)

def box17503_11_gram1228 : Tree 11 := .close 15 0x809490529285954354a193814381408182a051a850a8918484a1a0818031
private theorem box17503_11_gram1228_checked : box17503_11_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1226_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1228_run (by decide +kernel)

def box17503_11_gram1226 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a054a1a25153a851a884a1a381 1 8 (138831440114157) box17503_11_gram1227 box17503_11_gram1228
private theorem box17503_11_gram1226_checked : box17503_11_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1225_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1226_run box17503_11_gram1226_left_eq box17503_11_gram1226_right_eq box17503_11_gram1227_checked box17503_11_gram1228_checked

private def box17503_11_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1225_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1a251904184a053a851a840a1a381a081))).map Grid.toRows)
private def box17503_11_gram1229_run0 : Option (Grid 11) := box17503_11_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1229_run0_eq : (box17503_11_gram1225_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1a251904184a053a851a840a1a381a081)) = box17503_11_gram1229_run0 := by decide +kernel

private def box17503_11_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1229_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1))).map Grid.toRows)
private def box17503_11_gram1229_run8 : Option (Grid 11) := box17503_11_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1229_run8_eq : (box17503_11_gram1229_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a054a1)) = box17503_11_gram1229_run8 := by decide +kernel

private def box17503_11_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1229_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram1229_run16 : Option (Grid 11) := box17503_11_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1229_run16_eq : (box17503_11_gram1229_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram1229_run16 := by decide +kernel

private theorem box17503_11_gram1229_run : box17503_11_gram1225_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a054a1a251904184a053a851a840a1a381a081) = box17503_11_gram1229_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a054a1a251904184a053a851a840a1a381a081 box17503_11_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a054a1 box17503_11_gram1229_run8_eq (box17503_11_gram1229_run16_eq))

private def box17503_11_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1229_run16 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1229_left : Option (Grid 11) := box17503_11_gram1229_leftRows.map Grid.ofRows
private theorem box17503_11_gram1229_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1229_run16 0 0 1 8 (138831440114157) false = box17503_11_gram1229_left := by decide +kernel

private def box17503_11_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1229_run16 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1229_right : Option (Grid 11) := box17503_11_gram1229_rightRows.map Grid.ofRows
private theorem box17503_11_gram1229_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1229_run16 0 0 1 8 (138831440114157) true = box17503_11_gram1229_right := by decide +kernel

private def box17503_11_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1229_left.bind (run row17503Orientation.signs 8 0x43104098905292a1a981438184a021a0958050a89184908484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram1230_run0 : Option (Grid 11) := box17503_11_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1230_run0_eq : (box17503_11_gram1229_left.bind (run row17503Orientation.signs 8 0x43104098905292a1a981438184a021a0958050a89184908484a1a08140818031)) = box17503_11_gram1230_run0 := by decide +kernel

private def box17503_11_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1230_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a981438184a021a0))).map Grid.toRows)
private def box17503_11_gram1230_run8 : Option (Grid 11) := box17503_11_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1230_run8_eq : (box17503_11_gram1230_run0.bind (run row17503Orientation.signs 8 0x43104098905292a1a981438184a021a0)) = box17503_11_gram1230_run8 := by decide +kernel

private theorem box17503_11_gram1230_run : box17503_11_gram1229_left.bind (run row17503Orientation.signs 16 0x43104098905292a1a981438184a021a0958050a89184908484a1a08140818031) = box17503_11_gram1230_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x43104098905292a1a981438184a021a0958050a89184908484a1a08140818031 box17503_11_gram1230_run0_eq (box17503_11_gram1230_run8_eq)

def box17503_11_gram1230 : Tree 11 := .close 16 0x43104098905292a1a981438184a021a0958050a89184908484a1a08140818031
private theorem box17503_11_gram1230_checked : box17503_11_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1229_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1230_run (by decide +kernel)

private def box17503_11_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1229_right.bind (run row17503Orientation.signs 8 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a891849084954384a193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1231_run0 : Option (Grid 11) := box17503_11_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1231_run0_eq : (box17503_11_gram1229_right.bind (run row17503Orientation.signs 8 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a891849084954384a193814381a0818031)) = box17503_11_gram1231_run0 := by decide +kernel

private def box17503_11_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1231_run0.bind (run row17503Orientation.signs 8 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a8))).map Grid.toRows)
private def box17503_11_gram1231_run8 : Option (Grid 11) := box17503_11_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1231_run8_eq : (box17503_11_gram1231_run0.bind (run row17503Orientation.signs 8 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a8)) = box17503_11_gram1231_run8 := by decide +kernel

private def box17503_11_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1231_run8.bind (run row17503Orientation.signs 8 0x908490a240818490a940a28592859543905254a1))).map Grid.toRows)
private def box17503_11_gram1231_run16 : Option (Grid 11) := box17503_11_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1231_run16_eq : (box17503_11_gram1231_run8.bind (run row17503Orientation.signs 8 0x908490a240818490a940a28592859543905254a1)) = box17503_11_gram1231_run16 := by decide +kernel

private def box17503_11_gram1231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1231_run16.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_11_gram1231_run24 : Option (Grid 11) := box17503_11_gram1231_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1231_run24_eq : (box17503_11_gram1231_run16.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_11_gram1231_run24 := by decide +kernel

private theorem box17503_11_gram1231_run : box17503_11_gram1229_right.bind (run row17503Orientation.signs 26 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a891849084954384a193814381a0818031) = box17503_11_gram1231_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a891849084954384a193814381a0818031 box17503_11_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a8 box17503_11_gram1231_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a240818490a940a28592859543905254a1 box17503_11_gram1231_run16_eq (box17503_11_gram1231_run24_eq)))

def box17503_11_gram1231 : Tree 11 := .close 26 0x908490a240818490a940a28592859543905254a192a1a9819381408182a021a051a850a891849084954384a193814381a0818031
private theorem box17503_11_gram1231_checked : box17503_11_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1229_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1231_run (by decide +kernel)

def box17503_11_gram1229 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a054a1a251904184a053a851a840a1a381a081 1 8 (138831440114157) box17503_11_gram1230 box17503_11_gram1231
private theorem box17503_11_gram1229_checked : box17503_11_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1225_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1229_run box17503_11_gram1229_left_eq box17503_11_gram1229_right_eq box17503_11_gram1230_checked box17503_11_gram1231_checked

def box17503_11_gram1225 : Tree 11 := .split 2 0x91a4a041 8 10 (-62136645636466) box17503_11_gram1226 box17503_11_gram1229
private theorem box17503_11_gram1225_checked : box17503_11_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1219_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1225_run box17503_11_gram1225_left_eq box17503_11_gram1225_right_eq box17503_11_gram1226_checked box17503_11_gram1229_checked

def box17503_11_gram1219 : Tree 11 := .split 3 0xa081a0838031 1 10 (136994537865100) box17503_11_gram1220 box17503_11_gram1225
private theorem box17503_11_gram1219_checked : box17503_11_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1215_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1219_run box17503_11_gram1219_left_eq box17503_11_gram1219_right_eq box17503_11_gram1220_checked box17503_11_gram1225_checked

def box17503_11_gram1215 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1216 box17503_11_gram1219
private theorem box17503_11_gram1215_checked : box17503_11_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1193_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1215_run box17503_11_gram1215_left_eq box17503_11_gram1215_right_eq box17503_11_gram1216_checked box17503_11_gram1219_checked

def box17503_11_gram1193 : Tree 11 := .split 2 0x51a4a041 8 10 (-74612961007905) box17503_11_gram1194 box17503_11_gram1215
theorem box17503_11_gram1193_checked : box17503_11_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1171_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1193_run box17503_11_gram1193_left_eq box17503_11_gram1193_right_eq box17503_11_gram1194_checked box17503_11_gram1215_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
