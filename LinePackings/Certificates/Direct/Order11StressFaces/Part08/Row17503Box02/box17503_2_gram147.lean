module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram146_left.bind (run row17503Orientation.signs 3 0x403143818031))).map Grid.toRows)
private def box17503_2_gram147_run0 : Option (Grid 11) := box17503_2_gram147_run0Rows.map Grid.ofRows
private theorem box17503_2_gram147_run0_eq : (box17503_2_gram146_left.bind (run row17503Orientation.signs 3 0x403143818031)) = box17503_2_gram147_run0 := by decide +kernel

private theorem box17503_2_gram147_run : box17503_2_gram146_left.bind (run row17503Orientation.signs 3 0x403143818031) = box17503_2_gram147_run0 :=
  box17503_2_gram147_run0_eq

private def box17503_2_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram147_run0 0 0 1 10 (66392500394353) false).map Grid.toRows)
private def box17503_2_gram147_left : Option (Grid 11) := box17503_2_gram147_leftRows.map Grid.ofRows
private theorem box17503_2_gram147_left_eq : splitChild? row17503Orientation.signs box17503_2_gram147_run0 0 0 1 10 (66392500394353) false = box17503_2_gram147_left := by decide +kernel

private def box17503_2_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram147_run0 0 0 1 10 (66392500394353) true).map Grid.toRows)
private def box17503_2_gram147_right : Option (Grid 11) := box17503_2_gram147_rightRows.map Grid.ofRows
private theorem box17503_2_gram147_right_eq : splitChild? row17503Orientation.signs box17503_2_gram147_run0 0 0 1 10 (66392500394353) true = box17503_2_gram147_right := by decide +kernel

private def box17503_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram147_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_2_gram148_run0 : Option (Grid 11) := box17503_2_gram148_run0Rows.map Grid.ofRows
private theorem box17503_2_gram148_run0_eq : (box17503_2_gram147_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_2_gram148_run0 := by decide +kernel

private theorem box17503_2_gram148_run : box17503_2_gram147_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_2_gram148_run0 :=
  box17503_2_gram148_run0_eq

private def box17503_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram148_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram148_left : Option (Grid 11) := box17503_2_gram148_leftRows.map Grid.ofRows
private theorem box17503_2_gram148_left_eq : splitChild? row17503Orientation.signs box17503_2_gram148_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram148_left := by decide +kernel

private def box17503_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram148_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram148_right : Option (Grid 11) := box17503_2_gram148_rightRows.map Grid.ofRows
private theorem box17503_2_gram148_right_eq : splitChild? row17503Orientation.signs box17503_2_gram148_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram148_right := by decide +kernel

private def box17503_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram148_left.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_2_gram149_run0 : Option (Grid 11) := box17503_2_gram149_run0Rows.map Grid.ofRows
private theorem box17503_2_gram149_run0_eq : (box17503_2_gram148_left.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_2_gram149_run0 := by decide +kernel

private theorem box17503_2_gram149_run : box17503_2_gram148_left.bind (run row17503Orientation.signs 1 0x53a8) = box17503_2_gram149_run0 :=
  box17503_2_gram149_run0_eq

private def box17503_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram149_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram149_left : Option (Grid 11) := box17503_2_gram149_leftRows.map Grid.ofRows
private theorem box17503_2_gram149_left_eq : splitChild? row17503Orientation.signs box17503_2_gram149_run0 0 0 1 8 (120579426961502) false = box17503_2_gram149_left := by decide +kernel

private def box17503_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram149_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram149_right : Option (Grid 11) := box17503_2_gram149_rightRows.map Grid.ofRows
private theorem box17503_2_gram149_right_eq : splitChild? row17503Orientation.signs box17503_2_gram149_run0 0 0 1 8 (120579426961502) true = box17503_2_gram149_right := by decide +kernel

private def box17503_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram149_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_2_gram150_run0 : Option (Grid 11) := box17503_2_gram150_run0Rows.map Grid.ofRows
private theorem box17503_2_gram150_run0_eq : (box17503_2_gram149_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_2_gram150_run0 := by decide +kernel

private theorem box17503_2_gram150_run : box17503_2_gram149_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_2_gram150_run0 :=
  box17503_2_gram150_run0_eq

def box17503_2_gram150 : Tree 11 := .close 2 0x817387a1
private theorem box17503_2_gram150_checked : box17503_2_gram150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram149_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram150_run (by decide +kernel)

private def box17503_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram149_right.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a870a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram151_run0 : Option (Grid 11) := box17503_2_gram151_run0Rows.map Grid.ofRows
private theorem box17503_2_gram151_run0_eq : (box17503_2_gram149_right.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a870a8918487a3518384a1a381a0818031)) = box17503_2_gram151_run0 := by decide +kernel

private def box17503_2_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram151_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a8))).map Grid.toRows)
private def box17503_2_gram151_run8 : Option (Grid 11) := box17503_2_gram151_run8Rows.map Grid.ofRows
private theorem box17503_2_gram151_run8_eq : (box17503_2_gram151_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a8)) = box17503_2_gram151_run8 := by decide +kernel

private def box17503_2_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram151_run8.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087))).map Grid.toRows)
private def box17503_2_gram151_run16 : Option (Grid 11) := box17503_2_gram151_run16Rows.map Grid.ofRows
private theorem box17503_2_gram151_run16_eq : (box17503_2_gram151_run8.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087)) = box17503_2_gram151_run16 := by decide +kernel

private def box17503_2_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram151_run16.bind (run row17503Orientation.signs 1 0x7296))).map Grid.toRows)
private def box17503_2_gram151_run24 : Option (Grid 11) := box17503_2_gram151_run24Rows.map Grid.ofRows
private theorem box17503_2_gram151_run24_eq : (box17503_2_gram151_run16.bind (run row17503Orientation.signs 1 0x7296)) = box17503_2_gram151_run24 := by decide +kernel

private theorem box17503_2_gram151_run : box17503_2_gram149_right.bind (run row17503Orientation.signs 25 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a870a8918487a3518384a1a381a0818031) = box17503_2_gram151_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a870a8918487a3518384a1a381a0818031 box17503_2_gram151_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a8 box17503_2_gram151_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x729692a172a19781a25121a0a9805187a087 box17503_2_gram151_run16_eq (box17503_2_gram151_run24_eq)))

def box17503_2_gram151 : Tree 11 := .close 25 0x729692a172a19781a25121a0a9805187a087a28587a175a182a1a251904175a851a870a8918487a3518384a1a381a0818031
private theorem box17503_2_gram151_checked : box17503_2_gram151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram149_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram151_run (by decide +kernel)

def box17503_2_gram149 : Tree 11 := .split 1 0x53a8 1 8 (120579426961502) box17503_2_gram150 box17503_2_gram151
private theorem box17503_2_gram149_checked : box17503_2_gram149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram149_run box17503_2_gram149_left_eq box17503_2_gram149_right_eq box17503_2_gram150_checked box17503_2_gram151_checked

private def box17503_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram148_right.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1873153a871a887a350a284a1a381a081))).map Grid.toRows)
private def box17503_2_gram152_run0 : Option (Grid 11) := box17503_2_gram152_run0Rows.map Grid.ofRows
private theorem box17503_2_gram152_run0_eq : (box17503_2_gram148_right.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1873153a871a887a350a284a1a381a081)) = box17503_2_gram152_run0 := by decide +kernel

private def box17503_2_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram152_run0.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1))).map Grid.toRows)
private def box17503_2_gram152_run8 : Option (Grid 11) := box17503_2_gram152_run8Rows.map Grid.ofRows
private theorem box17503_2_gram152_run8_eq : (box17503_2_gram152_run0.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1)) = box17503_2_gram152_run8 := by decide +kernel

private def box17503_2_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram152_run8.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a187))).map Grid.toRows)
private def box17503_2_gram152_run16 : Option (Grid 11) := box17503_2_gram152_run16Rows.map Grid.ofRows
private theorem box17503_2_gram152_run16_eq : (box17503_2_gram152_run8.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a187)) = box17503_2_gram152_run16 := by decide +kernel

private def box17503_2_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram152_run16.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871))).map Grid.toRows)
private def box17503_2_gram152_run24 : Option (Grid 11) := box17503_2_gram152_run24Rows.map Grid.ofRows
private theorem box17503_2_gram152_run24_eq : (box17503_2_gram152_run16.bind (run row17503Orientation.signs 8 0x8794976284a192a1a98197817481a871)) = box17503_2_gram152_run24 := by decide +kernel

private theorem box17503_2_gram152_run : box17503_2_gram148_right.bind (run row17503Orientation.signs 32 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1873153a871a887a350a284a1a381a081) = box17503_2_gram152_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1873153a871a887a350a284a1a381a081 box17503_2_gram152_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1 box17503_2_gram152_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a187 box17503_2_gram152_run16_eq (box17503_2_gram152_run24_eq)))

def box17503_2_gram152 : Tree 11 := .close 32 0x8794976284a192a1a98197817481a871a25172518731215075a851a850a8a1875187a0877583918371837083817387a1873153a871a887a350a284a1a381a081
private theorem box17503_2_gram152_checked : box17503_2_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram148_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram152_run (by decide +kernel)

def box17503_2_gram148 : Tree 11 := .split 3 0xa041408184a1 8 10 (-118038431887948) box17503_2_gram149 box17503_2_gram152
private theorem box17503_2_gram148_checked : box17503_2_gram148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram147_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram148_run box17503_2_gram148_left_eq box17503_2_gram148_right_eq box17503_2_gram149_checked box17503_2_gram152_checked

private def box17503_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram147_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram153_run0 : Option (Grid 11) := box17503_2_gram153_run0Rows.map Grid.ofRows
private theorem box17503_2_gram153_run0_eq : (box17503_2_gram147_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram153_run0 := by decide +kernel

private theorem box17503_2_gram153_run : box17503_2_gram147_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram153_run0 :=
  box17503_2_gram153_run0_eq

private def box17503_2_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram153_run0 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram153_left : Option (Grid 11) := box17503_2_gram153_leftRows.map Grid.ofRows
private theorem box17503_2_gram153_left_eq : splitChild? row17503Orientation.signs box17503_2_gram153_run0 0 0 8 10 (-118038431887948) false = box17503_2_gram153_left := by decide +kernel

private def box17503_2_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram153_run0 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram153_right : Option (Grid 11) := box17503_2_gram153_rightRows.map Grid.ofRows
private theorem box17503_2_gram153_right_eq : splitChild? row17503Orientation.signs box17503_2_gram153_run0 0 0 8 10 (-118038431887948) true = box17503_2_gram153_right := by decide +kernel

private def box17503_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram153_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1))).map Grid.toRows)
private def box17503_2_gram154_run0 : Option (Grid 11) := box17503_2_gram154_run0Rows.map Grid.ofRows
private theorem box17503_2_gram154_run0_eq : (box17503_2_gram153_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1)) = box17503_2_gram154_run0 := by decide +kernel

private theorem box17503_2_gram154_run : box17503_2_gram153_left.bind (run row17503Orientation.signs 6 0xa041408175a853a882a584a1) = box17503_2_gram154_run0 :=
  box17503_2_gram154_run0_eq

private def box17503_2_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram154_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram154_left : Option (Grid 11) := box17503_2_gram154_leftRows.map Grid.ofRows
private theorem box17503_2_gram154_left_eq : splitChild? row17503Orientation.signs box17503_2_gram154_run0 0 0 1 8 (120579426961502) false = box17503_2_gram154_left := by decide +kernel

private def box17503_2_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram154_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram154_right : Option (Grid 11) := box17503_2_gram154_rightRows.map Grid.ofRows
private theorem box17503_2_gram154_right_eq : splitChild? row17503Orientation.signs box17503_2_gram154_run0 0 0 1 8 (120579426961502) true = box17503_2_gram154_right := by decide +kernel

private def box17503_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram154_left.bind (run row17503Orientation.signs 8 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a887a3518350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_2_gram155_run0 : Option (Grid 11) := box17503_2_gram155_run0Rows.map Grid.ofRows
private theorem box17503_2_gram155_run0_eq : (box17503_2_gram154_left.bind (run row17503Orientation.signs 8 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a887a3518350a284a1a381a08187318031)) = box17503_2_gram155_run0 := by decide +kernel

private def box17503_2_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram155_run0.bind (run row17503Orientation.signs 8 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a8))).map Grid.toRows)
private def box17503_2_gram155_run8 : Option (Grid 11) := box17503_2_gram155_run8Rows.map Grid.ofRows
private theorem box17503_2_gram155_run8_eq : (box17503_2_gram155_run0.bind (run row17503Orientation.signs 8 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a8)) = box17503_2_gram155_run8 := by decide +kernel

private def box17503_2_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram155_run8.bind (run row17503Orientation.signs 8 0x927692a19781a28172818271a251a9802180215050a85187))).map Grid.toRows)
private def box17503_2_gram155_run16 : Option (Grid 11) := box17503_2_gram155_run16Rows.map Grid.ofRows
private theorem box17503_2_gram155_run16_eq : (box17503_2_gram155_run8.bind (run row17503Orientation.signs 8 0x927692a19781a28172818271a251a9802180215050a85187)) = box17503_2_gram155_run16 := by decide +kernel

private def box17503_2_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram155_run16.bind (run row17503Orientation.signs 4 0x927692a19781a281))).map Grid.toRows)
private def box17503_2_gram155_run24 : Option (Grid 11) := box17503_2_gram155_run24Rows.map Grid.ofRows
private theorem box17503_2_gram155_run24_eq : (box17503_2_gram155_run16.bind (run row17503Orientation.signs 4 0x927692a19781a281)) = box17503_2_gram155_run24 := by decide +kernel

private theorem box17503_2_gram155_run : box17503_2_gram154_left.bind (run row17503Orientation.signs 28 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a887a3518350a284a1a381a08187318031) = box17503_2_gram155_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a887a3518350a284a1a381a08187318031 box17503_2_gram155_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a8 box17503_2_gram155_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x927692a19781a28172818271a251a9802180215050a85187 box17503_2_gram155_run16_eq (box17503_2_gram155_run24_eq)))

def box17503_2_gram155 : Tree 11 := .close 28 0x927692a19781a28172818271a251a9802180215050a85187a0879184708387a175a184a075a851a887a3518350a284a1a381a08187318031
private theorem box17503_2_gram155_checked : box17503_2_gram155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram154_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram155_run (by decide +kernel)

private def box17503_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram154_right.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_2_gram156_run0 : Option (Grid 11) := box17503_2_gram156_run0Rows.map Grid.ofRows
private theorem box17503_2_gram156_run0_eq : (box17503_2_gram154_right.bind (run row17503Orientation.signs 1 0x5183)) = box17503_2_gram156_run0 := by decide +kernel

private theorem box17503_2_gram156_run : box17503_2_gram154_right.bind (run row17503Orientation.signs 1 0x5183) = box17503_2_gram156_run0 :=
  box17503_2_gram156_run0_eq

private def box17503_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram156_run0 0 0 1 10 (79303983267751) false).map Grid.toRows)
private def box17503_2_gram156_left : Option (Grid 11) := box17503_2_gram156_leftRows.map Grid.ofRows
private theorem box17503_2_gram156_left_eq : splitChild? row17503Orientation.signs box17503_2_gram156_run0 0 0 1 10 (79303983267751) false = box17503_2_gram156_left := by decide +kernel

private def box17503_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram156_run0 0 0 1 10 (79303983267751) true).map Grid.toRows)
private def box17503_2_gram156_right : Option (Grid 11) := box17503_2_gram156_rightRows.map Grid.ofRows
private theorem box17503_2_gram156_right_eq : splitChild? row17503Orientation.signs box17503_2_gram156_run0 0 0 1 10 (79303983267751) true = box17503_2_gram156_right := by decide +kernel

private def box17503_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram156_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a174a1748151a8518787a375a184a1a381))).map Grid.toRows)
private def box17503_2_gram157_run0 : Option (Grid 11) := box17503_2_gram157_run0Rows.map Grid.ofRows
private theorem box17503_2_gram157_run0_eq : (box17503_2_gram156_left.bind (run row17503Orientation.signs 8 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a174a1748151a8518787a375a184a1a381)) = box17503_2_gram157_run0 := by decide +kernel

private def box17503_2_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram157_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a1))).map Grid.toRows)
private def box17503_2_gram157_run8 : Option (Grid 11) := box17503_2_gram157_run8Rows.map Grid.ofRows
private theorem box17503_2_gram157_run8_eq : (box17503_2_gram157_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a1)) = box17503_2_gram157_run8 := by decide +kernel

private def box17503_2_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram157_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a974a0739781a371))).map Grid.toRows)
private def box17503_2_gram157_run16 : Option (Grid 11) := box17503_2_gram157_run16Rows.map Grid.ofRows
private theorem box17503_2_gram157_run16_eq : (box17503_2_gram157_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a974a0739781a371)) = box17503_2_gram157_run16 := by decide +kernel

private theorem box17503_2_gram157_run : box17503_2_gram156_left.bind (run row17503Orientation.signs 23 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a174a1748151a8518787a375a184a1a381) = box17503_2_gram157_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a174a1748151a8518787a375a184a1a381 box17503_2_gram157_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a1 box17503_2_gram157_run8_eq (box17503_2_gram157_run16_eq))

def box17503_2_gram157 : Tree 11 := .close 23 0xa21021a99276a974a0739781a371a2517251518771a49184708387a175a174a1748151a8518787a375a184a1a381
private theorem box17503_2_gram157_checked : box17503_2_gram157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram156_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram157_run (by decide +kernel)

private def box17503_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram156_right.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1748175a851a4918487a384a1a381a371))).map Grid.toRows)
private def box17503_2_gram158_run0 : Option (Grid 11) := box17503_2_gram158_run0Rows.map Grid.ofRows
private theorem box17503_2_gram158_run0_eq : (box17503_2_gram156_right.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1748175a851a4918487a384a1a381a371)) = box17503_2_gram158_run0 := by decide +kernel

private def box17503_2_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram158_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1))).map Grid.toRows)
private def box17503_2_gram158_run8 : Option (Grid 11) := box17503_2_gram158_run8Rows.map Grid.ofRows
private theorem box17503_2_gram158_run8_eq : (box17503_2_gram158_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1)) = box17503_2_gram158_run8 := by decide +kernel

private def box17503_2_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram158_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a1))).map Grid.toRows)
private def box17503_2_gram158_run16 : Option (Grid 11) := box17503_2_gram158_run16Rows.map Grid.ofRows
private theorem box17503_2_gram158_run16_eq : (box17503_2_gram158_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a1)) = box17503_2_gram158_run16 := by decide +kernel

private def box17503_2_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram158_run16.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a1))).map Grid.toRows)
private def box17503_2_gram158_run24 : Option (Grid 11) := box17503_2_gram158_run24Rows.map Grid.ofRows
private theorem box17503_2_gram158_run24_eq : (box17503_2_gram158_run16.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a1)) = box17503_2_gram158_run24 := by decide +kernel

private def box17503_2_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram158_run24.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a2514251))).map Grid.toRows)
private def box17503_2_gram158_run32 : Option (Grid 11) := box17503_2_gram158_run32Rows.map Grid.ofRows
private theorem box17503_2_gram158_run32_eq : (box17503_2_gram158_run24.bind (run row17503Orientation.signs 8 0x21a77296a2859243824392a142a19381a2514251)) = box17503_2_gram158_run32 := by decide +kernel

private def box17503_2_gram158_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram158_run32.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_2_gram158_run40 : Option (Grid 11) := box17503_2_gram158_run40Rows.map Grid.ofRows
private theorem box17503_2_gram158_run40_eq : (box17503_2_gram158_run32.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_2_gram158_run40 := by decide +kernel

private theorem box17503_2_gram158_run : box17503_2_gram156_right.bind (run row17503Orientation.signs 42 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1748175a851a4918487a384a1a381a371) = box17503_2_gram158_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1748175a851a4918487a384a1a381a371 box17503_2_gram158_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1 box17503_2_gram158_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a1 box17503_2_gram158_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a1 box17503_2_gram158_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a2859243824392a142a19381a2514251 box17503_2_gram158_run32_eq (box17503_2_gram158_run40_eq)))))

def box17503_2_gram158 : Tree 11 := .close 42 0x21a77296a2859243824392a142a19381a25142512130321021a94298927691a4a97454a19781a2517251518791a4a97475a174a19781438151a8518771a487a175a174a1748175a851a4918487a384a1a381a371
private theorem box17503_2_gram158_checked : box17503_2_gram158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram156_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram158_run (by decide +kernel)

def box17503_2_gram156 : Tree 11 := .split 1 0x5183 1 10 (79303983267751) box17503_2_gram157 box17503_2_gram158
private theorem box17503_2_gram156_checked : box17503_2_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram154_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram156_run box17503_2_gram156_left_eq box17503_2_gram156_right_eq box17503_2_gram157_checked box17503_2_gram158_checked

def box17503_2_gram154 : Tree 11 := .split 6 0xa041408175a853a882a584a1 1 8 (120579426961502) box17503_2_gram155 box17503_2_gram156
private theorem box17503_2_gram154_checked : box17503_2_gram154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram153_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram154_run box17503_2_gram154_left_eq box17503_2_gram154_right_eq box17503_2_gram155_checked box17503_2_gram156_checked

private def box17503_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram153_right.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_2_gram159_run0 : Option (Grid 11) := box17503_2_gram159_run0Rows.map Grid.ofRows
private theorem box17503_2_gram159_run0_eq : (box17503_2_gram153_right.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_2_gram159_run0 := by decide +kernel

private theorem box17503_2_gram159_run : box17503_2_gram153_right.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_2_gram159_run0 :=
  box17503_2_gram159_run0_eq

private def box17503_2_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram159_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram159_left : Option (Grid 11) := box17503_2_gram159_leftRows.map Grid.ofRows
private theorem box17503_2_gram159_left_eq : splitChild? row17503Orientation.signs box17503_2_gram159_run0 0 0 1 8 (120579426961502) false = box17503_2_gram159_left := by decide +kernel

private def box17503_2_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram159_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram159_right : Option (Grid 11) := box17503_2_gram159_rightRows.map Grid.ofRows
private theorem box17503_2_gram159_right_eq : splitChild? row17503Orientation.signs box17503_2_gram159_run0 0 0 1 8 (120579426961502) true = box17503_2_gram159_right := by decide +kernel

private def box17503_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram159_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_2_gram160_run0 : Option (Grid 11) := box17503_2_gram160_run0Rows.map Grid.ofRows
private theorem box17503_2_gram160_run0_eq : (box17503_2_gram159_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_2_gram160_run0 := by decide +kernel

private theorem box17503_2_gram160_run : box17503_2_gram159_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_2_gram160_run0 :=
  box17503_2_gram160_run0_eq

def box17503_2_gram160 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_2_gram160_checked : box17503_2_gram160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram159_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram160_run (by decide +kernel)

private def box17503_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram159_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a08771835183708387a1408175a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram161_run0 : Option (Grid 11) := box17503_2_gram161_run0Rows.map Grid.ofRows
private theorem box17503_2_gram161_run0_eq : (box17503_2_gram159_right.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a08771835183708387a1408175a887a384a1a381a0818031)) = box17503_2_gram161_run0 := by decide +kernel

private def box17503_2_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram161_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a087718351837083))).map Grid.toRows)
private def box17503_2_gram161_run8 : Option (Grid 11) := box17503_2_gram161_run8Rows.map Grid.ofRows
private theorem box17503_2_gram161_run8_eq : (box17503_2_gram161_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a087718351837083)) = box17503_2_gram161_run8 := by decide +kernel

private def box17503_2_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram161_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2859184a97474a182a197817481a25172518731))).map Grid.toRows)
private def box17503_2_gram161_run16 : Option (Grid 11) := box17503_2_gram161_run16Rows.map Grid.ofRows
private theorem box17503_2_gram161_run16_eq : (box17503_2_gram161_run8.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a2859184a97474a182a197817481a25172518731)) = box17503_2_gram161_run16 := by decide +kernel

private def box17503_2_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram161_run16.bind (run row17503Orientation.signs 6 0xa21021a9a0879276a2859184))).map Grid.toRows)
private def box17503_2_gram161_run24 : Option (Grid 11) := box17503_2_gram161_run24Rows.map Grid.ofRows
private theorem box17503_2_gram161_run24_eq : (box17503_2_gram161_run16.bind (run row17503Orientation.signs 6 0xa21021a9a0879276a2859184)) = box17503_2_gram161_run24 := by decide +kernel

private theorem box17503_2_gram161_run : box17503_2_gram159_right.bind (run row17503Orientation.signs 30 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a08771835183708387a1408175a887a384a1a381a0818031) = box17503_2_gram161_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a08771835183708387a1408175a887a384a1a381a0818031 box17503_2_gram161_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a087718351837083 box17503_2_gram161_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a9a0879276a2859184a97474a182a197817481a25172518731 box17503_2_gram161_run16_eq (box17503_2_gram161_run24_eq)))

def box17503_2_gram161 : Tree 11 := .close 30 0xa21021a9a0879276a2859184a97474a182a197817481a2517251873184a075a851a85187a08771835183708387a1408175a887a384a1a381a0818031
private theorem box17503_2_gram161_checked : box17503_2_gram161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram159_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram161_run (by decide +kernel)

def box17503_2_gram159 : Tree 11 := .split 3 0xa041408184a1 1 8 (120579426961502) box17503_2_gram160 box17503_2_gram161
private theorem box17503_2_gram159_checked : box17503_2_gram159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram153_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram159_run box17503_2_gram159_left_eq box17503_2_gram159_right_eq box17503_2_gram160_checked box17503_2_gram161_checked

def box17503_2_gram153 : Tree 11 := .split 1 0xa371 8 10 (-118038431887948) box17503_2_gram154 box17503_2_gram159
private theorem box17503_2_gram153_checked : box17503_2_gram153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram147_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram153_run box17503_2_gram153_left_eq box17503_2_gram153_right_eq box17503_2_gram154_checked box17503_2_gram159_checked

def box17503_2_gram147 : Tree 11 := .split 3 0x403143818031 1 10 (66392500394353) box17503_2_gram148 box17503_2_gram153
theorem box17503_2_gram147_checked : box17503_2_gram147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram146_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram147_run box17503_2_gram147_left_eq box17503_2_gram147_right_eq box17503_2_gram148_checked box17503_2_gram153_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
