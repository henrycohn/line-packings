module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram541_right.bind (run row17503Orientation.signs 3 0x91a8a0818431))).map Grid.toRows)
private def box17503_1_gram587_run0 : Option (Grid 11) := box17503_1_gram587_run0Rows.map Grid.ofRows
private theorem box17503_1_gram587_run0_eq : (box17503_1_gram541_right.bind (run row17503Orientation.signs 3 0x91a8a0818431)) = box17503_1_gram587_run0 := by decide +kernel

private theorem box17503_1_gram587_run : box17503_1_gram541_right.bind (run row17503Orientation.signs 3 0x91a8a0818431) = box17503_1_gram587_run0 :=
  box17503_1_gram587_run0_eq

private def box17503_1_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram587_run0 0 0 1 10 (169159435637610) false).map Grid.toRows)
private def box17503_1_gram587_left : Option (Grid 11) := box17503_1_gram587_leftRows.map Grid.ofRows
private theorem box17503_1_gram587_left_eq : splitChild? row17503Orientation.signs box17503_1_gram587_run0 0 0 1 10 (169159435637610) false = box17503_1_gram587_left := by decide +kernel

private def box17503_1_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram587_run0 0 0 1 10 (169159435637610) true).map Grid.toRows)
private def box17503_1_gram587_right : Option (Grid 11) := box17503_1_gram587_rightRows.map Grid.ofRows
private theorem box17503_1_gram587_right_eq : splitChild? row17503Orientation.signs box17503_1_gram587_run0 0 0 1 10 (169159435637610) true = box17503_1_gram587_right := by decide +kernel

private def box17503_1_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram587_left.bind (run row17503Orientation.signs 5 0x91a451a440a1a371a941))).map Grid.toRows)
private def box17503_1_gram588_run0 : Option (Grid 11) := box17503_1_gram588_run0Rows.map Grid.ofRows
private theorem box17503_1_gram588_run0_eq : (box17503_1_gram587_left.bind (run row17503Orientation.signs 5 0x91a451a440a1a371a941)) = box17503_1_gram588_run0 := by decide +kernel

private theorem box17503_1_gram588_run : box17503_1_gram587_left.bind (run row17503Orientation.signs 5 0x91a451a440a1a371a941) = box17503_1_gram588_run0 :=
  box17503_1_gram588_run0_eq

private def box17503_1_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram588_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram588_left : Option (Grid 11) := box17503_1_gram588_leftRows.map Grid.ofRows
private theorem box17503_1_gram588_left_eq : splitChild? row17503Orientation.signs box17503_1_gram588_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram588_left := by decide +kernel

private def box17503_1_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram588_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram588_right : Option (Grid 11) := box17503_1_gram588_rightRows.map Grid.ofRows
private theorem box17503_1_gram588_right_eq : splitChild? row17503Orientation.signs box17503_1_gram588_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram588_right := by decide +kernel

private def box17503_1_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram588_left.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381a941a31053a891a8a28591a4a981a081))).map Grid.toRows)
private def box17503_1_gram589_run0 : Option (Grid 11) := box17503_1_gram589_run0Rows.map Grid.ofRows
private theorem box17503_1_gram589_run0_eq : (box17503_1_gram588_left.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381a941a31053a891a8a28591a4a981a081)) = box17503_1_gram589_run0 := by decide +kernel

private def box17503_1_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram589_run0.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381))).map Grid.toRows)
private def box17503_1_gram589_run8 : Option (Grid 11) := box17503_1_gram589_run8Rows.map Grid.ofRows
private theorem box17503_1_gram589_run8_eq : (box17503_1_gram589_run0.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381)) = box17503_1_gram589_run8 := by decide +kernel

private def box17503_1_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram589_run8.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a198))).map Grid.toRows)
private def box17503_1_gram589_run16 : Option (Grid 11) := box17503_1_gram589_run16Rows.map Grid.ofRows
private theorem box17503_1_gram589_run16_eq : (box17503_1_gram589_run8.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a198)) = box17503_1_gram589_run16 := by decide +kernel

private def box17503_1_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram589_run16.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a391))).map Grid.toRows)
private def box17503_1_gram589_run24 : Option (Grid 11) := box17503_1_gram589_run24Rows.map Grid.ofRows
private theorem box17503_1_gram589_run24_eq : (box17503_1_gram589_run16.bind (run row17503Orientation.signs 8 0x84212130842081a932a8429682a591a492a3a29340a18491a391)) = box17503_1_gram589_run24 := by decide +kernel

private def box17503_1_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram589_run24.bind (run row17503Orientation.signs 5 0x84212130842081a932a8))).map Grid.toRows)
private def box17503_1_gram589_run32 : Option (Grid 11) := box17503_1_gram589_run32Rows.map Grid.ofRows
private theorem box17503_1_gram589_run32_eq : (box17503_1_gram589_run24.bind (run row17503Orientation.signs 5 0x84212130842081a932a8)) = box17503_1_gram589_run32 := by decide +kernel

private theorem box17503_1_gram589_run : box17503_1_gram588_left.bind (run row17503Orientation.signs 37 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381a941a31053a891a8a28591a4a981a081) = box17503_1_gram589_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381a941a31053a891a8a28591a4a981a081 box17503_1_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381 box17503_1_gram589_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a198 box17503_1_gram589_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x84212130842081a932a8429682a591a492a3a29340a18491a391 box17503_1_gram589_run24_eq (box17503_1_gram589_run32_eq))))

def box17503_1_gram589 : Tree 11 := .close 37 0x84212130842081a932a8429682a591a492a3a29340a18491a39193814251a941803164a981a991a8a1985198a98591a495a354a354a143919381a941a31053a891a8a28591a4a981a081
private theorem box17503_1_gram589_checked : box17503_1_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram589_run (by decide +kernel)

private def box17503_1_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram588_right.bind (run row17503Orientation.signs 6 0x54a1519891a4a94153a891a8))).map Grid.toRows)
private def box17503_1_gram590_run0 : Option (Grid 11) := box17503_1_gram590_run0Rows.map Grid.ofRows
private theorem box17503_1_gram590_run0_eq : (box17503_1_gram588_right.bind (run row17503Orientation.signs 6 0x54a1519891a4a94153a891a8)) = box17503_1_gram590_run0 := by decide +kernel

private theorem box17503_1_gram590_run : box17503_1_gram588_right.bind (run row17503Orientation.signs 6 0x54a1519891a4a94153a891a8) = box17503_1_gram590_run0 :=
  box17503_1_gram590_run0_eq

private def box17503_1_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram590_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram590_left : Option (Grid 11) := box17503_1_gram590_leftRows.map Grid.ofRows
private theorem box17503_1_gram590_left_eq : splitChild? row17503Orientation.signs box17503_1_gram590_run0 0 0 1 8 (170019590148610) false = box17503_1_gram590_left := by decide +kernel

private def box17503_1_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram590_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram590_right : Option (Grid 11) := box17503_1_gram590_rightRows.map Grid.ofRows
private theorem box17503_1_gram590_right_eq : splitChild? row17503Orientation.signs box17503_1_gram590_run0 0 0 1 8 (170019590148610) true = box17503_1_gram590_right := by decide +kernel

private def box17503_1_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram590_left.bind (run row17503Orientation.signs 8 0x50a8504354a153a851a454a14381a3105198954384a193814381a0818031))).map Grid.toRows)
private def box17503_1_gram591_run0 : Option (Grid 11) := box17503_1_gram591_run0Rows.map Grid.ofRows
private theorem box17503_1_gram591_run0_eq : (box17503_1_gram590_left.bind (run row17503Orientation.signs 8 0x50a8504354a153a851a454a14381a3105198954384a193814381a0818031)) = box17503_1_gram591_run0 := by decide +kernel

private def box17503_1_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram591_run0.bind (run row17503Orientation.signs 7 0x50a8504354a153a851a454a14381))).map Grid.toRows)
private def box17503_1_gram591_run8 : Option (Grid 11) := box17503_1_gram591_run8Rows.map Grid.ofRows
private theorem box17503_1_gram591_run8_eq : (box17503_1_gram591_run0.bind (run row17503Orientation.signs 7 0x50a8504354a153a851a454a14381)) = box17503_1_gram591_run8 := by decide +kernel

private theorem box17503_1_gram591_run : box17503_1_gram590_left.bind (run row17503Orientation.signs 15 0x50a8504354a153a851a454a14381a3105198954384a193814381a0818031) = box17503_1_gram591_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x50a8504354a153a851a454a14381a3105198954384a193814381a0818031 box17503_1_gram591_run0_eq (box17503_1_gram591_run8_eq)

private def box17503_1_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram591_run8 0 0 1 10 (156200421425244) false).map Grid.toRows)
private def box17503_1_gram591_left : Option (Grid 11) := box17503_1_gram591_leftRows.map Grid.ofRows
private theorem box17503_1_gram591_left_eq : splitChild? row17503Orientation.signs box17503_1_gram591_run8 0 0 1 10 (156200421425244) false = box17503_1_gram591_left := by decide +kernel

private def box17503_1_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram591_run8 0 0 1 10 (156200421425244) true).map Grid.toRows)
private def box17503_1_gram591_right : Option (Grid 11) := box17503_1_gram591_rightRows.map Grid.ofRows
private theorem box17503_1_gram591_right_eq : splitChild? row17503Orientation.signs box17503_1_gram591_run8 0 0 1 10 (156200421425244) true = box17503_1_gram591_right := by decide +kernel

private def box17503_1_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram591_left.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a891a8a98591a4a94195a891a8a985954354a1a941))).map Grid.toRows)
private def box17503_1_gram592_run0 : Option (Grid 11) := box17503_1_gram592_run0Rows.map Grid.ofRows
private theorem box17503_1_gram592_run0_eq : (box17503_1_gram591_left.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a891a8a98591a4a94195a891a8a985954354a1a941)) = box17503_1_gram592_run0 := by decide +kernel

private def box17503_1_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram592_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a891a8a985))).map Grid.toRows)
private def box17503_1_gram592_run8 : Option (Grid 11) := box17503_1_gram592_run8Rows.map Grid.ofRows
private theorem box17503_1_gram592_run8_eq : (box17503_1_gram592_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a891a8a985)) = box17503_1_gram592_run8 := by decide +kernel

private def box17503_1_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram592_run8.bind (run row17503Orientation.signs 3 0x3190931091a4))).map Grid.toRows)
private def box17503_1_gram592_run16 : Option (Grid 11) := box17503_1_gram592_run16Rows.map Grid.ofRows
private theorem box17503_1_gram592_run16_eq : (box17503_1_gram592_run8.bind (run row17503Orientation.signs 3 0x3190931091a4)) = box17503_1_gram592_run16 := by decide +kernel

private theorem box17503_1_gram592_run : box17503_1_gram591_left.bind (run row17503Orientation.signs 19 0x3190931091a4905292a19381a941903195a891a8a98591a4a94195a891a8a985954354a1a941) = box17503_1_gram592_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x3190931091a4905292a19381a941903195a891a8a98591a4a94195a891a8a985954354a1a941 box17503_1_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x3190931091a4905292a19381a941903195a891a8a985 box17503_1_gram592_run8_eq (box17503_1_gram592_run16_eq))

def box17503_1_gram592 : Tree 11 := .close 19 0x3190931091a4905292a19381a941903195a891a8a98591a4a94195a891a8a985954354a1a941
private theorem box17503_1_gram592_checked : box17503_1_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram591_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram592_run (by decide +kernel)

private def box17503_1_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram591_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a8a1985198a98591a495a39381a94191a850a8a98591a495a3a381a081a941))).map Grid.toRows)
private def box17503_1_gram593_run0 : Option (Grid 11) := box17503_1_gram593_run0Rows.map Grid.ofRows
private theorem box17503_1_gram593_run0_eq : (box17503_1_gram591_right.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a8a1985198a98591a495a39381a94191a850a8a98591a495a3a381a081a941)) = box17503_1_gram593_run0 := by decide +kernel

private def box17503_1_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram593_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a8a1985198a98591a495a39381a941))).map Grid.toRows)
private def box17503_1_gram593_run8 : Option (Grid 11) := box17503_1_gram593_run8Rows.map Grid.ofRows
private theorem box17503_1_gram593_run8_eq : (box17503_1_gram593_run0.bind (run row17503Orientation.signs 8 0x905292a1a2519031215095a8a1985198a98591a495a39381a941)) = box17503_1_gram593_run8 := by decide +kernel

private def box17503_1_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram593_run8.bind (run row17503Orientation.signs 5 0x905292a1a25190312150))).map Grid.toRows)
private def box17503_1_gram593_run16 : Option (Grid 11) := box17503_1_gram593_run16Rows.map Grid.ofRows
private theorem box17503_1_gram593_run16_eq : (box17503_1_gram593_run8.bind (run row17503Orientation.signs 5 0x905292a1a25190312150)) = box17503_1_gram593_run16 := by decide +kernel

private theorem box17503_1_gram593_run : box17503_1_gram591_right.bind (run row17503Orientation.signs 21 0x905292a1a2519031215095a8a1985198a98591a495a39381a94191a850a8a98591a495a3a381a081a941) = box17503_1_gram593_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292a1a2519031215095a8a1985198a98591a495a39381a94191a850a8a98591a495a3a381a081a941 box17503_1_gram593_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a2519031215095a8a1985198a98591a495a39381a941 box17503_1_gram593_run8_eq (box17503_1_gram593_run16_eq))

def box17503_1_gram593 : Tree 11 := .close 21 0x905292a1a2519031215095a8a1985198a98591a495a39381a94191a850a8a98591a495a3a381a081a941
private theorem box17503_1_gram593_checked : box17503_1_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram591_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram593_run (by decide +kernel)

def box17503_1_gram591 : Tree 11 := .split 15 0x50a8504354a153a851a454a14381a3105198954384a193814381a0818031 1 10 (156200421425244) box17503_1_gram592 box17503_1_gram593
private theorem box17503_1_gram591_checked : box17503_1_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram590_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram591_run box17503_1_gram591_left_eq box17503_1_gram591_right_eq box17503_1_gram592_checked box17503_1_gram593_checked

private def box17503_1_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram590_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a981a3819381))).map Grid.toRows)
private def box17503_1_gram594_run0 : Option (Grid 11) := box17503_1_gram594_run0Rows.map Grid.ofRows
private theorem box17503_1_gram594_run0_eq : (box17503_1_gram590_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a981a3819381)) = box17503_1_gram594_run0 := by decide +kernel

private theorem box17503_1_gram594_run : box17503_1_gram590_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a981a3819381) = box17503_1_gram594_run0 :=
  box17503_1_gram594_run0_eq

def box17503_1_gram594 : Tree 11 := .close 7 0xa19491a8a98595a3a981a3819381
private theorem box17503_1_gram594_checked : box17503_1_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram590_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram594_run (by decide +kernel)

def box17503_1_gram590 : Tree 11 := .split 6 0x54a1519891a4a94153a891a8 1 8 (170019590148610) box17503_1_gram591 box17503_1_gram594
private theorem box17503_1_gram590_checked : box17503_1_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram588_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram590_run box17503_1_gram590_left_eq box17503_1_gram590_right_eq box17503_1_gram591_checked box17503_1_gram594_checked

def box17503_1_gram588 : Tree 11 := .split 5 0x91a451a440a1a371a941 8 10 (-117323378788146) box17503_1_gram589 box17503_1_gram590
private theorem box17503_1_gram588_checked : box17503_1_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram587_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram588_run box17503_1_gram588_left_eq box17503_1_gram588_right_eq box17503_1_gram589_checked box17503_1_gram590_checked

private def box17503_1_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram587_right.bind (run row17503Orientation.signs 8 0x41a991a8a98595a3a891a3919381a94191a4a194a94153a891a891a4a981))).map Grid.toRows)
private def box17503_1_gram595_run0 : Option (Grid 11) := box17503_1_gram595_run0Rows.map Grid.ofRows
private theorem box17503_1_gram595_run0_eq : (box17503_1_gram587_right.bind (run row17503Orientation.signs 8 0x41a991a8a98595a3a891a3919381a94191a4a194a94153a891a891a4a981)) = box17503_1_gram595_run0 := by decide +kernel

private def box17503_1_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram595_run0.bind (run row17503Orientation.signs 7 0x41a991a8a98595a3a891a3919381))).map Grid.toRows)
private def box17503_1_gram595_run8 : Option (Grid 11) := box17503_1_gram595_run8Rows.map Grid.ofRows
private theorem box17503_1_gram595_run8_eq : (box17503_1_gram595_run0.bind (run row17503Orientation.signs 7 0x41a991a8a98595a3a891a3919381)) = box17503_1_gram595_run8 := by decide +kernel

private theorem box17503_1_gram595_run : box17503_1_gram587_right.bind (run row17503Orientation.signs 15 0x41a991a8a98595a3a891a3919381a94191a4a194a94153a891a891a4a981) = box17503_1_gram595_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x41a991a8a98595a3a891a3919381a94191a4a194a94153a891a891a4a981 box17503_1_gram595_run0_eq (box17503_1_gram595_run8_eq)

def box17503_1_gram595 : Tree 11 := .close 15 0x41a991a8a98595a3a891a3919381a94191a4a194a94153a891a891a4a981
private theorem box17503_1_gram595_checked : box17503_1_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram587_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram595_run (by decide +kernel)

def box17503_1_gram587 : Tree 11 := .split 3 0x91a8a0818431 1 10 (169159435637610) box17503_1_gram588 box17503_1_gram595
theorem box17503_1_gram587_checked : box17503_1_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram587_run box17503_1_gram587_left_eq box17503_1_gram587_right_eq box17503_1_gram588_checked box17503_1_gram595_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
