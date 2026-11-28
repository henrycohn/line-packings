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
private def box17503_0_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram501_right.bind (run row17503Orientation.signs 4 0x91a4a94191a88431))).map Grid.toRows)
private def box17503_0_gram543_run0 : Option (Grid 11) := box17503_0_gram543_run0Rows.map Grid.ofRows
private theorem box17503_0_gram543_run0_eq : (box17503_0_gram501_right.bind (run row17503Orientation.signs 4 0x91a4a94191a88431)) = box17503_0_gram543_run0 := by decide +kernel

private theorem box17503_0_gram543_run : box17503_0_gram501_right.bind (run row17503Orientation.signs 4 0x91a4a94191a88431) = box17503_0_gram543_run0 :=
  box17503_0_gram543_run0_eq

private def box17503_0_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram543_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram543_left : Option (Grid 11) := box17503_0_gram543_leftRows.map Grid.ofRows
private theorem box17503_0_gram543_left_eq : splitChild? row17503Orientation.signs box17503_0_gram543_run0 0 0 1 10 (168634836135957) false = box17503_0_gram543_left := by decide +kernel

private def box17503_0_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram543_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram543_right : Option (Grid 11) := box17503_0_gram543_rightRows.map Grid.ofRows
private theorem box17503_0_gram543_right_eq : splitChild? row17503Orientation.signs box17503_0_gram543_run0 0 0 1 10 (168634836135957) true = box17503_0_gram543_right := by decide +kernel

private def box17503_0_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram543_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_0_gram544_run0 : Option (Grid 11) := box17503_0_gram544_run0Rows.map Grid.ofRows
private theorem box17503_0_gram544_run0_eq : (box17503_0_gram543_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_0_gram544_run0 := by decide +kernel

private theorem box17503_0_gram544_run : box17503_0_gram543_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_0_gram544_run0 :=
  box17503_0_gram544_run0_eq

private def box17503_0_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram544_run0 0 0 8 10 (-116609310415178) false).map Grid.toRows)
private def box17503_0_gram544_left : Option (Grid 11) := box17503_0_gram544_leftRows.map Grid.ofRows
private theorem box17503_0_gram544_left_eq : splitChild? row17503Orientation.signs box17503_0_gram544_run0 0 0 8 10 (-116609310415178) false = box17503_0_gram544_left := by decide +kernel

private def box17503_0_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram544_run0 0 0 8 10 (-116609310415178) true).map Grid.toRows)
private def box17503_0_gram544_right : Option (Grid 11) := box17503_0_gram544_rightRows.map Grid.ofRows
private theorem box17503_0_gram544_right_eq : splitChild? row17503Orientation.signs box17503_0_gram544_run0 0 0 8 10 (-116609310415178) true = box17503_0_gram544_right := by decide +kernel

private def box17503_0_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram544_left.bind (run row17503Orientation.signs 8 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381a941a31053a891a8a28591a4a981a081))).map Grid.toRows)
private def box17503_0_gram545_run0 : Option (Grid 11) := box17503_0_gram545_run0Rows.map Grid.ofRows
private theorem box17503_0_gram545_run0_eq : (box17503_0_gram544_left.bind (run row17503Orientation.signs 8 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381a941a31053a891a8a28591a4a981a081)) = box17503_0_gram545_run0 := by decide +kernel

private def box17503_0_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram545_run0.bind (run row17503Orientation.signs 8 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381))).map Grid.toRows)
private def box17503_0_gram545_run8 : Option (Grid 11) := box17503_0_gram545_run8Rows.map Grid.ofRows
private theorem box17503_0_gram545_run8_eq : (box17503_0_gram545_run0.bind (run row17503Orientation.signs 8 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381)) = box17503_0_gram545_run8 := by decide +kernel

private def box17503_0_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram545_run8.bind (run row17503Orientation.signs 8 0x312021a93295a98591a4a19492a39381a941))).map Grid.toRows)
private def box17503_0_gram545_run16 : Option (Grid 11) := box17503_0_gram545_run16Rows.map Grid.ofRows
private theorem box17503_0_gram545_run16_eq : (box17503_0_gram545_run8.bind (run row17503Orientation.signs 8 0x312021a93295a98591a4a19492a39381a941)) = box17503_0_gram545_run16 := by decide +kernel

private def box17503_0_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram545_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_0_gram545_run24 : Option (Grid 11) := box17503_0_gram545_run24Rows.map Grid.ofRows
private theorem box17503_0_gram545_run24_eq : (box17503_0_gram545_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_0_gram545_run24 := by decide +kernel

private theorem box17503_0_gram545_run : box17503_0_gram544_left.bind (run row17503Orientation.signs 25 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381a941a31053a891a8a28591a4a981a081) = box17503_0_gram545_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381a941a31053a891a8a28591a4a981a081 box17503_0_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381 box17503_0_gram545_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a93295a98591a4a19492a39381a941 box17503_0_gram545_run16_eq (box17503_0_gram545_run24_eq)))

def box17503_0_gram545 : Tree 11 := .close 25 0x312021a93295a98591a4a19492a39381a94181a995a853a891a8a98591a495a39381a941a31053a891a8a28591a4a981a081
private theorem box17503_0_gram545_checked : box17503_0_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram544_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram545_run (by decide +kernel)

private def box17503_0_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram544_right.bind (run row17503Orientation.signs 4 0x91a4a94153a891a8))).map Grid.toRows)
private def box17503_0_gram546_run0 : Option (Grid 11) := box17503_0_gram546_run0Rows.map Grid.ofRows
private theorem box17503_0_gram546_run0_eq : (box17503_0_gram544_right.bind (run row17503Orientation.signs 4 0x91a4a94153a891a8)) = box17503_0_gram546_run0 := by decide +kernel

private theorem box17503_0_gram546_run : box17503_0_gram544_right.bind (run row17503Orientation.signs 4 0x91a4a94153a891a8) = box17503_0_gram546_run0 :=
  box17503_0_gram546_run0_eq

private def box17503_0_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram546_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram546_left : Option (Grid 11) := box17503_0_gram546_leftRows.map Grid.ofRows
private theorem box17503_0_gram546_left_eq : splitChild? row17503Orientation.signs box17503_0_gram546_run0 0 0 1 8 (169508286910362) false = box17503_0_gram546_left := by decide +kernel

private def box17503_0_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram546_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram546_right : Option (Grid 11) := box17503_0_gram546_rightRows.map Grid.ofRows
private theorem box17503_0_gram546_right_eq : splitChild? row17503Orientation.signs box17503_0_gram546_run0 0 0 1 8 (169508286910362) true = box17503_0_gram546_right := by decide +kernel

private def box17503_0_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram546_left.bind (run row17503Orientation.signs 8 0x51a454a151a44381519884a19381a081))).map Grid.toRows)
private def box17503_0_gram547_run0 : Option (Grid 11) := box17503_0_gram547_run0Rows.map Grid.ofRows
private theorem box17503_0_gram547_run0_eq : (box17503_0_gram546_left.bind (run row17503Orientation.signs 8 0x51a454a151a44381519884a19381a081)) = box17503_0_gram547_run0 := by decide +kernel

private theorem box17503_0_gram547_run : box17503_0_gram546_left.bind (run row17503Orientation.signs 8 0x51a454a151a44381519884a19381a081) = box17503_0_gram547_run0 :=
  box17503_0_gram547_run0_eq

private def box17503_0_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram547_run0 0 0 1 10 (155628454705762) false).map Grid.toRows)
private def box17503_0_gram547_left : Option (Grid 11) := box17503_0_gram547_leftRows.map Grid.ofRows
private theorem box17503_0_gram547_left_eq : splitChild? row17503Orientation.signs box17503_0_gram547_run0 0 0 1 10 (155628454705762) false = box17503_0_gram547_left := by decide +kernel

private def box17503_0_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram547_run0 0 0 1 10 (155628454705762) true).map Grid.toRows)
private def box17503_0_gram547_right : Option (Grid 11) := box17503_0_gram547_rightRows.map Grid.ofRows
private theorem box17503_0_gram547_right_eq : splitChild? row17503Orientation.signs box17503_0_gram547_run0 0 0 1 10 (155628454705762) true = box17503_0_gram547_right := by decide +kernel

private def box17503_0_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram547_left.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a8a98591a4a94195a891a850a8a9859543504354a140a1a941))).map Grid.toRows)
private def box17503_0_gram548_run0 : Option (Grid 11) := box17503_0_gram548_run0Rows.map Grid.ofRows
private theorem box17503_0_gram548_run0_eq : (box17503_0_gram547_left.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a8a98591a4a94195a891a850a8a9859543504354a140a1a941)) = box17503_0_gram548_run0 := by decide +kernel

private def box17503_0_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram548_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a8a98591a4a94195a8))).map Grid.toRows)
private def box17503_0_gram548_run8 : Option (Grid 11) := box17503_0_gram548_run8Rows.map Grid.ofRows
private theorem box17503_0_gram548_run8_eq : (box17503_0_gram548_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941903195a8a98591a4a94195a8)) = box17503_0_gram548_run8 := by decide +kernel

private def box17503_0_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram548_run8.bind (run row17503Orientation.signs 5 0x3190931091a4905292a1))).map Grid.toRows)
private def box17503_0_gram548_run16 : Option (Grid 11) := box17503_0_gram548_run16Rows.map Grid.ofRows
private theorem box17503_0_gram548_run16_eq : (box17503_0_gram548_run8.bind (run row17503Orientation.signs 5 0x3190931091a4905292a1)) = box17503_0_gram548_run16 := by decide +kernel

private theorem box17503_0_gram548_run : box17503_0_gram547_left.bind (run row17503Orientation.signs 21 0x3190931091a4905292a19381a941903195a8a98591a4a94195a891a850a8a9859543504354a140a1a941) = box17503_0_gram548_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x3190931091a4905292a19381a941903195a8a98591a4a94195a891a850a8a9859543504354a140a1a941 box17503_0_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x3190931091a4905292a19381a941903195a8a98591a4a94195a8 box17503_0_gram548_run8_eq (box17503_0_gram548_run16_eq))

def box17503_0_gram548 : Tree 11 := .close 21 0x3190931091a4905292a19381a941903195a8a98591a4a94195a891a850a8a9859543504354a140a1a941
private theorem box17503_0_gram548_checked : box17503_0_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram547_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram548_run (by decide +kernel)

private def box17503_0_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram547_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a371a94191a8))).map Grid.toRows)
private def box17503_0_gram549_run0 : Option (Grid 11) := box17503_0_gram549_run0Rows.map Grid.ofRows
private theorem box17503_0_gram549_run0_eq : (box17503_0_gram547_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a371a94191a8)) = box17503_0_gram549_run0 := by decide +kernel

private theorem box17503_0_gram549_run : box17503_0_gram547_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a371a94191a8) = box17503_0_gram549_run0 :=
  box17503_0_gram549_run0_eq

def box17503_0_gram549 : Tree 11 := .close 7 0xa19491a8a98595a3a371a94191a8
private theorem box17503_0_gram549_checked : box17503_0_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram547_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram549_run (by decide +kernel)

def box17503_0_gram547 : Tree 11 := .split 8 0x51a454a151a44381519884a19381a081 1 10 (155628454705762) box17503_0_gram548 box17503_0_gram549
private theorem box17503_0_gram547_checked : box17503_0_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram546_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram547_run box17503_0_gram547_left_eq box17503_0_gram547_right_eq box17503_0_gram548_checked box17503_0_gram549_checked

private def box17503_0_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram546_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a981a3819381))).map Grid.toRows)
private def box17503_0_gram550_run0 : Option (Grid 11) := box17503_0_gram550_run0Rows.map Grid.ofRows
private theorem box17503_0_gram550_run0_eq : (box17503_0_gram546_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a981a3819381)) = box17503_0_gram550_run0 := by decide +kernel

private theorem box17503_0_gram550_run : box17503_0_gram546_right.bind (run row17503Orientation.signs 7 0xa19491a8a98595a3a981a3819381) = box17503_0_gram550_run0 :=
  box17503_0_gram550_run0_eq

def box17503_0_gram550 : Tree 11 := .close 7 0xa19491a8a98595a3a981a3819381
private theorem box17503_0_gram550_checked : box17503_0_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram546_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram550_run (by decide +kernel)

def box17503_0_gram546 : Tree 11 := .split 4 0x91a4a94153a891a8 1 8 (169508286910362) box17503_0_gram547 box17503_0_gram550
private theorem box17503_0_gram546_checked : box17503_0_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram544_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram546_run box17503_0_gram546_left_eq box17503_0_gram546_right_eq box17503_0_gram547_checked box17503_0_gram550_checked

def box17503_0_gram544 : Tree 11 := .split 1 0xa371 8 10 (-116609310415178) box17503_0_gram545 box17503_0_gram546
private theorem box17503_0_gram544_checked : box17503_0_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram543_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram544_run box17503_0_gram544_left_eq box17503_0_gram544_right_eq box17503_0_gram545_checked box17503_0_gram546_checked

private def box17503_0_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram543_right.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a29343919381a94181a953a8a19891a4a941a31091a891a4a981a081))).map Grid.toRows)
private def box17503_0_gram551_run0 : Option (Grid 11) := box17503_0_gram551_run0Rows.map Grid.ofRows
private theorem box17503_0_gram551_run0_eq : (box17503_0_gram543_right.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a29343919381a94181a953a8a19891a4a941a31091a891a4a981a081)) = box17503_0_gram551_run0 := by decide +kernel

private def box17503_0_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram551_run0.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a29343919381a94181a953a8))).map Grid.toRows)
private def box17503_0_gram551_run8 : Option (Grid 11) := box17503_0_gram551_run8Rows.map Grid.ofRows
private theorem box17503_0_gram551_run8_eq : (box17503_0_gram551_run0.bind (run row17503Orientation.signs 8 0x312032a521a551a454a3a29343919381a94181a953a8)) = box17503_0_gram551_run8 := by decide +kernel

private def box17503_0_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram551_run8.bind (run row17503Orientation.signs 3 0x312032a521a5))).map Grid.toRows)
private def box17503_0_gram551_run16 : Option (Grid 11) := box17503_0_gram551_run16Rows.map Grid.ofRows
private theorem box17503_0_gram551_run16_eq : (box17503_0_gram551_run8.bind (run row17503Orientation.signs 3 0x312032a521a5)) = box17503_0_gram551_run16 := by decide +kernel

private theorem box17503_0_gram551_run : box17503_0_gram543_right.bind (run row17503Orientation.signs 19 0x312032a521a551a454a3a29343919381a94181a953a8a19891a4a941a31091a891a4a981a081) = box17503_0_gram551_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x312032a521a551a454a3a29343919381a94181a953a8a19891a4a941a31091a891a4a981a081 box17503_0_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a521a551a454a3a29343919381a94181a953a8 box17503_0_gram551_run8_eq (box17503_0_gram551_run16_eq))

def box17503_0_gram551 : Tree 11 := .close 19 0x312032a521a551a454a3a29343919381a94181a953a8a19891a4a941a31091a891a4a981a081
private theorem box17503_0_gram551_checked : box17503_0_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram543_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram551_run (by decide +kernel)

def box17503_0_gram543 : Tree 11 := .split 4 0x91a4a94191a88431 1 10 (168634836135957) box17503_0_gram544 box17503_0_gram551
theorem box17503_0_gram543_checked : box17503_0_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram501_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram543_run box17503_0_gram543_left_eq box17503_0_gram543_right_eq box17503_0_gram544_checked box17503_0_gram551_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
