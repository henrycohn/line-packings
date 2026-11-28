module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram339_run : box17503_5_gram338_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram338_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram338_left

private def box17503_5_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram338_left 0 0 8 10 (-145725307807677) false).map Grid.toRows)
private def box17503_5_gram339_left : Option (Grid 11) := box17503_5_gram339_leftRows.map Grid.ofRows
private theorem box17503_5_gram339_left_eq : splitChild? row17503Orientation.signs box17503_5_gram338_left 0 0 8 10 (-145725307807677) false = box17503_5_gram339_left := by decide +kernel

private def box17503_5_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram338_left 0 0 8 10 (-145725307807677) true).map Grid.toRows)
private def box17503_5_gram339_right : Option (Grid 11) := box17503_5_gram339_rightRows.map Grid.ofRows
private theorem box17503_5_gram339_right_eq : splitChild? row17503Orientation.signs box17503_5_gram338_left 0 0 8 10 (-145725307807677) true = box17503_5_gram339_right := by decide +kernel

private def box17503_5_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram339_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
private def box17503_5_gram340_run0 : Option (Grid 11) := box17503_5_gram340_run0Rows.map Grid.ofRows
private theorem box17503_5_gram340_run0_eq : (box17503_5_gram339_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_5_gram340_run0 := by decide +kernel

private theorem box17503_5_gram340_run : box17503_5_gram339_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_5_gram340_run0 :=
  box17503_5_gram340_run0_eq

private def box17503_5_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram340_run0 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram340_left : Option (Grid 11) := box17503_5_gram340_leftRows.map Grid.ofRows
private theorem box17503_5_gram340_left_eq : splitChild? row17503Orientation.signs box17503_5_gram340_run0 0 0 1 8 (48432248166740) false = box17503_5_gram340_left := by decide +kernel

private def box17503_5_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram340_run0 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram340_right : Option (Grid 11) := box17503_5_gram340_rightRows.map Grid.ofRows
private theorem box17503_5_gram340_right_eq : splitChild? row17503Orientation.signs box17503_5_gram340_run0 0 0 1 8 (48432248166740) true = box17503_5_gram340_right := by decide +kernel

private def box17503_5_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram340_left.bind (run row17503Orientation.signs 4 0x8671618387312180))).map Grid.toRows)
private def box17503_5_gram341_run0 : Option (Grid 11) := box17503_5_gram341_run0Rows.map Grid.ofRows
private theorem box17503_5_gram341_run0_eq : (box17503_5_gram340_left.bind (run row17503Orientation.signs 4 0x8671618387312180)) = box17503_5_gram341_run0 := by decide +kernel

private theorem box17503_5_gram341_run : box17503_5_gram340_left.bind (run row17503Orientation.signs 4 0x8671618387312180) = box17503_5_gram341_run0 :=
  box17503_5_gram341_run0_eq

private def box17503_5_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram341_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram341_left : Option (Grid 11) := box17503_5_gram341_leftRows.map Grid.ofRows
private theorem box17503_5_gram341_left_eq : splitChild? row17503Orientation.signs box17503_5_gram341_run0 0 0 1 10 (120189499548353) false = box17503_5_gram341_left := by decide +kernel

private def box17503_5_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram341_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram341_right : Option (Grid 11) := box17503_5_gram341_rightRows.map Grid.ofRows
private theorem box17503_5_gram341_right_eq : splitChild? row17503Orientation.signs box17503_5_gram341_run0 0 0 1 10 (120189499548353) true = box17503_5_gram341_right := by decide +kernel

private def box17503_5_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram341_left.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a460844281408184a0a980a081a04190414210408184a1))).map Grid.toRows)
private def box17503_5_gram342_run0 : Option (Grid 11) := box17503_5_gram342_run0Rows.map Grid.ofRows
private theorem box17503_5_gram342_run0_eq : (box17503_5_gram341_left.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a460844281408184a0a980a081a04190414210408184a1)) = box17503_5_gram342_run0 := by decide +kernel

private def box17503_5_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram342_run0.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a4608442814081))).map Grid.toRows)
private def box17503_5_gram342_run8 : Option (Grid 11) := box17503_5_gram342_run8Rows.map Grid.ofRows
private theorem box17503_5_gram342_run8_eq : (box17503_5_gram342_run0.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a4608442814081)) = box17503_5_gram342_run8 := by decide +kernel

private def box17503_5_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram342_run8.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062))).map Grid.toRows)
private def box17503_5_gram342_run16 : Option (Grid 11) := box17503_5_gram342_run16Rows.map Grid.ofRows
private theorem box17503_5_gram342_run16_eq : (box17503_5_gram342_run8.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062)) = box17503_5_gram342_run16 := by decide +kernel

private def box17503_5_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram342_run16.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a4))).map Grid.toRows)
private def box17503_5_gram342_run24 : Option (Grid 11) := box17503_5_gram342_run24Rows.map Grid.ofRows
private theorem box17503_5_gram342_run24_eq : (box17503_5_gram342_run16.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a4)) = box17503_5_gram342_run24 := by decide +kernel

private def box17503_5_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram342_run24.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194))).map Grid.toRows)
private def box17503_5_gram342_run32 : Option (Grid 11) := box17503_5_gram342_run32Rows.map Grid.ofRows
private theorem box17503_5_gram342_run32_eq : (box17503_5_gram342_run24.bind (run row17503Orientation.signs 8 0x864286714280824084206120429682a5a2856194)) = box17503_5_gram342_run32 := by decide +kernel

private def box17503_5_gram342_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram342_run32.bind (run row17503Orientation.signs 2 0x86428671))).map Grid.toRows)
private def box17503_5_gram342_run40 : Option (Grid 11) := box17503_5_gram342_run40Rows.map Grid.ofRows
private theorem box17503_5_gram342_run40_eq : (box17503_5_gram342_run32.bind (run row17503Orientation.signs 2 0x86428671)) = box17503_5_gram342_run40 := by decide +kernel

private theorem box17503_5_gram342_run : box17503_5_gram341_left.bind (run row17503Orientation.signs 42 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a460844281408184a0a980a081a04190414210408184a1) = box17503_5_gram342_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a460844281408184a0a980a081a04190414210408184a1 box17503_5_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a4608442814081 box17503_5_gram342_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062 box17503_5_gram342_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a4 box17503_5_gram342_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x864286714280824084206120429682a5a2856194 box17503_5_gram342_run32_eq (box17503_5_gram342_run40_eq)))))

def box17503_5_gram342 : Tree 11 := .close 42 0x864286714280824084206120429682a5a2856194918282a12180a2406420429682a592a491a460844280a940a240642082a59062408184a04280a24092a460844281408184a0a980a081a04190414210408184a1
private theorem box17503_5_gram342_checked : box17503_5_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram341_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram342_run (by decide +kernel)

private def box17503_5_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram341_right.bind (run row17503Orientation.signs 8 0x92a1a980a04190414081867191a461a484a1))).map Grid.toRows)
private def box17503_5_gram343_run0 : Option (Grid 11) := box17503_5_gram343_run0Rows.map Grid.ofRows
private theorem box17503_5_gram343_run0_eq : (box17503_5_gram341_right.bind (run row17503Orientation.signs 8 0x92a1a980a04190414081867191a461a484a1)) = box17503_5_gram343_run0 := by decide +kernel

private def box17503_5_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram343_run0.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_5_gram343_run8 : Option (Grid 11) := box17503_5_gram343_run8Rows.map Grid.ofRows
private theorem box17503_5_gram343_run8_eq : (box17503_5_gram343_run0.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_5_gram343_run8 := by decide +kernel

private theorem box17503_5_gram343_run : box17503_5_gram341_right.bind (run row17503Orientation.signs 9 0x92a1a980a04190414081867191a461a484a1) = box17503_5_gram343_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x92a1a980a04190414081867191a461a484a1 box17503_5_gram343_run0_eq (box17503_5_gram343_run8_eq)

private def box17503_5_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram343_run8 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram343_left : Option (Grid 11) := box17503_5_gram343_leftRows.map Grid.ofRows
private theorem box17503_5_gram343_left_eq : splitChild? row17503Orientation.signs box17503_5_gram343_run8 0 0 8 10 (-171261116067001) false = box17503_5_gram343_left := by decide +kernel

private def box17503_5_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram343_run8 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram343_right : Option (Grid 11) := box17503_5_gram343_rightRows.map Grid.ofRows
private theorem box17503_5_gram343_right_eq : splitChild? row17503Orientation.signs box17503_5_gram343_run8 0 0 8 10 (-171261116067001) true = box17503_5_gram343_right := by decide +kernel

private def box17503_5_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram343_left.bind (run row17503Orientation.signs 8 0x6294926464829281428082408420429692a4408184a0a980648042806420408184a042814081a04184a04210408184a0))).map Grid.toRows)
private def box17503_5_gram344_run0 : Option (Grid 11) := box17503_5_gram344_run0Rows.map Grid.ofRows
private theorem box17503_5_gram344_run0_eq : (box17503_5_gram343_left.bind (run row17503Orientation.signs 8 0x6294926464829281428082408420429692a4408184a0a980648042806420408184a042814081a04184a04210408184a0)) = box17503_5_gram344_run0 := by decide +kernel

private def box17503_5_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram344_run0.bind (run row17503Orientation.signs 8 0x6294926464829281428082408420429692a4408184a0a9806480428064204081))).map Grid.toRows)
private def box17503_5_gram344_run8 : Option (Grid 11) := box17503_5_gram344_run8Rows.map Grid.ofRows
private theorem box17503_5_gram344_run8_eq : (box17503_5_gram344_run0.bind (run row17503Orientation.signs 8 0x6294926464829281428082408420429692a4408184a0a9806480428064204081)) = box17503_5_gram344_run8 := by decide +kernel

private def box17503_5_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram344_run8.bind (run row17503Orientation.signs 8 0x62949264648292814280824084204296))).map Grid.toRows)
private def box17503_5_gram344_run16 : Option (Grid 11) := box17503_5_gram344_run16Rows.map Grid.ofRows
private theorem box17503_5_gram344_run16_eq : (box17503_5_gram344_run8.bind (run row17503Orientation.signs 8 0x62949264648292814280824084204296)) = box17503_5_gram344_run16 := by decide +kernel

private theorem box17503_5_gram344_run : box17503_5_gram343_left.bind (run row17503Orientation.signs 24 0x6294926464829281428082408420429692a4408184a0a980648042806420408184a042814081a04184a04210408184a0) = box17503_5_gram344_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x6294926464829281428082408420429692a4408184a0a980648042806420408184a042814081a04184a04210408184a0 box17503_5_gram344_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x6294926464829281428082408420429692a4408184a0a9806480428064204081 box17503_5_gram344_run8_eq (box17503_5_gram344_run16_eq))

def box17503_5_gram344 : Tree 11 := .close 24 0x6294926464829281428082408420429692a4408184a0a980648042806420408184a042814081a04184a04210408184a0
private theorem box17503_5_gram344_checked : box17503_5_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram343_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram344_run (by decide +kernel)

private theorem box17503_5_gram345_run : box17503_5_gram343_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram343_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram343_right

private def box17503_5_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram343_right 0 0 1 8 (23704802140143) false).map Grid.toRows)
private def box17503_5_gram345_left : Option (Grid 11) := box17503_5_gram345_leftRows.map Grid.ofRows
private theorem box17503_5_gram345_left_eq : splitChild? row17503Orientation.signs box17503_5_gram343_right 0 0 1 8 (23704802140143) false = box17503_5_gram345_left := by decide +kernel

private def box17503_5_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram343_right 0 0 1 8 (23704802140143) true).map Grid.toRows)
private def box17503_5_gram345_right : Option (Grid 11) := box17503_5_gram345_rightRows.map Grid.ofRows
private theorem box17503_5_gram345_right_eq : splitChild? row17503Orientation.signs box17503_5_gram343_right 0 0 1 8 (23704802140143) true = box17503_5_gram345_right := by decide +kernel

private def box17503_5_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram345_left.bind (run row17503Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box17503_5_gram346_run0 : Option (Grid 11) := box17503_5_gram346_run0Rows.map Grid.ofRows
private theorem box17503_5_gram346_run0_eq : (box17503_5_gram345_left.bind (run row17503Orientation.signs 3 0x81a787a18731)) = box17503_5_gram346_run0 := by decide +kernel

private theorem box17503_5_gram346_run : box17503_5_gram345_left.bind (run row17503Orientation.signs 3 0x81a787a18731) = box17503_5_gram346_run0 :=
  box17503_5_gram346_run0_eq

def box17503_5_gram346 : Tree 11 := .close 3 0x81a787a18731
private theorem box17503_5_gram346_checked : box17503_5_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram345_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram346_run (by decide +kernel)

private def box17503_5_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram345_right.bind (run row17503Orientation.signs 8 0xa290a280a94082a5a285908482549062605242814081927184a042a0218050a8608484a19781a081908140818031))).map Grid.toRows)
private def box17503_5_gram347_run0 : Option (Grid 11) := box17503_5_gram347_run0Rows.map Grid.ofRows
private theorem box17503_5_gram347_run0_eq : (box17503_5_gram345_right.bind (run row17503Orientation.signs 8 0xa290a280a94082a5a285908482549062605242814081927184a042a0218050a8608484a19781a081908140818031)) = box17503_5_gram347_run0 := by decide +kernel

private def box17503_5_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram347_run0.bind (run row17503Orientation.signs 8 0xa290a280a94082a5a285908482549062605242814081927184a042a02180))).map Grid.toRows)
private def box17503_5_gram347_run8 : Option (Grid 11) := box17503_5_gram347_run8Rows.map Grid.ofRows
private theorem box17503_5_gram347_run8_eq : (box17503_5_gram347_run0.bind (run row17503Orientation.signs 8 0xa290a280a94082a5a285908482549062605242814081927184a042a02180)) = box17503_5_gram347_run8 := by decide +kernel

private def box17503_5_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram347_run8.bind (run row17503Orientation.signs 7 0xa290a280a94082a5a28590848254))).map Grid.toRows)
private def box17503_5_gram347_run16 : Option (Grid 11) := box17503_5_gram347_run16Rows.map Grid.ofRows
private theorem box17503_5_gram347_run16_eq : (box17503_5_gram347_run8.bind (run row17503Orientation.signs 7 0xa290a280a94082a5a28590848254)) = box17503_5_gram347_run16 := by decide +kernel

private theorem box17503_5_gram347_run : box17503_5_gram345_right.bind (run row17503Orientation.signs 23 0xa290a280a94082a5a285908482549062605242814081927184a042a0218050a8608484a19781a081908140818031) = box17503_5_gram347_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa290a280a94082a5a285908482549062605242814081927184a042a0218050a8608484a19781a081908140818031 box17503_5_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa290a280a94082a5a285908482549062605242814081927184a042a02180 box17503_5_gram347_run8_eq (box17503_5_gram347_run16_eq))

def box17503_5_gram347 : Tree 11 := .close 23 0xa290a280a94082a5a285908482549062605242814081927184a042a0218050a8608484a19781a081908140818031
private theorem box17503_5_gram347_checked : box17503_5_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram345_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram347_run (by decide +kernel)

def box17503_5_gram345 : Tree 11 := .split 0 0x0 1 8 (23704802140143) box17503_5_gram346 box17503_5_gram347
private theorem box17503_5_gram345_checked : box17503_5_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram343_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram345_run box17503_5_gram345_left_eq box17503_5_gram345_right_eq box17503_5_gram346_checked box17503_5_gram347_checked

def box17503_5_gram343 : Tree 11 := .split 9 0x92a1a980a04190414081867191a461a484a1 8 10 (-171261116067001) box17503_5_gram344 box17503_5_gram345
private theorem box17503_5_gram343_checked : box17503_5_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram341_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram343_run box17503_5_gram343_left_eq box17503_5_gram343_right_eq box17503_5_gram344_checked box17503_5_gram345_checked

def box17503_5_gram341 : Tree 11 := .split 4 0x8671618387312180 1 10 (120189499548353) box17503_5_gram342 box17503_5_gram343
private theorem box17503_5_gram341_checked : box17503_5_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram340_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram341_run box17503_5_gram341_left_eq box17503_5_gram341_right_eq box17503_5_gram342_checked box17503_5_gram343_checked

private def box17503_5_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram340_right.bind (run row17503Orientation.signs 3 0x321021808031))).map Grid.toRows)
private def box17503_5_gram348_run0 : Option (Grid 11) := box17503_5_gram348_run0Rows.map Grid.ofRows
private theorem box17503_5_gram348_run0_eq : (box17503_5_gram340_right.bind (run row17503Orientation.signs 3 0x321021808031)) = box17503_5_gram348_run0 := by decide +kernel

private theorem box17503_5_gram348_run : box17503_5_gram340_right.bind (run row17503Orientation.signs 3 0x321021808031) = box17503_5_gram348_run0 :=
  box17503_5_gram348_run0_eq

private def box17503_5_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram348_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram348_left : Option (Grid 11) := box17503_5_gram348_leftRows.map Grid.ofRows
private theorem box17503_5_gram348_left_eq : splitChild? row17503Orientation.signs box17503_5_gram348_run0 0 0 1 10 (120189499548353) false = box17503_5_gram348_left := by decide +kernel

private def box17503_5_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram348_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram348_right : Option (Grid 11) := box17503_5_gram348_rightRows.map Grid.ofRows
private theorem box17503_5_gram348_right_eq : splitChild? row17503Orientation.signs box17503_5_gram348_run0 0 0 1 10 (120189499548353) true = box17503_5_gram348_right := by decide +kernel

private def box17503_5_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram348_left.bind (run row17503Orientation.signs 4 0x42a14210408184a1))).map Grid.toRows)
private def box17503_5_gram349_run0 : Option (Grid 11) := box17503_5_gram349_run0Rows.map Grid.ofRows
private theorem box17503_5_gram349_run0_eq : (box17503_5_gram348_left.bind (run row17503Orientation.signs 4 0x42a14210408184a1)) = box17503_5_gram349_run0 := by decide +kernel

private theorem box17503_5_gram349_run : box17503_5_gram348_left.bind (run row17503Orientation.signs 4 0x42a14210408184a1) = box17503_5_gram349_run0 :=
  box17503_5_gram349_run0_eq

private def box17503_5_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram349_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram349_left : Option (Grid 11) := box17503_5_gram349_leftRows.map Grid.ofRows
private theorem box17503_5_gram349_left_eq : splitChild? row17503Orientation.signs box17503_5_gram349_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram349_left := by decide +kernel

private def box17503_5_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram349_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram349_right : Option (Grid 11) := box17503_5_gram349_rightRows.map Grid.ofRows
private theorem box17503_5_gram349_right_eq : splitChild? row17503Orientation.signs box17503_5_gram349_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram349_right := by decide +kernel

private def box17503_5_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram349_left.bind (run row17503Orientation.signs 3 0x84a0a0419041))).map Grid.toRows)
private def box17503_5_gram350_run0 : Option (Grid 11) := box17503_5_gram350_run0Rows.map Grid.ofRows
private theorem box17503_5_gram350_run0_eq : (box17503_5_gram349_left.bind (run row17503Orientation.signs 3 0x84a0a0419041)) = box17503_5_gram350_run0 := by decide +kernel

private theorem box17503_5_gram350_run : box17503_5_gram349_left.bind (run row17503Orientation.signs 3 0x84a0a0419041) = box17503_5_gram350_run0 :=
  box17503_5_gram350_run0_eq

private def box17503_5_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram350_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram350_left : Option (Grid 11) := box17503_5_gram350_leftRows.map Grid.ofRows
private theorem box17503_5_gram350_left_eq : splitChild? row17503Orientation.signs box17503_5_gram350_run0 0 0 1 8 (73159694193337) false = box17503_5_gram350_left := by decide +kernel

private def box17503_5_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram350_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram350_right : Option (Grid 11) := box17503_5_gram350_rightRows.map Grid.ofRows
private theorem box17503_5_gram350_right_eq : splitChild? row17503Orientation.signs box17503_5_gram350_run0 0 0 1 8 (73159694193337) true = box17503_5_gram350_right := by decide +kernel

private def box17503_5_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram350_left.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a48254605284a0a980428050a871a474a17481a08140818031))).map Grid.toRows)
private def box17503_5_gram351_run0 : Option (Grid 11) := box17503_5_gram351_run0Rows.map Grid.ofRows
private theorem box17503_5_gram351_run0_eq : (box17503_5_gram350_left.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a48254605284a0a980428050a871a474a17481a08140818031)) = box17503_5_gram351_run0 := by decide +kernel

private def box17503_5_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram351_run0.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a48254605284a0a980))).map Grid.toRows)
private def box17503_5_gram351_run8 : Option (Grid 11) := box17503_5_gram351_run8Rows.map Grid.ofRows
private theorem box17503_5_gram351_run8_eq : (box17503_5_gram351_run0.bind (run row17503Orientation.signs 8 0x42767281428021806420729682a5a28592a48254605284a0a980)) = box17503_5_gram351_run8 := by decide +kernel

private def box17503_5_gram351_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram351_run8.bind (run row17503Orientation.signs 5 0x42767281428021806420))).map Grid.toRows)
private def box17503_5_gram351_run16 : Option (Grid 11) := box17503_5_gram351_run16Rows.map Grid.ofRows
private theorem box17503_5_gram351_run16_eq : (box17503_5_gram351_run8.bind (run row17503Orientation.signs 5 0x42767281428021806420)) = box17503_5_gram351_run16 := by decide +kernel

private theorem box17503_5_gram351_run : box17503_5_gram350_left.bind (run row17503Orientation.signs 21 0x42767281428021806420729682a5a28592a48254605284a0a980428050a871a474a17481a08140818031) = box17503_5_gram351_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x42767281428021806420729682a5a28592a48254605284a0a980428050a871a474a17481a08140818031 box17503_5_gram351_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x42767281428021806420729682a5a28592a48254605284a0a980 box17503_5_gram351_run8_eq (box17503_5_gram351_run16_eq))

def box17503_5_gram351 : Tree 11 := .close 21 0x42767281428021806420729682a5a28592a48254605284a0a980428050a871a474a17481a08140818031
private theorem box17503_5_gram351_checked : box17503_5_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram350_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram351_run (by decide +kernel)

private def box17503_5_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram350_right.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a9804280218082a5a28591847481a081408182318031))).map Grid.toRows)
private def box17503_5_gram352_run0 : Option (Grid 11) := box17503_5_gram352_run0Rows.map Grid.ofRows
private theorem box17503_5_gram352_run0_eq : (box17503_5_gram350_right.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a9804280218082a5a28591847481a081408182318031)) = box17503_5_gram352_run0 := by decide +kernel

private def box17503_5_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram352_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a98042802180))).map Grid.toRows)
private def box17503_5_gram352_run8 : Option (Grid 11) := box17503_5_gram352_run8Rows.map Grid.ofRows
private theorem box17503_5_gram352_run8_eq : (box17503_5_gram352_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a98042802180)) = box17503_5_gram352_run8 := by decide +kernel

private def box17503_5_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram352_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a285))).map Grid.toRows)
private def box17503_5_gram352_run16 : Option (Grid 11) := box17503_5_gram352_run16Rows.map Grid.ofRows
private theorem box17503_5_gram352_run16_eq : (box17503_5_gram352_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a285)) = box17503_5_gram352_run16 := by decide +kernel

private def box17503_5_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram352_run16.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a29762))).map Grid.toRows)
private def box17503_5_gram352_run24 : Option (Grid 11) := box17503_5_gram352_run24Rows.map Grid.ofRows
private theorem box17503_5_gram352_run24_eq : (box17503_5_gram352_run16.bind (run row17503Orientation.signs 8 0x8642867187214280218082408420612072964276619491a29762)) = box17503_5_gram352_run24 := by decide +kernel

private def box17503_5_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram352_run24.bind (run row17503Orientation.signs 5 0x86428671872142802180))).map Grid.toRows)
private def box17503_5_gram352_run32 : Option (Grid 11) := box17503_5_gram352_run32Rows.map Grid.ofRows
private theorem box17503_5_gram352_run32_eq : (box17503_5_gram352_run24.bind (run row17503Orientation.signs 5 0x86428671872142802180)) = box17503_5_gram352_run32 := by decide +kernel

private theorem box17503_5_gram352_run : box17503_5_gram350_right.bind (run row17503Orientation.signs 37 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a9804280218082a5a28591847481a081408182318031) = box17503_5_gram352_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a9804280218082a5a28591847481a081408182318031 box17503_5_gram352_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a98042802180 box17503_5_gram352_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a285 box17503_5_gram352_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8642867187214280218082408420612072964276619491a29762 box17503_5_gram352_run24_eq (box17503_5_gram352_run32_eq))))

def box17503_5_gram352 : Tree 11 := .close 37 0x8642867187214280218082408420612072964276619491a2976292a172a1a98021806420729682a5a28591a274a192a1a0418231a9804280218082a5a28591847481a081408182318031
private theorem box17503_5_gram352_checked : box17503_5_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram350_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram352_run (by decide +kernel)

def box17503_5_gram350 : Tree 11 := .split 3 0x84a0a0419041 1 8 (73159694193337) box17503_5_gram351 box17503_5_gram352
private theorem box17503_5_gram350_checked : box17503_5_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram349_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram350_run box17503_5_gram350_left_eq box17503_5_gram350_right_eq box17503_5_gram351_checked box17503_5_gram352_checked

private def box17503_5_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram349_right.bind (run row17503Orientation.signs 4 0x92a4a98042809041))).map Grid.toRows)
private def box17503_5_gram353_run0 : Option (Grid 11) := box17503_5_gram353_run0Rows.map Grid.ofRows
private theorem box17503_5_gram353_run0_eq : (box17503_5_gram349_right.bind (run row17503Orientation.signs 4 0x92a4a98042809041)) = box17503_5_gram353_run0 := by decide +kernel

private theorem box17503_5_gram353_run : box17503_5_gram349_right.bind (run row17503Orientation.signs 4 0x92a4a98042809041) = box17503_5_gram353_run0 :=
  box17503_5_gram353_run0_eq

private def box17503_5_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram353_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram353_left : Option (Grid 11) := box17503_5_gram353_leftRows.map Grid.ofRows
private theorem box17503_5_gram353_left_eq : splitChild? row17503Orientation.signs box17503_5_gram353_run0 0 0 1 8 (73159694193337) false = box17503_5_gram353_left := by decide +kernel

private def box17503_5_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram353_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram353_right : Option (Grid 11) := box17503_5_gram353_rightRows.map Grid.ofRows
private theorem box17503_5_gram353_right_eq : splitChild? row17503Orientation.signs box17503_5_gram353_run0 0 0 1 8 (73159694193337) true = box17503_5_gram353_right := by decide +kernel

private def box17503_5_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram353_left.bind (run row17503Orientation.signs 8 0x5280821021a882a5a28550a2508282a12180a24050a8a0814081a0418031))).map Grid.toRows)
private def box17503_5_gram354_run0 : Option (Grid 11) := box17503_5_gram354_run0Rows.map Grid.ofRows
private theorem box17503_5_gram354_run0_eq : (box17503_5_gram353_left.bind (run row17503Orientation.signs 8 0x5280821021a882a5a28550a2508282a12180a24050a8a0814081a0418031)) = box17503_5_gram354_run0 := by decide +kernel

private def box17503_5_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram354_run0.bind (run row17503Orientation.signs 7 0x5280821021a882a5a28550a25082))).map Grid.toRows)
private def box17503_5_gram354_run8 : Option (Grid 11) := box17503_5_gram354_run8Rows.map Grid.ofRows
private theorem box17503_5_gram354_run8_eq : (box17503_5_gram354_run0.bind (run row17503Orientation.signs 7 0x5280821021a882a5a28550a25082)) = box17503_5_gram354_run8 := by decide +kernel

private theorem box17503_5_gram354_run : box17503_5_gram353_left.bind (run row17503Orientation.signs 15 0x5280821021a882a5a28550a2508282a12180a24050a8a0814081a0418031) = box17503_5_gram354_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x5280821021a882a5a28550a2508282a12180a24050a8a0814081a0418031 box17503_5_gram354_run0_eq (box17503_5_gram354_run8_eq)

def box17503_5_gram354 : Tree 11 := .close 15 0x5280821021a882a5a28550a2508282a12180a24050a8a0814081a0418031
private theorem box17503_5_gram354_checked : box17503_5_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram353_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram354_run (by decide +kernel)

private def box17503_5_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram353_right.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980218082a5a285a0814081a04182318031))).map Grid.toRows)
private def box17503_5_gram355_run0 : Option (Grid 11) := box17503_5_gram355_run0Rows.map Grid.ofRows
private theorem box17503_5_gram355_run0_eq : (box17503_5_gram353_right.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980218082a5a285a0814081a04182318031)) = box17503_5_gram355_run0 := by decide +kernel

private def box17503_5_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram355_run0.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980))).map Grid.toRows)
private def box17503_5_gram355_run8 : Option (Grid 11) := box17503_5_gram355_run8Rows.map Grid.ofRows
private theorem box17503_5_gram355_run8_eq : (box17503_5_gram355_run0.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980)) = box17503_5_gram355_run8 := by decide +kernel

private def box17503_5_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram355_run8.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a02180))).map Grid.toRows)
private def box17503_5_gram355_run16 : Option (Grid 11) := box17503_5_gram355_run16Rows.map Grid.ofRows
private theorem box17503_5_gram355_run16_eq : (box17503_5_gram355_run8.bind (run row17503Orientation.signs 8 0x806486926082607292a172a182a02180)) = box17503_5_gram355_run16 := by decide +kernel

private theorem box17503_5_gram355_run : box17503_5_gram353_right.bind (run row17503Orientation.signs 24 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980218082a5a285a0814081a04182318031) = box17503_5_gram355_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980218082a5a285a0814081a04182318031 box17503_5_gram355_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980 box17503_5_gram355_run8_eq (box17503_5_gram355_run16_eq))

def box17503_5_gram355 : Tree 11 := .close 24 0x806486926082607292a172a182a02180729682a5a2859281408184a082a0a980218082a5a285a0814081a04182318031
private theorem box17503_5_gram355_checked : box17503_5_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram353_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram355_run (by decide +kernel)

def box17503_5_gram353 : Tree 11 := .split 4 0x92a4a98042809041 1 8 (73159694193337) box17503_5_gram354 box17503_5_gram355
private theorem box17503_5_gram353_checked : box17503_5_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram349_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram353_run box17503_5_gram353_left_eq box17503_5_gram353_right_eq box17503_5_gram354_checked box17503_5_gram355_checked

def box17503_5_gram349 : Tree 11 := .split 4 0x42a14210408184a1 8 10 (-171261116067001) box17503_5_gram350 box17503_5_gram353
private theorem box17503_5_gram349_checked : box17503_5_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram348_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram349_run box17503_5_gram349_left_eq box17503_5_gram349_right_eq box17503_5_gram350_checked box17503_5_gram353_checked

private def box17503_5_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram348_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1))).map Grid.toRows)
private def box17503_5_gram356_run0 : Option (Grid 11) := box17503_5_gram356_run0Rows.map Grid.ofRows
private theorem box17503_5_gram356_run0_eq : (box17503_5_gram348_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1)) = box17503_5_gram356_run0 := by decide +kernel

private theorem box17503_5_gram356_run : box17503_5_gram348_right.bind (run row17503Orientation.signs 6 0x42a1a0414210408191a484a1) = box17503_5_gram356_run0 :=
  box17503_5_gram356_run0_eq

private def box17503_5_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram356_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram356_left : Option (Grid 11) := box17503_5_gram356_leftRows.map Grid.ofRows
private theorem box17503_5_gram356_left_eq : splitChild? row17503Orientation.signs box17503_5_gram356_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram356_left := by decide +kernel

private def box17503_5_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram356_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram356_right : Option (Grid 11) := box17503_5_gram356_rightRows.map Grid.ofRows
private theorem box17503_5_gram356_right_eq : splitChild? row17503Orientation.signs box17503_5_gram356_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram356_right := by decide +kernel

private def box17503_5_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram356_left.bind (run row17503Orientation.signs 8 0x84a0a041904153a891a8a385408184a0))).map Grid.toRows)
private def box17503_5_gram357_run0 : Option (Grid 11) := box17503_5_gram357_run0Rows.map Grid.ofRows
private theorem box17503_5_gram357_run0_eq : (box17503_5_gram356_left.bind (run row17503Orientation.signs 8 0x84a0a041904153a891a8a385408184a0)) = box17503_5_gram357_run0 := by decide +kernel

private theorem box17503_5_gram357_run : box17503_5_gram356_left.bind (run row17503Orientation.signs 8 0x84a0a041904153a891a8a385408184a0) = box17503_5_gram357_run0 :=
  box17503_5_gram357_run0_eq

private def box17503_5_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram357_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram357_left : Option (Grid 11) := box17503_5_gram357_leftRows.map Grid.ofRows
private theorem box17503_5_gram357_left_eq : splitChild? row17503Orientation.signs box17503_5_gram357_run0 0 0 1 8 (73159694193337) false = box17503_5_gram357_left := by decide +kernel

private def box17503_5_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram357_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram357_right : Option (Grid 11) := box17503_5_gram357_rightRows.map Grid.ofRows
private theorem box17503_5_gram357_right_eq : splitChild? row17503Orientation.signs box17503_5_gram357_run0 0 0 1 8 (73159694193337) true = box17503_5_gram357_right := by decide +kernel

private def box17503_5_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram357_left.bind (run row17503Orientation.signs 8 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041a9804280642042819081408180312180))).map Grid.toRows)
private def box17503_5_gram358_run0 : Option (Grid 11) := box17503_5_gram358_run0Rows.map Grid.ofRows
private theorem box17503_5_gram358_run0_eq : (box17503_5_gram357_left.bind (run row17503Orientation.signs 8 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041a9804280642042819081408180312180)) = box17503_5_gram358_run0 := by decide +kernel

private def box17503_5_gram358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram358_run0.bind (run row17503Orientation.signs 8 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041))).map Grid.toRows)
private def box17503_5_gram358_run8 : Option (Grid 11) := box17503_5_gram358_run8Rows.map Grid.ofRows
private theorem box17503_5_gram358_run8_eq : (box17503_5_gram358_run0.bind (run row17503Orientation.signs 8 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041)) = box17503_5_gram358_run8 := by decide +kernel

private def box17503_5_gram358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram358_run8.bind (run row17503Orientation.signs 8 0x427674a174817281726184a04280218082406120))).map Grid.toRows)
private def box17503_5_gram358_run16 : Option (Grid 11) := box17503_5_gram358_run16Rows.map Grid.ofRows
private theorem box17503_5_gram358_run16_eq : (box17503_5_gram358_run8.bind (run row17503Orientation.signs 8 0x427674a174817281726184a04280218082406120)) = box17503_5_gram358_run16 := by decide +kernel

private def box17503_5_gram358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram358_run16.bind (run row17503Orientation.signs 2 0x427674a1))).map Grid.toRows)
private def box17503_5_gram358_run24 : Option (Grid 11) := box17503_5_gram358_run24Rows.map Grid.ofRows
private theorem box17503_5_gram358_run24_eq : (box17503_5_gram358_run16.bind (run row17503Orientation.signs 2 0x427674a1)) = box17503_5_gram358_run24 := by decide +kernel

private theorem box17503_5_gram358_run : box17503_5_gram357_left.bind (run row17503Orientation.signs 26 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041a9804280642042819081408180312180) = box17503_5_gram358_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041a9804280642042819081408180312180 box17503_5_gram358_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041 box17503_5_gram358_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x427674a174817281726184a04280218082406120 box17503_5_gram358_run16_eq (box17503_5_gram358_run24_eq)))

def box17503_5_gram358 : Tree 11 := .close 26 0x427674a174817281726184a042802180824061207296429682a5a28592a461948254a041a9804280642042819081408180312180
private theorem box17503_5_gram358_checked : box17503_5_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram357_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram358_run (by decide +kernel)

private def box17503_5_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram357_right.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a980218091a882a5a285a0819081408182318031))).map Grid.toRows)
private def box17503_5_gram359_run0 : Option (Grid 11) := box17503_5_gram359_run0Rows.map Grid.ofRows
private theorem box17503_5_gram359_run0_eq : (box17503_5_gram357_right.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a980218091a882a5a285a0819081408182318031)) = box17503_5_gram359_run0 := by decide +kernel

private def box17503_5_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram359_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a9802180))).map Grid.toRows)
private def box17503_5_gram359_run8 : Option (Grid 11) := box17503_5_gram359_run8Rows.map Grid.ofRows
private theorem box17503_5_gram359_run8_eq : (box17503_5_gram359_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a9802180)) = box17503_5_gram359_run8 := by decide +kernel

private def box17503_5_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram359_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a38692))).map Grid.toRows)
private def box17503_5_gram359_run16 : Option (Grid 11) := box17503_5_gram359_run16Rows.map Grid.ofRows
private theorem box17503_5_gram359_run16_eq : (box17503_5_gram359_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a38692)) = box17503_5_gram359_run16 := by decide +kernel

private def box17503_5_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram359_run16.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480))).map Grid.toRows)
private def box17503_5_gram359_run24 : Option (Grid 11) := box17503_5_gram359_run24Rows.map Grid.ofRows
private theorem box17503_5_gram359_run24_eq : (box17503_5_gram359_run16.bind (run row17503Orientation.signs 8 0x21766194718391a2615251327281328187216480)) = box17503_5_gram359_run24 := by decide +kernel

private def box17503_5_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram359_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_5_gram359_run32 : Option (Grid 11) := box17503_5_gram359_run32Rows.map Grid.ofRows
private theorem box17503_5_gram359_run32_eq : (box17503_5_gram359_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_5_gram359_run32 := by decide +kernel

private theorem box17503_5_gram359_run : box17503_5_gram357_right.bind (run row17503Orientation.signs 34 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a980218091a882a5a285a0819081408182318031) = box17503_5_gram359_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a980218091a882a5a285a0819081408182318031 box17503_5_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a9802180 box17503_5_gram359_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a38692 box17503_5_gram359_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21766194718391a2615251327281328187216480 box17503_5_gram359_run24_eq (box17503_5_gram359_run32_eq))))

def box17503_5_gram359 : Tree 11 := .close 34 0x21766194718391a2615251327281328187216480218032105198729682a5a28595a386926592958292a193818231a321a980218091a882a5a285a0819081408182318031
private theorem box17503_5_gram359_checked : box17503_5_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram357_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram359_run (by decide +kernel)

def box17503_5_gram357 : Tree 11 := .split 8 0x84a0a041904153a891a8a385408184a0 1 8 (73159694193337) box17503_5_gram358 box17503_5_gram359
private theorem box17503_5_gram357_checked : box17503_5_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram356_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram357_run box17503_5_gram357_left_eq box17503_5_gram357_right_eq box17503_5_gram358_checked box17503_5_gram359_checked

private theorem box17503_5_gram360_run : box17503_5_gram356_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram356_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram356_right

private def box17503_5_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram356_right 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram360_left : Option (Grid 11) := box17503_5_gram360_leftRows.map Grid.ofRows
private theorem box17503_5_gram360_left_eq : splitChild? row17503Orientation.signs box17503_5_gram356_right 0 0 1 8 (73159694193337) false = box17503_5_gram360_left := by decide +kernel

private def box17503_5_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram356_right 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram360_right : Option (Grid 11) := box17503_5_gram360_rightRows.map Grid.ofRows
private theorem box17503_5_gram360_right_eq : splitChild? row17503Orientation.signs box17503_5_gram356_right 0 0 1 8 (73159694193337) true = box17503_5_gram360_right := by decide +kernel

private def box17503_5_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram360_left.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285a0814081a0414280218084a140818031))).map Grid.toRows)
private def box17503_5_gram361_run0 : Option (Grid 11) := box17503_5_gram361_run0Rows.map Grid.ofRows
private theorem box17503_5_gram361_run0_eq : (box17503_5_gram360_left.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285a0814081a0414280218084a140818031)) = box17503_5_gram361_run0 := by decide +kernel

private def box17503_5_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram361_run0.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285))).map Grid.toRows)
private def box17503_5_gram361_run8 : Option (Grid 11) := box17503_5_gram361_run8Rows.map Grid.ofRows
private theorem box17503_5_gram361_run8_eq : (box17503_5_gram361_run0.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285)) = box17503_5_gram361_run8 := by decide +kernel

private def box17503_5_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram361_run8.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120429682a5a28561949184605243819281))).map Grid.toRows)
private def box17503_5_gram361_run16 : Option (Grid 11) := box17503_5_gram361_run16Rows.map Grid.ofRows
private theorem box17503_5_gram361_run16_eq : (box17503_5_gram361_run8.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120429682a5a28561949184605243819281)) = box17503_5_gram361_run16 := by decide +kernel

private def box17503_5_gram361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram361_run16.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120))).map Grid.toRows)
private def box17503_5_gram361_run24 : Option (Grid 11) := box17503_5_gram361_run24Rows.map Grid.ofRows
private theorem box17503_5_gram361_run24_eq : (box17503_5_gram361_run16.bind (run row17503Orientation.signs 8 0x96426432638143819281862142802180864082403240842064206120)) = box17503_5_gram361_run24 := by decide +kernel

private def box17503_5_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram361_run24.bind (run row17503Orientation.signs 6 0x964264326381438192818621))).map Grid.toRows)
private def box17503_5_gram361_run32 : Option (Grid 11) := box17503_5_gram361_run32Rows.map Grid.ofRows
private theorem box17503_5_gram361_run32_eq : (box17503_5_gram361_run24.bind (run row17503Orientation.signs 6 0x964264326381438192818621)) = box17503_5_gram361_run32 := by decide +kernel

private theorem box17503_5_gram361_run : box17503_5_gram360_left.bind (run row17503Orientation.signs 38 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285a0814081a0414280218084a140818031) = box17503_5_gram361_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285a0814081a0414280218084a140818031 box17503_5_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285 box17503_5_gram361_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x96426432638143819281862142802180864082403240842064206120429682a5a28561949184605243819281 box17503_5_gram361_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x96426432638143819281862142802180864082403240842064206120 box17503_5_gram361_run24_eq (box17503_5_gram361_run32_eq))))

def box17503_5_gram361 : Tree 11 := .close 38 0x96426432638143819281862142802180864082403240842064206120429682a5a285619491846052438192814081823184a06420321050a882a5a285a0814081a0414280218084a140818031
private theorem box17503_5_gram361_checked : box17503_5_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram361_run (by decide +kernel)

private def box17503_5_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram360_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a04190418231218091a882a5a28584a1a081408182318031))).map Grid.toRows)
private def box17503_5_gram362_run0 : Option (Grid 11) := box17503_5_gram362_run0Rows.map Grid.ofRows
private theorem box17503_5_gram362_run0_eq : (box17503_5_gram360_right.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a04190418231218091a882a5a28584a1a081408182318031)) = box17503_5_gram362_run0 := by decide +kernel

private def box17503_5_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram362_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a041904182312180))).map Grid.toRows)
private def box17503_5_gram362_run8 : Option (Grid 11) := box17503_5_gram362_run8Rows.map Grid.ofRows
private theorem box17503_5_gram362_run8_eq : (box17503_5_gram362_run0.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a041904182312180)) = box17503_5_gram362_run8 := by decide +kernel

private def box17503_5_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram362_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a8))).map Grid.toRows)
private def box17503_5_gram362_run16 : Option (Grid 11) := box17503_5_gram362_run16Rows.map Grid.ofRows
private theorem box17503_5_gram362_run16_eq : (box17503_5_gram362_run8.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a8)) = box17503_5_gram362_run16 := by decide +kernel

private def box17503_5_gram362_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram362_run16.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420))).map Grid.toRows)
private def box17503_5_gram362_run24 : Option (Grid 11) := box17503_5_gram362_run24Rows.map Grid.ofRows
private theorem box17503_5_gram362_run24_eq : (box17503_5_gram362_run16.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420)) = box17503_5_gram362_run24 := by decide +kernel

private def box17503_5_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram362_run24.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296))).map Grid.toRows)
private def box17503_5_gram362_run32 : Option (Grid 11) := box17503_5_gram362_run32Rows.map Grid.ofRows
private theorem box17503_5_gram362_run32_eq : (box17503_5_gram362_run24.bind (run row17503Orientation.signs 8 0x629492646492648292a1a27182717261a94164804280218061207296)) = box17503_5_gram362_run32 := by decide +kernel

private def box17503_5_gram362_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram362_run32.bind (run row17503Orientation.signs 6 0x629492646492648292a1a271))).map Grid.toRows)
private def box17503_5_gram362_run40 : Option (Grid 11) := box17503_5_gram362_run40Rows.map Grid.ofRows
private theorem box17503_5_gram362_run40_eq : (box17503_5_gram362_run32.bind (run row17503Orientation.signs 6 0x629492646492648292a1a271)) = box17503_5_gram362_run40 := by decide +kernel

private theorem box17503_5_gram362_run : box17503_5_gram360_right.bind (run row17503Orientation.signs 46 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a04190418231218091a882a5a28584a1a081408182318031) = box17503_5_gram362_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a04190418231218091a882a5a28584a1a081408182318031 box17503_5_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a041904182312180 box17503_5_gram362_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a8 box17503_5_gram362_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420 box17503_5_gram362_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x629492646492648292a1a27182717261a94164804280218061207296 box17503_5_gram362_run32_eq (box17503_5_gram362_run40_eq)))))

def box17503_5_gram362 : Tree 11 := .close 46 0x629492646492648292a1a27182717261a94164804280218061207296429682a5619491a2869292a121806420a28591a260528231a9804280321050a882a5a285a0824081a04190418231218091a882a5a28584a1a081408182318031
private theorem box17503_5_gram362_checked : box17503_5_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram362_run (by decide +kernel)

def box17503_5_gram360 : Tree 11 := .split 0 0x0 1 8 (73159694193337) box17503_5_gram361 box17503_5_gram362
private theorem box17503_5_gram360_checked : box17503_5_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram356_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram360_run box17503_5_gram360_left_eq box17503_5_gram360_right_eq box17503_5_gram361_checked box17503_5_gram362_checked

def box17503_5_gram356 : Tree 11 := .split 6 0x42a1a0414210408191a484a1 8 10 (-171261116067001) box17503_5_gram357 box17503_5_gram360
private theorem box17503_5_gram356_checked : box17503_5_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram348_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram356_run box17503_5_gram356_left_eq box17503_5_gram356_right_eq box17503_5_gram357_checked box17503_5_gram360_checked

def box17503_5_gram348 : Tree 11 := .split 3 0x321021808031 1 10 (120189499548353) box17503_5_gram349 box17503_5_gram356
private theorem box17503_5_gram348_checked : box17503_5_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram340_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram348_run box17503_5_gram348_left_eq box17503_5_gram348_right_eq box17503_5_gram349_checked box17503_5_gram356_checked

def box17503_5_gram340 : Tree 11 := .split 5 0x82a5a28582a5a28582a5 1 8 (48432248166740) box17503_5_gram341 box17503_5_gram348
private theorem box17503_5_gram340_checked : box17503_5_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram340_run box17503_5_gram340_left_eq box17503_5_gram340_right_eq box17503_5_gram341_checked box17503_5_gram348_checked

private theorem box17503_5_gram363_run : box17503_5_gram339_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram339_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram339_right

private def box17503_5_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram339_right 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram363_left : Option (Grid 11) := box17503_5_gram363_leftRows.map Grid.ofRows
private theorem box17503_5_gram363_left_eq : splitChild? row17503Orientation.signs box17503_5_gram339_right 0 0 1 8 (48432248166740) false = box17503_5_gram363_left := by decide +kernel

private def box17503_5_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram339_right 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram363_right : Option (Grid 11) := box17503_5_gram363_rightRows.map Grid.ofRows
private theorem box17503_5_gram363_right_eq : splitChild? row17503Orientation.signs box17503_5_gram339_right 0 0 1 8 (48432248166740) true = box17503_5_gram363_right := by decide +kernel

private def box17503_5_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram363_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731))).map Grid.toRows)
private def box17503_5_gram364_run0 : Option (Grid 11) := box17503_5_gram364_run0Rows.map Grid.ofRows
private theorem box17503_5_gram364_run0_eq : (box17503_5_gram363_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731)) = box17503_5_gram364_run0 := by decide +kernel

private theorem box17503_5_gram364_run : box17503_5_gram363_left.bind (run row17503Orientation.signs 4 0x82a57081a8718731) = box17503_5_gram364_run0 :=
  box17503_5_gram364_run0_eq

private def box17503_5_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram364_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram364_left : Option (Grid 11) := box17503_5_gram364_leftRows.map Grid.ofRows
private theorem box17503_5_gram364_left_eq : splitChild? row17503Orientation.signs box17503_5_gram364_run0 0 0 1 10 (120189499548353) false = box17503_5_gram364_left := by decide +kernel

private def box17503_5_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram364_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram364_right : Option (Grid 11) := box17503_5_gram364_rightRows.map Grid.ofRows
private theorem box17503_5_gram364_right_eq : splitChild? row17503Orientation.signs box17503_5_gram364_run0 0 0 1 10 (120189499548353) true = box17503_5_gram364_right := by decide +kernel

private def box17503_5_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram364_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_5_gram365_run0 : Option (Grid 11) := box17503_5_gram365_run0Rows.map Grid.ofRows
private theorem box17503_5_gram365_run0_eq : (box17503_5_gram364_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_5_gram365_run0 := by decide +kernel

private theorem box17503_5_gram365_run : box17503_5_gram364_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_5_gram365_run0 :=
  box17503_5_gram365_run0_eq

def box17503_5_gram365 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_5_gram365_checked : box17503_5_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram365_run (by decide +kernel)

private def box17503_5_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram364_right.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a021a0431091a461a440a1a081a071a041))).map Grid.toRows)
private def box17503_5_gram366_run0 : Option (Grid 11) := box17503_5_gram366_run0Rows.map Grid.ofRows
private theorem box17503_5_gram366_run0_eq : (box17503_5_gram364_right.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a021a0431091a461a440a1a081a071a041)) = box17503_5_gram366_run0 := by decide +kernel

private def box17503_5_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram366_run0.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a0))).map Grid.toRows)
private def box17503_5_gram366_run8 : Option (Grid 11) := box17503_5_gram366_run8Rows.map Grid.ofRows
private theorem box17503_5_gram366_run8_eq : (box17503_5_gram366_run0.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a0)) = box17503_5_gram366_run8 := by decide +kernel

private def box17503_5_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram366_run8.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a2))).map Grid.toRows)
private def box17503_5_gram366_run16 : Option (Grid 11) := box17503_5_gram366_run16Rows.map Grid.ofRows
private theorem box17503_5_gram366_run16_eq : (box17503_5_gram366_run8.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a2)) = box17503_5_gram366_run16 := by decide +kernel

private def box17503_5_gram366_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram366_run16.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a0))).map Grid.toRows)
private def box17503_5_gram366_run24 : Option (Grid 11) := box17503_5_gram366_run24Rows.map Grid.ofRows
private theorem box17503_5_gram366_run24_eq : (box17503_5_gram366_run16.bind (run row17503Orientation.signs 8 0x809490626052928160818671927190418041403184a082a0)) = box17503_5_gram366_run24 := by decide +kernel

private def box17503_5_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram366_run24.bind (run row17503Orientation.signs 4 0x8094906260529281))).map Grid.toRows)
private def box17503_5_gram366_run32 : Option (Grid 11) := box17503_5_gram366_run32Rows.map Grid.ofRows
private theorem box17503_5_gram366_run32_eq : (box17503_5_gram366_run24.bind (run row17503Orientation.signs 4 0x8094906260529281)) = box17503_5_gram366_run32 := by decide +kernel

private theorem box17503_5_gram366_run : box17503_5_gram364_right.bind (run row17503Orientation.signs 36 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a021a0431091a461a440a1a081a071a041) = box17503_5_gram366_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a021a0431091a461a440a1a081a071a041 box17503_5_gram366_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a0 box17503_5_gram366_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a2 box17503_5_gram366_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x809490626052928160818671927190418041403184a082a0 box17503_5_gram366_run24_eq (box17503_5_gram366_run32_eq))))

def box17503_5_gram366 : Tree 11 := .close 36 0x809490626052928160818671927190418041403184a082a02180a250612050a861949184608450a297814381408186718041843184a081a021a0431091a461a440a1a081a071a041
private theorem box17503_5_gram366_checked : box17503_5_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram364_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram366_run (by decide +kernel)

def box17503_5_gram364 : Tree 11 := .split 4 0x82a57081a8718731 1 10 (120189499548353) box17503_5_gram365 box17503_5_gram366
private theorem box17503_5_gram364_checked : box17503_5_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram363_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram364_run box17503_5_gram364_left_eq box17503_5_gram364_right_eq box17503_5_gram365_checked box17503_5_gram366_checked

private def box17503_5_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram363_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram367_run0 : Option (Grid 11) := box17503_5_gram367_run0Rows.map Grid.ofRows
private theorem box17503_5_gram367_run0_eq : (box17503_5_gram363_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram367_run0 := by decide +kernel

private theorem box17503_5_gram367_run : box17503_5_gram363_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram367_run0 :=
  box17503_5_gram367_run0_eq

private def box17503_5_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram367_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram367_left : Option (Grid 11) := box17503_5_gram367_leftRows.map Grid.ofRows
private theorem box17503_5_gram367_left_eq : splitChild? row17503Orientation.signs box17503_5_gram367_run0 0 0 1 10 (120189499548353) false = box17503_5_gram367_left := by decide +kernel

private def box17503_5_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram367_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram367_right : Option (Grid 11) := box17503_5_gram367_rightRows.map Grid.ofRows
private theorem box17503_5_gram367_right_eq : splitChild? row17503Orientation.signs box17503_5_gram367_run0 0 0 1 10 (120189499548353) true = box17503_5_gram367_right := by decide +kernel

private def box17503_5_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram367_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_5_gram368_run0 : Option (Grid 11) := box17503_5_gram368_run0Rows.map Grid.ofRows
private theorem box17503_5_gram368_run0_eq : (box17503_5_gram367_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_5_gram368_run0 := by decide +kernel

private theorem box17503_5_gram368_run : box17503_5_gram367_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_5_gram368_run0 :=
  box17503_5_gram368_run0_eq

private def box17503_5_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram368_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram368_left : Option (Grid 11) := box17503_5_gram368_leftRows.map Grid.ofRows
private theorem box17503_5_gram368_left_eq : splitChild? row17503Orientation.signs box17503_5_gram368_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram368_left := by decide +kernel

private def box17503_5_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram368_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram368_right : Option (Grid 11) := box17503_5_gram368_rightRows.map Grid.ofRows
private theorem box17503_5_gram368_right_eq : splitChild? row17503Orientation.signs box17503_5_gram368_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram368_right := by decide +kernel

private def box17503_5_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram368_left.bind (run row17503Orientation.signs 8 0x408184a0408184a0a081a041408182a5a28584a1))).map Grid.toRows)
private def box17503_5_gram369_run0 : Option (Grid 11) := box17503_5_gram369_run0Rows.map Grid.ofRows
private theorem box17503_5_gram369_run0_eq : (box17503_5_gram368_left.bind (run row17503Orientation.signs 8 0x408184a0408184a0a081a041408182a5a28584a1)) = box17503_5_gram369_run0 := by decide +kernel

private def box17503_5_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram369_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_5_gram369_run8 : Option (Grid 11) := box17503_5_gram369_run8Rows.map Grid.ofRows
private theorem box17503_5_gram369_run8_eq : (box17503_5_gram369_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_5_gram369_run8 := by decide +kernel

private theorem box17503_5_gram369_run : box17503_5_gram368_left.bind (run row17503Orientation.signs 10 0x408184a0408184a0a081a041408182a5a28584a1) = box17503_5_gram369_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a0408184a0a081a041408182a5a28584a1 box17503_5_gram369_run0_eq (box17503_5_gram369_run8_eq)

private def box17503_5_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram369_run8 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram369_left : Option (Grid 11) := box17503_5_gram369_leftRows.map Grid.ofRows
private theorem box17503_5_gram369_left_eq : splitChild? row17503Orientation.signs box17503_5_gram369_run8 0 0 1 8 (73159694193337) false = box17503_5_gram369_left := by decide +kernel

private def box17503_5_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram369_run8 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram369_right : Option (Grid 11) := box17503_5_gram369_rightRows.map Grid.ofRows
private theorem box17503_5_gram369_right_eq : splitChild? row17503Orientation.signs box17503_5_gram369_run8 0 0 1 8 (73159694193337) true = box17503_5_gram369_right := by decide +kernel

private def box17503_5_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram369_left.bind (run row17503Orientation.signs 8 0xa8212180812021a8a28582a180312180))).map Grid.toRows)
private def box17503_5_gram370_run0 : Option (Grid 11) := box17503_5_gram370_run0Rows.map Grid.ofRows
private theorem box17503_5_gram370_run0_eq : (box17503_5_gram369_left.bind (run row17503Orientation.signs 8 0xa8212180812021a8a28582a180312180)) = box17503_5_gram370_run0 := by decide +kernel

private theorem box17503_5_gram370_run : box17503_5_gram369_left.bind (run row17503Orientation.signs 8 0xa8212180812021a8a28582a180312180) = box17503_5_gram370_run0 :=
  box17503_5_gram370_run0_eq

def box17503_5_gram370 : Tree 11 := .close 8 0xa8212180812021a8a28582a180312180
private theorem box17503_5_gram370_checked : box17503_5_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram369_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram370_run (by decide +kernel)

private def box17503_5_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram369_right.bind (run row17503Orientation.signs 8 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081904184a0218050a891844081803184a0))).map Grid.toRows)
private def box17503_5_gram371_run0 : Option (Grid 11) := box17503_5_gram371_run0Rows.map Grid.ofRows
private theorem box17503_5_gram371_run0_eq : (box17503_5_gram369_right.bind (run row17503Orientation.signs 8 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081904184a0218050a891844081803184a0)) = box17503_5_gram371_run0 := by decide +kernel

private def box17503_5_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram371_run0.bind (run row17503Orientation.signs 8 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081))).map Grid.toRows)
private def box17503_5_gram371_run8 : Option (Grid 11) := box17503_5_gram371_run8Rows.map Grid.ofRows
private theorem box17503_5_gram371_run8_eq : (box17503_5_gram371_run0.bind (run row17503Orientation.signs 8 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081)) = box17503_5_gram371_run8 := by decide +kernel

private def box17503_5_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram371_run8.bind (run row17503Orientation.signs 8 0x90829052928182a09580a2802180a2859084))).map Grid.toRows)
private def box17503_5_gram371_run16 : Option (Grid 11) := box17503_5_gram371_run16Rows.map Grid.ofRows
private theorem box17503_5_gram371_run16_eq : (box17503_5_gram371_run8.bind (run row17503Orientation.signs 8 0x90829052928182a09580a2802180a2859084)) = box17503_5_gram371_run16 := by decide +kernel

private def box17503_5_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram371_run16.bind (run row17503Orientation.signs 1 0x9082))).map Grid.toRows)
private def box17503_5_gram371_run24 : Option (Grid 11) := box17503_5_gram371_run24Rows.map Grid.ofRows
private theorem box17503_5_gram371_run24_eq : (box17503_5_gram371_run16.bind (run row17503Orientation.signs 1 0x9082)) = box17503_5_gram371_run24 := by decide +kernel

private theorem box17503_5_gram371_run : box17503_5_gram369_right.bind (run row17503Orientation.signs 25 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081904184a0218050a891844081803184a0) = box17503_5_gram371_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081904184a0218050a891844081803184a0 box17503_5_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081 box17503_5_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x90829052928182a09580a2802180a2859084 box17503_5_gram371_run16_eq (box17503_5_gram371_run24_eq)))

def box17503_5_gram371 : Tree 11 := .close 25 0x90829052928182a09580a2802180a285908492a182a1a981823184a0321091844081904184a0218050a891844081803184a0
private theorem box17503_5_gram371_checked : box17503_5_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram369_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram371_run (by decide +kernel)

def box17503_5_gram369 : Tree 11 := .split 10 0x408184a0408184a0a081a041408182a5a28584a1 1 8 (73159694193337) box17503_5_gram370 box17503_5_gram371
private theorem box17503_5_gram369_checked : box17503_5_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram368_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram369_run box17503_5_gram369_left_eq box17503_5_gram369_right_eq box17503_5_gram370_checked box17503_5_gram371_checked

private def box17503_5_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram368_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081))).map Grid.toRows)
private def box17503_5_gram372_run0 : Option (Grid 11) := box17503_5_gram372_run0Rows.map Grid.ofRows
private theorem box17503_5_gram372_run0_eq : (box17503_5_gram368_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081)) = box17503_5_gram372_run0 := by decide +kernel

private theorem box17503_5_gram372_run : box17503_5_gram368_right.bind (run row17503Orientation.signs 5 0x9041918484a040a1a081) = box17503_5_gram372_run0 :=
  box17503_5_gram372_run0_eq

private def box17503_5_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram372_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram372_left : Option (Grid 11) := box17503_5_gram372_leftRows.map Grid.ofRows
private theorem box17503_5_gram372_left_eq : splitChild? row17503Orientation.signs box17503_5_gram372_run0 0 0 1 8 (73159694193337) false = box17503_5_gram372_left := by decide +kernel

private def box17503_5_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram372_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram372_right : Option (Grid 11) := box17503_5_gram372_rightRows.map Grid.ofRows
private theorem box17503_5_gram372_right_eq : splitChild? row17503Orientation.signs box17503_5_gram372_run0 0 0 1 8 (73159694193337) true = box17503_5_gram372_right := by decide +kernel

private def box17503_5_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram372_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_5_gram373_run0 : Option (Grid 11) := box17503_5_gram373_run0Rows.map Grid.ofRows
private theorem box17503_5_gram373_run0_eq : (box17503_5_gram372_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_5_gram373_run0 := by decide +kernel

private theorem box17503_5_gram373_run : box17503_5_gram372_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_5_gram373_run0 :=
  box17503_5_gram373_run0_eq

def box17503_5_gram373 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_5_gram373_checked : box17503_5_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram372_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram373_run (by decide +kernel)

private def box17503_5_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram372_right.bind (run row17503Orientation.signs 8 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a0879184908471837083817387a184a087a350a2a381a08140818031))).map Grid.toRows)
private def box17503_5_gram374_run0 : Option (Grid 11) := box17503_5_gram374_run0Rows.map Grid.ofRows
private theorem box17503_5_gram374_run0_eq : (box17503_5_gram372_right.bind (run row17503Orientation.signs 8 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a0879184908471837083817387a184a087a350a2a381a08140818031)) = box17503_5_gram374_run0 := by decide +kernel

private def box17503_5_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram374_run0.bind (run row17503Orientation.signs 8 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a08791849084718370838173))).map Grid.toRows)
private def box17503_5_gram374_run8 : Option (Grid 11) := box17503_5_gram374_run8Rows.map Grid.ofRows
private theorem box17503_5_gram374_run8_eq : (box17503_5_gram374_run0.bind (run row17503Orientation.signs 8 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a08791849084718370838173)) = box17503_5_gram374_run8 := by decide +kernel

private def box17503_5_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram374_run8.bind (run row17503Orientation.signs 8 0x509295825082905292a1a9819081a8718731803182a021a09580))).map Grid.toRows)
private def box17503_5_gram374_run16 : Option (Grid 11) := box17503_5_gram374_run16Rows.map Grid.ofRows
private theorem box17503_5_gram374_run16_eq : (box17503_5_gram374_run8.bind (run row17503Orientation.signs 8 0x509295825082905292a1a9819081a8718731803182a021a09580)) = box17503_5_gram374_run16 := by decide +kernel

private def box17503_5_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram374_run16.bind (run row17503Orientation.signs 5 0x509295825082905292a1))).map Grid.toRows)
private def box17503_5_gram374_run24 : Option (Grid 11) := box17503_5_gram374_run24Rows.map Grid.ofRows
private theorem box17503_5_gram374_run24_eq : (box17503_5_gram374_run16.bind (run row17503Orientation.signs 5 0x509295825082905292a1)) = box17503_5_gram374_run24 := by decide +kernel

private theorem box17503_5_gram374_run : box17503_5_gram372_right.bind (run row17503Orientation.signs 29 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a0879184908471837083817387a184a087a350a2a381a08140818031) = box17503_5_gram374_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a0879184908471837083817387a184a087a350a2a381a08140818031 box17503_5_gram374_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a08791849084718370838173 box17503_5_gram374_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x509295825082905292a1a9819081a8718731803182a021a09580 box17503_5_gram374_run16_eq (box17503_5_gram374_run24_eq)))

def box17503_5_gram374 : Tree 11 := .close 29 0x509295825082905292a1a9819081a8718731803182a021a09580a25050a8a0879184908471837083817387a184a087a350a2a381a08140818031
private theorem box17503_5_gram374_checked : box17503_5_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram372_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram374_run (by decide +kernel)

def box17503_5_gram372 : Tree 11 := .split 5 0x9041918484a040a1a081 1 8 (73159694193337) box17503_5_gram373 box17503_5_gram374
private theorem box17503_5_gram372_checked : box17503_5_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram368_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram372_run box17503_5_gram372_left_eq box17503_5_gram372_right_eq box17503_5_gram373_checked box17503_5_gram374_checked

def box17503_5_gram368 : Tree 11 := .split 3 0xa041408184a1 8 10 (-120189499548354) box17503_5_gram369 box17503_5_gram372
private theorem box17503_5_gram368_checked : box17503_5_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram368_run box17503_5_gram368_left_eq box17503_5_gram368_right_eq box17503_5_gram369_checked box17503_5_gram372_checked

private def box17503_5_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram367_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_5_gram375_run0 : Option (Grid 11) := box17503_5_gram375_run0Rows.map Grid.ofRows
private theorem box17503_5_gram375_run0_eq : (box17503_5_gram367_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_5_gram375_run0 := by decide +kernel

private theorem box17503_5_gram375_run : box17503_5_gram367_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_5_gram375_run0 :=
  box17503_5_gram375_run0_eq

private def box17503_5_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram375_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram375_left : Option (Grid 11) := box17503_5_gram375_leftRows.map Grid.ofRows
private theorem box17503_5_gram375_left_eq : splitChild? row17503Orientation.signs box17503_5_gram375_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram375_left := by decide +kernel

private def box17503_5_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram375_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram375_right : Option (Grid 11) := box17503_5_gram375_rightRows.map Grid.ofRows
private theorem box17503_5_gram375_right_eq : splitChild? row17503Orientation.signs box17503_5_gram375_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram375_right := by decide +kernel

private def box17503_5_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram375_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1))).map Grid.toRows)
private def box17503_5_gram376_run0 : Option (Grid 11) := box17503_5_gram376_run0Rows.map Grid.ofRows
private theorem box17503_5_gram376_run0_eq : (box17503_5_gram375_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1)) = box17503_5_gram376_run0 := by decide +kernel

private theorem box17503_5_gram376_run : box17503_5_gram375_left.bind (run row17503Orientation.signs 5 0xa041408182a5a28584a1) = box17503_5_gram376_run0 :=
  box17503_5_gram376_run0_eq

private def box17503_5_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram376_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram376_left : Option (Grid 11) := box17503_5_gram376_leftRows.map Grid.ofRows
private theorem box17503_5_gram376_left_eq : splitChild? row17503Orientation.signs box17503_5_gram376_run0 0 0 1 8 (73159694193337) false = box17503_5_gram376_left := by decide +kernel

private def box17503_5_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram376_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram376_right : Option (Grid 11) := box17503_5_gram376_rightRows.map Grid.ofRows
private theorem box17503_5_gram376_right_eq : splitChild? row17503Orientation.signs box17503_5_gram376_run0 0 0 1 8 (73159694193337) true = box17503_5_gram376_right := by decide +kernel

private def box17503_5_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram376_left.bind (run row17503Orientation.signs 8 0xa940a920a2859084825490529281924184a0958042804210918490844081904184a0218050a850a2a08140818031))).map Grid.toRows)
private def box17503_5_gram377_run0 : Option (Grid 11) := box17503_5_gram377_run0Rows.map Grid.ofRows
private theorem box17503_5_gram377_run0_eq : (box17503_5_gram376_left.bind (run row17503Orientation.signs 8 0xa940a920a2859084825490529281924184a0958042804210918490844081904184a0218050a850a2a08140818031)) = box17503_5_gram377_run0 := by decide +kernel

private def box17503_5_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram377_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084825490529281924184a0958042804210918490844081))).map Grid.toRows)
private def box17503_5_gram377_run8 : Option (Grid 11) := box17503_5_gram377_run8Rows.map Grid.ofRows
private theorem box17503_5_gram377_run8_eq : (box17503_5_gram377_run0.bind (run row17503Orientation.signs 8 0xa940a920a2859084825490529281924184a0958042804210918490844081)) = box17503_5_gram377_run8 := by decide +kernel

private def box17503_5_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram377_run8.bind (run row17503Orientation.signs 7 0xa940a920a2859084825490529281))).map Grid.toRows)
private def box17503_5_gram377_run16 : Option (Grid 11) := box17503_5_gram377_run16Rows.map Grid.ofRows
private theorem box17503_5_gram377_run16_eq : (box17503_5_gram377_run8.bind (run row17503Orientation.signs 7 0xa940a920a2859084825490529281)) = box17503_5_gram377_run16 := by decide +kernel

private theorem box17503_5_gram377_run : box17503_5_gram376_left.bind (run row17503Orientation.signs 23 0xa940a920a2859084825490529281924184a0958042804210918490844081904184a0218050a850a2a08140818031) = box17503_5_gram377_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa940a920a2859084825490529281924184a0958042804210918490844081904184a0218050a850a2a08140818031 box17503_5_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a2859084825490529281924184a0958042804210918490844081 box17503_5_gram377_run8_eq (box17503_5_gram377_run16_eq))

def box17503_5_gram377 : Tree 11 := .close 23 0xa940a920a2859084825490529281924184a0958042804210918490844081904184a0218050a850a2a08140818031
private theorem box17503_5_gram377_checked : box17503_5_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram376_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram377_run (by decide +kernel)

private def box17503_5_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram376_right.bind (run row17503Orientation.signs 8 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210a0814081a0419041218084a140818031))).map Grid.toRows)
private def box17503_5_gram378_run0 : Option (Grid 11) := box17503_5_gram378_run0Rows.map Grid.ofRows
private theorem box17503_5_gram378_run0_eq : (box17503_5_gram376_right.bind (run row17503Orientation.signs 8 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210a0814081a0419041218084a140818031)) = box17503_5_gram378_run0 := by decide +kernel

private def box17503_5_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram378_run0.bind (run row17503Orientation.signs 8 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210))).map Grid.toRows)
private def box17503_5_gram378_run8 : Option (Grid 11) := box17503_5_gram378_run8Rows.map Grid.ofRows
private theorem box17503_5_gram378_run8_eq : (box17503_5_gram378_run0.bind (run row17503Orientation.signs 8 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210)) = box17503_5_gram378_run8 := by decide +kernel

private def box17503_5_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram378_run8.bind (run row17503Orientation.signs 8 0x809490a29062a28560848692928184a082a021806420a285))).map Grid.toRows)
private def box17503_5_gram378_run16 : Option (Grid 11) := box17503_5_gram378_run16Rows.map Grid.ofRows
private theorem box17503_5_gram378_run16_eq : (box17503_5_gram378_run8.bind (run row17503Orientation.signs 8 0x809490a29062a28560848692928184a082a021806420a285)) = box17503_5_gram378_run16 := by decide +kernel

private def box17503_5_gram378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram378_run16.bind (run row17503Orientation.signs 4 0x809490a29062a285))).map Grid.toRows)
private def box17503_5_gram378_run24 : Option (Grid 11) := box17503_5_gram378_run24Rows.map Grid.ofRows
private theorem box17503_5_gram378_run24_eq : (box17503_5_gram378_run16.bind (run row17503Orientation.signs 4 0x809490a29062a285)) = box17503_5_gram378_run24 := by decide +kernel

private theorem box17503_5_gram378_run : box17503_5_gram376_right.bind (run row17503Orientation.signs 28 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210a0814081a0419041218084a140818031) = box17503_5_gram378_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210a0814081a0419041218084a140818031 box17503_5_gram378_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210 box17503_5_gram378_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a29062a28560848692928184a082a021806420a285 box17503_5_gram378_run16_eq (box17503_5_gram378_run24_eq)))

def box17503_5_gram378 : Tree 11 := .close 28 0x809490a29062a28560848692928184a082a021806420a28592a442814081823184a0a98042103210a0814081a0419041218084a140818031
private theorem box17503_5_gram378_checked : box17503_5_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram376_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram378_run (by decide +kernel)

def box17503_5_gram376 : Tree 11 := .split 5 0xa041408182a5a28584a1 1 8 (73159694193337) box17503_5_gram377 box17503_5_gram378
private theorem box17503_5_gram376_checked : box17503_5_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram375_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram376_run box17503_5_gram376_left_eq box17503_5_gram376_right_eq box17503_5_gram377_checked box17503_5_gram378_checked

private def box17503_5_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram375_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram379_run0 : Option (Grid 11) := box17503_5_gram379_run0Rows.map Grid.ofRows
private theorem box17503_5_gram379_run0_eq : (box17503_5_gram375_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram379_run0 := by decide +kernel

private theorem box17503_5_gram379_run : box17503_5_gram375_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram379_run0 :=
  box17503_5_gram379_run0_eq

private def box17503_5_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram379_run0 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram379_left : Option (Grid 11) := box17503_5_gram379_leftRows.map Grid.ofRows
private theorem box17503_5_gram379_left_eq : splitChild? row17503Orientation.signs box17503_5_gram379_run0 0 0 1 8 (73159694193337) false = box17503_5_gram379_left := by decide +kernel

private def box17503_5_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram379_run0 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram379_right : Option (Grid 11) := box17503_5_gram379_rightRows.map Grid.ofRows
private theorem box17503_5_gram379_right_eq : splitChild? row17503Orientation.signs box17503_5_gram379_run0 0 0 1 8 (73159694193337) true = box17503_5_gram379_right := by decide +kernel

private def box17503_5_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram379_left.bind (run row17503Orientation.signs 8 0x82919281923182a021a0321021a8a2859384918484a082a0a250431050a850a240a1a0818031))).map Grid.toRows)
private def box17503_5_gram380_run0 : Option (Grid 11) := box17503_5_gram380_run0Rows.map Grid.ofRows
private theorem box17503_5_gram380_run0_eq : (box17503_5_gram379_left.bind (run row17503Orientation.signs 8 0x82919281923182a021a0321021a8a2859384918484a082a0a250431050a850a240a1a0818031)) = box17503_5_gram380_run0 := by decide +kernel

private def box17503_5_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram380_run0.bind (run row17503Orientation.signs 8 0x82919281923182a021a0321021a8a2859384918484a0))).map Grid.toRows)
private def box17503_5_gram380_run8 : Option (Grid 11) := box17503_5_gram380_run8Rows.map Grid.ofRows
private theorem box17503_5_gram380_run8_eq : (box17503_5_gram380_run0.bind (run row17503Orientation.signs 8 0x82919281923182a021a0321021a8a2859384918484a0)) = box17503_5_gram380_run8 := by decide +kernel

private def box17503_5_gram380_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram380_run8.bind (run row17503Orientation.signs 3 0x829192819231))).map Grid.toRows)
private def box17503_5_gram380_run16 : Option (Grid 11) := box17503_5_gram380_run16Rows.map Grid.ofRows
private theorem box17503_5_gram380_run16_eq : (box17503_5_gram380_run8.bind (run row17503Orientation.signs 3 0x829192819231)) = box17503_5_gram380_run16 := by decide +kernel

private theorem box17503_5_gram380_run : box17503_5_gram379_left.bind (run row17503Orientation.signs 19 0x82919281923182a021a0321021a8a2859384918484a082a0a250431050a850a240a1a0818031) = box17503_5_gram380_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82919281923182a021a0321021a8a2859384918484a082a0a250431050a850a240a1a0818031 box17503_5_gram380_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82919281923182a021a0321021a8a2859384918484a0 box17503_5_gram380_run8_eq (box17503_5_gram380_run16_eq))

def box17503_5_gram380 : Tree 11 := .close 19 0x82919281923182a021a0321021a8a2859384918484a082a0a250431050a850a240a1a0818031
private theorem box17503_5_gram380_checked : box17503_5_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram379_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram380_run (by decide +kernel)

private def box17503_5_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram379_right.bind (run row17503Orientation.signs 6 0x4081904184a0a08140818031))).map Grid.toRows)
private def box17503_5_gram381_run0 : Option (Grid 11) := box17503_5_gram381_run0Rows.map Grid.ofRows
private theorem box17503_5_gram381_run0_eq : (box17503_5_gram379_right.bind (run row17503Orientation.signs 6 0x4081904184a0a08140818031)) = box17503_5_gram381_run0 := by decide +kernel

private theorem box17503_5_gram381_run : box17503_5_gram379_right.bind (run row17503Orientation.signs 6 0x4081904184a0a08140818031) = box17503_5_gram381_run0 :=
  box17503_5_gram381_run0_eq

private def box17503_5_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram381_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram381_left : Option (Grid 11) := box17503_5_gram381_leftRows.map Grid.ofRows
private theorem box17503_5_gram381_left_eq : splitChild? row17503Orientation.signs box17503_5_gram381_run0 0 0 1 10 (132957403678015) false = box17503_5_gram381_left := by decide +kernel

private def box17503_5_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram381_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram381_right : Option (Grid 11) := box17503_5_gram381_rightRows.map Grid.ofRows
private theorem box17503_5_gram381_right_eq : splitChild? row17503Orientation.signs box17503_5_gram381_run0 0 0 1 10 (132957403678015) true = box17503_5_gram381_right := by decide +kernel

private def box17503_5_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram381_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a98197818271723070a89184718387a184a087a3a381a081))).map Grid.toRows)
private def box17503_5_gram382_run0 : Option (Grid 11) := box17503_5_gram382_run0Rows.map Grid.ofRows
private theorem box17503_5_gram382_run0_eq : (box17503_5_gram381_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a98197818271723070a89184718387a184a087a3a381a081)) = box17503_5_gram382_run0 := by decide +kernel

private def box17503_5_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram382_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a981978182717230))).map Grid.toRows)
private def box17503_5_gram382_run8 : Option (Grid 11) := box17503_5_gram382_run8Rows.map Grid.ofRows
private theorem box17503_5_gram382_run8_eq : (box17503_5_gram382_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a981978182717230)) = box17503_5_gram382_run8 := by decide +kernel

private def box17503_5_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram382_run8.bind (run row17503Orientation.signs 3 0x218021308210))).map Grid.toRows)
private def box17503_5_gram382_run16 : Option (Grid 11) := box17503_5_gram382_run16Rows.map Grid.ofRows
private theorem box17503_5_gram382_run16_eq : (box17503_5_gram382_run8.bind (run row17503Orientation.signs 3 0x218021308210)) = box17503_5_gram382_run16 := by decide +kernel

private theorem box17503_5_gram382_run : box17503_5_gram381_left.bind (run row17503Orientation.signs 19 0x218021308210321021a99276a285a98197818271723070a89184718387a184a087a3a381a081) = box17503_5_gram382_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x218021308210321021a99276a285a98197818271723070a89184718387a184a087a3a381a081 box17503_5_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x218021308210321021a99276a285a981978182717230 box17503_5_gram382_run8_eq (box17503_5_gram382_run16_eq))

def box17503_5_gram382 : Tree 11 := .close 19 0x218021308210321021a99276a285a98197818271723070a89184718387a184a087a3a381a081
private theorem box17503_5_gram382_checked : box17503_5_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram381_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram382_run (by decide +kernel)

private def box17503_5_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram381_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram383_run0 : Option (Grid 11) := box17503_5_gram383_run0Rows.map Grid.ofRows
private theorem box17503_5_gram383_run0_eq : (box17503_5_gram381_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram383_run0 := by decide +kernel

private theorem box17503_5_gram383_run : box17503_5_gram381_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram383_run0 :=
  box17503_5_gram383_run0_eq

private def box17503_5_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram383_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram383_left : Option (Grid 11) := box17503_5_gram383_leftRows.map Grid.ofRows
private theorem box17503_5_gram383_left_eq : splitChild? row17503Orientation.signs box17503_5_gram383_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram383_left := by decide +kernel

private def box17503_5_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram383_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram383_right : Option (Grid 11) := box17503_5_gram383_rightRows.map Grid.ofRows
private theorem box17503_5_gram383_right_eq : splitChild? row17503Orientation.signs box17503_5_gram383_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram383_right := by decide +kernel

private def box17503_5_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram383_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a0958050a882a5a285908487a3a381408184a0))).map Grid.toRows)
private def box17503_5_gram384_run0 : Option (Grid 11) := box17503_5_gram384_run0Rows.map Grid.ofRows
private theorem box17503_5_gram384_run0_eq : (box17503_5_gram383_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a0958050a882a5a285908487a3a381408184a0)) = box17503_5_gram384_run0 := by decide +kernel

private def box17503_5_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram384_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a09580))).map Grid.toRows)
private def box17503_5_gram384_run8 : Option (Grid 11) := box17503_5_gram384_run8Rows.map Grid.ofRows
private theorem box17503_5_gram384_run8_eq : (box17503_5_gram384_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a09580)) = box17503_5_gram384_run8 := by decide +kernel

private def box17503_5_gram384_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram384_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572858271729692a1a98197819381))).map Grid.toRows)
private def box17503_5_gram384_run16 : Option (Grid 11) := box17503_5_gram384_run16Rows.map Grid.ofRows
private theorem box17503_5_gram384_run16_eq : (box17503_5_gram384_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28572858271729692a1a98197819381)) = box17503_5_gram384_run16 := by decide +kernel

private def box17503_5_gram384_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram384_run16.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_5_gram384_run24 : Option (Grid 11) := box17503_5_gram384_run24Rows.map Grid.ofRows
private theorem box17503_5_gram384_run24_eq : (box17503_5_gram384_run16.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_5_gram384_run24 := by decide +kernel

private theorem box17503_5_gram384_run : box17503_5_gram383_left.bind (run row17503Orientation.signs 28 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a0958050a882a5a285908487a3a381408184a0) = box17503_5_gram384_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a0958050a882a5a285908487a3a381408184a0 box17503_5_gram384_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a09580 box17503_5_gram384_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a99276a28572858271729692a1a98197819381 box17503_5_gram384_run16_eq (box17503_5_gram384_run24_eq)))

def box17503_5_gram384 : Tree 11 := .close 28 0x321032a921a99276a28572858271729692a1a98197819381215075a851989184718387a184a0958050a882a5a285908487a3a381408184a0
private theorem box17503_5_gram384_checked : box17503_5_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram383_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram384_run (by decide +kernel)

private def box17503_5_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram383_right.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a89084718350a287a1a25050a8918487a3a381a081408184a0))).map Grid.toRows)
private def box17503_5_gram385_run0 : Option (Grid 11) := box17503_5_gram385_run0Rows.map Grid.ofRows
private theorem box17503_5_gram385_run0_eq : (box17503_5_gram383_right.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a89084718350a287a1a25050a8918487a3a381a081408184a0)) = box17503_5_gram385_run0 := by decide +kernel

private def box17503_5_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram385_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a89084718350a287a1))).map Grid.toRows)
private def box17503_5_gram385_run8 : Option (Grid 11) := box17503_5_gram385_run8Rows.map Grid.ofRows
private theorem box17503_5_gram385_run8_eq : (box17503_5_gram385_run0.bind (run row17503Orientation.signs 8 0x927692857285978182a09580a25075a89084718350a287a1)) = box17503_5_gram385_run8 := by decide +kernel

private def box17503_5_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram385_run8.bind (run row17503Orientation.signs 4 0x9276928572859781))).map Grid.toRows)
private def box17503_5_gram385_run16 : Option (Grid 11) := box17503_5_gram385_run16Rows.map Grid.ofRows
private theorem box17503_5_gram385_run16_eq : (box17503_5_gram385_run8.bind (run row17503Orientation.signs 4 0x9276928572859781)) = box17503_5_gram385_run16 := by decide +kernel

private theorem box17503_5_gram385_run : box17503_5_gram383_right.bind (run row17503Orientation.signs 20 0x927692857285978182a09580a25075a89084718350a287a1a25050a8918487a3a381a081408184a0) = box17503_5_gram385_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927692857285978182a09580a25075a89084718350a287a1a25050a8918487a3a381a081408184a0 box17503_5_gram385_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927692857285978182a09580a25075a89084718350a287a1 box17503_5_gram385_run8_eq (box17503_5_gram385_run16_eq))

def box17503_5_gram385 : Tree 11 := .close 20 0x927692857285978182a09580a25075a89084718350a287a1a25050a8918487a3a381a081408184a0
private theorem box17503_5_gram385_checked : box17503_5_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram383_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram385_run (by decide +kernel)

def box17503_5_gram383 : Tree 11 := .split 1 0xa041 8 10 (-107421595418692) box17503_5_gram384 box17503_5_gram385
private theorem box17503_5_gram383_checked : box17503_5_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram381_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram383_run box17503_5_gram383_left_eq box17503_5_gram383_right_eq box17503_5_gram384_checked box17503_5_gram385_checked

def box17503_5_gram381 : Tree 11 := .split 6 0x4081904184a0a08140818031 1 10 (132957403678015) box17503_5_gram382 box17503_5_gram383
private theorem box17503_5_gram381_checked : box17503_5_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram379_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram381_run box17503_5_gram381_left_eq box17503_5_gram381_right_eq box17503_5_gram382_checked box17503_5_gram383_checked

def box17503_5_gram379 : Tree 11 := .split 1 0xa041 1 8 (73159694193337) box17503_5_gram380 box17503_5_gram381
private theorem box17503_5_gram379_checked : box17503_5_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram375_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram379_run box17503_5_gram379_left_eq box17503_5_gram379_right_eq box17503_5_gram380_checked box17503_5_gram381_checked

def box17503_5_gram375 : Tree 11 := .split 1 0x91a4 8 10 (-120189499548354) box17503_5_gram376 box17503_5_gram379
private theorem box17503_5_gram375_checked : box17503_5_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram375_run box17503_5_gram375_left_eq box17503_5_gram375_right_eq box17503_5_gram376_checked box17503_5_gram379_checked

def box17503_5_gram367 : Tree 11 := .split 1 0x8031 1 10 (120189499548353) box17503_5_gram368 box17503_5_gram375
private theorem box17503_5_gram367_checked : box17503_5_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram363_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram367_run box17503_5_gram367_left_eq box17503_5_gram367_right_eq box17503_5_gram368_checked box17503_5_gram375_checked

def box17503_5_gram363 : Tree 11 := .split 0 0x0 1 8 (48432248166740) box17503_5_gram364 box17503_5_gram367
private theorem box17503_5_gram363_checked : box17503_5_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram339_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram363_run box17503_5_gram363_left_eq box17503_5_gram363_right_eq box17503_5_gram364_checked box17503_5_gram367_checked

def box17503_5_gram339 : Tree 11 := .split 0 0x0 8 10 (-145725307807677) box17503_5_gram340 box17503_5_gram363
theorem box17503_5_gram339_checked : box17503_5_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram338_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram339_run box17503_5_gram339_left_eq box17503_5_gram339_right_eq box17503_5_gram340_checked box17503_5_gram363_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
