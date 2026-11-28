module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram454_left.bind (run row17503Orientation.signs 8 0x91a4a28582a5a28582a5a28582a5a285408184a582a5a985a285))).map Grid.toRows)
private def box17503_7_gram455_run0 : Option (Grid 11) := box17503_7_gram455_run0Rows.map Grid.ofRows
private theorem box17503_7_gram455_run0_eq : (box17503_7_gram454_left.bind (run row17503Orientation.signs 8 0x91a4a28582a5a28582a5a28582a5a285408184a582a5a985a285)) = box17503_7_gram455_run0 := by decide +kernel

private def box17503_7_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram455_run0.bind (run row17503Orientation.signs 5 0x91a4a28582a5a28582a5))).map Grid.toRows)
private def box17503_7_gram455_run8 : Option (Grid 11) := box17503_7_gram455_run8Rows.map Grid.ofRows
private theorem box17503_7_gram455_run8_eq : (box17503_7_gram455_run0.bind (run row17503Orientation.signs 5 0x91a4a28582a5a28582a5)) = box17503_7_gram455_run8 := by decide +kernel

private theorem box17503_7_gram455_run : box17503_7_gram454_left.bind (run row17503Orientation.signs 13 0x91a4a28582a5a28582a5a28582a5a285408184a582a5a985a285) = box17503_7_gram455_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4a28582a5a28582a5a28582a5a285408184a582a5a985a285 box17503_7_gram455_run0_eq (box17503_7_gram455_run8_eq)

private def box17503_7_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram455_run8 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram455_left : Option (Grid 11) := box17503_7_gram455_leftRows.map Grid.ofRows
private theorem box17503_7_gram455_left_eq : splitChild? row17503Orientation.signs box17503_7_gram455_run8 0 0 1 8 (50300022876450) false = box17503_7_gram455_left := by decide +kernel

private def box17503_7_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram455_run8 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram455_right : Option (Grid 11) := box17503_7_gram455_rightRows.map Grid.ofRows
private theorem box17503_7_gram455_right_eq : splitChild? row17503Orientation.signs box17503_7_gram455_run8 0 0 1 8 (50300022876450) true = box17503_7_gram455_right := by decide +kernel

private def box17503_7_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram455_left.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a98061203210438170814081904187312180))).map Grid.toRows)
private def box17503_7_gram456_run0 : Option (Grid 11) := box17503_7_gram456_run0Rows.map Grid.ofRows
private theorem box17503_7_gram456_run0_eq : (box17503_7_gram455_left.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a98061203210438170814081904187312180)) = box17503_7_gram456_run0 := by decide +kernel

private def box17503_7_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram456_run0.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a980))).map Grid.toRows)
private def box17503_7_gram456_run8 : Option (Grid 11) := box17503_7_gram456_run8Rows.map Grid.ofRows
private theorem box17503_7_gram456_run8_eq : (box17503_7_gram456_run0.bind (run row17503Orientation.signs 8 0x4031a980431090814031431091a4a980)) = box17503_7_gram456_run8 := by decide +kernel

private theorem box17503_7_gram456_run : box17503_7_gram455_left.bind (run row17503Orientation.signs 16 0x4031a980431090814031431091a4a98061203210438170814081904187312180) = box17503_7_gram456_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x4031a980431090814031431091a4a98061203210438170814081904187312180 box17503_7_gram456_run0_eq (box17503_7_gram456_run8_eq)

private def box17503_7_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram456_run8 0 0 1 10 (172313925735362) false).map Grid.toRows)
private def box17503_7_gram456_left : Option (Grid 11) := box17503_7_gram456_leftRows.map Grid.ofRows
private theorem box17503_7_gram456_left_eq : splitChild? row17503Orientation.signs box17503_7_gram456_run8 0 0 1 10 (172313925735362) false = box17503_7_gram456_left := by decide +kernel

private def box17503_7_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram456_run8 0 0 1 10 (172313925735362) true).map Grid.toRows)
private def box17503_7_gram456_right : Option (Grid 11) := box17503_7_gram456_rightRows.map Grid.ofRows
private theorem box17503_7_gram456_right_eq : splitChild? row17503Orientation.signs box17503_7_gram456_run8 0 0 1 10 (172313925735362) true = box17503_7_gram456_right := by decide +kernel

private def box17503_7_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram456_left.bind (run row17503Orientation.signs 7 0x908191a4431092a1a07140314310))).map Grid.toRows)
private def box17503_7_gram457_run0 : Option (Grid 11) := box17503_7_gram457_run0Rows.map Grid.ofRows
private theorem box17503_7_gram457_run0_eq : (box17503_7_gram456_left.bind (run row17503Orientation.signs 7 0x908191a4431092a1a07140314310)) = box17503_7_gram457_run0 := by decide +kernel

private theorem box17503_7_gram457_run : box17503_7_gram456_left.bind (run row17503Orientation.signs 7 0x908191a4431092a1a07140314310) = box17503_7_gram457_run0 :=
  box17503_7_gram457_run0_eq

private def box17503_7_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram457_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram457_left : Option (Grid 11) := box17503_7_gram457_leftRows.map Grid.ofRows
private theorem box17503_7_gram457_left_eq : splitChild? row17503Orientation.signs box17503_7_gram457_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram457_left := by decide +kernel

private def box17503_7_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram457_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram457_right : Option (Grid 11) := box17503_7_gram457_rightRows.map Grid.ofRows
private theorem box17503_7_gram457_right_eq : splitChild? row17503Orientation.signs box17503_7_gram457_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram457_right := by decide +kernel

private def box17503_7_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram457_left.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281408184a0421064a991a4408184a0a980))).map Grid.toRows)
private def box17503_7_gram458_run0 : Option (Grid 11) := box17503_7_gram458_run0Rows.map Grid.ofRows
private theorem box17503_7_gram458_run0_eq : (box17503_7_gram457_left.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281408184a0421064a991a4408184a0a980)) = box17503_7_gram458_run0 := by decide +kernel

private def box17503_7_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram458_run0.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281))).map Grid.toRows)
private def box17503_7_gram458_run8 : Option (Grid 11) := box17503_7_gram458_run8Rows.map Grid.ofRows
private theorem box17503_7_gram458_run8_eq : (box17503_7_gram458_run0.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281)) = box17503_7_gram458_run8 := by decide +kernel

private def box17503_7_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram458_run8.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4408184a0a98064204296a08460844081))).map Grid.toRows)
private def box17503_7_gram458_run16 : Option (Grid 11) := box17503_7_gram458_run16Rows.map Grid.ofRows
private theorem box17503_7_gram458_run16_eq : (box17503_7_gram458_run8.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4408184a0a98064204296a08460844081)) = box17503_7_gram458_run16 := by decide +kernel

private def box17503_7_gram458_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram458_run16.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4))).map Grid.toRows)
private def box17503_7_gram458_run24 : Option (Grid 11) := box17503_7_gram458_run24Rows.map Grid.ofRows
private theorem box17503_7_gram458_run24_eq : (box17503_7_gram458_run16.bind (run row17503Orientation.signs 8 0x429664829281428082406420429692a4)) = box17503_7_gram458_run24 := by decide +kernel

private theorem box17503_7_gram458_run : box17503_7_gram457_left.bind (run row17503Orientation.signs 32 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281408184a0421064a991a4408184a0a980) = box17503_7_gram458_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281408184a0421064a991a4408184a0a980 box17503_7_gram458_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281 box17503_7_gram458_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x429664829281428082406420429692a4408184a0a98064204296a08460844081 box17503_7_gram458_run16_eq (box17503_7_gram458_run24_eq)))

def box17503_7_gram458 : Tree 11 := .close 32 0x429664829281428082406420429692a4408184a0a98064204296a084608440818671927184a042806194a08497814281408184a0421064a991a4408184a0a980
private theorem box17503_7_gram458_checked : box17503_7_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram457_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram458_run (by decide +kernel)

private def box17503_7_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram457_right.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_7_gram459_run0 : Option (Grid 11) := box17503_7_gram459_run0Rows.map Grid.ofRows
private theorem box17503_7_gram459_run0_eq : (box17503_7_gram457_right.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_7_gram459_run0 := by decide +kernel

private theorem box17503_7_gram459_run : box17503_7_gram457_right.bind (run row17503Orientation.signs 2 0x86716194) = box17503_7_gram459_run0 :=
  box17503_7_gram459_run0_eq

private def box17503_7_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram459_run0 0 0 1 8 (25740584279472) false).map Grid.toRows)
private def box17503_7_gram459_left : Option (Grid 11) := box17503_7_gram459_leftRows.map Grid.ofRows
private theorem box17503_7_gram459_left_eq : splitChild? row17503Orientation.signs box17503_7_gram459_run0 0 0 1 8 (25740584279472) false = box17503_7_gram459_left := by decide +kernel

private def box17503_7_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram459_run0 0 0 1 8 (25740584279472) true).map Grid.toRows)
private def box17503_7_gram459_right : Option (Grid 11) := box17503_7_gram459_rightRows.map Grid.ofRows
private theorem box17503_7_gram459_right_eq : splitChild? row17503Orientation.signs box17503_7_gram459_run0 0 0 1 8 (25740584279472) true = box17503_7_gram459_right := by decide +kernel

private def box17503_7_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram459_left.bind (run row17503Orientation.signs 8 0x6082864260424281218082404210429660846481928140818671804187318431))).map Grid.toRows)
private def box17503_7_gram460_run0 : Option (Grid 11) := box17503_7_gram460_run0Rows.map Grid.ofRows
private theorem box17503_7_gram460_run0_eq : (box17503_7_gram459_left.bind (run row17503Orientation.signs 8 0x6082864260424281218082404210429660846481928140818671804187318431)) = box17503_7_gram460_run0 := by decide +kernel

private def box17503_7_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram460_run0.bind (run row17503Orientation.signs 8 0x60828642604242812180824042104296))).map Grid.toRows)
private def box17503_7_gram460_run8 : Option (Grid 11) := box17503_7_gram460_run8Rows.map Grid.ofRows
private theorem box17503_7_gram460_run8_eq : (box17503_7_gram460_run0.bind (run row17503Orientation.signs 8 0x60828642604242812180824042104296)) = box17503_7_gram460_run8 := by decide +kernel

private theorem box17503_7_gram460_run : box17503_7_gram459_left.bind (run row17503Orientation.signs 16 0x6082864260424281218082404210429660846481928140818671804187318431) = box17503_7_gram460_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x6082864260424281218082404210429660846481928140818671804187318431 box17503_7_gram460_run0_eq (box17503_7_gram460_run8_eq)

def box17503_7_gram460 : Tree 11 := .close 16 0x6082864260424281218082404210429660846481928140818671804187318431
private theorem box17503_7_gram460_checked : box17503_7_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram459_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram460_run (by decide +kernel)

private def box17503_7_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram459_right.bind (run row17503Orientation.signs 8 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180421053a8608484a140818031a3212180))).map Grid.toRows)
private def box17503_7_gram461_run0 : Option (Grid 11) := box17503_7_gram461_run0Rows.map Grid.ofRows
private theorem box17503_7_gram461_run0_eq : (box17503_7_gram459_right.bind (run row17503Orientation.signs 8 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180421053a8608484a140818031a3212180)) = box17503_7_gram461_run0 := by decide +kernel

private def box17503_7_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram461_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180))).map Grid.toRows)
private def box17503_7_gram461_run8 : Option (Grid 11) := box17503_7_gram461_run8Rows.map Grid.ofRows
private theorem box17503_7_gram461_run8_eq : (box17503_7_gram461_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180)) = box17503_7_gram461_run8 := by decide +kernel

private def box17503_7_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram461_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2534081a321849064806420))).map Grid.toRows)
private def box17503_7_gram461_run16 : Option (Grid 11) := box17503_7_gram461_run16Rows.map Grid.ofRows
private theorem box17503_7_gram461_run16_eq : (box17503_7_gram461_run8.bind (run row17503Orientation.signs 8 0x8420429682a5a2534081a321849064806420)) = box17503_7_gram461_run16 := by decide +kernel

private def box17503_7_gram461_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram461_run16.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_7_gram461_run24 : Option (Grid 11) := box17503_7_gram461_run24Rows.map Grid.ofRows
private theorem box17503_7_gram461_run24_eq : (box17503_7_gram461_run16.bind (run row17503Orientation.signs 1 0x8420)) = box17503_7_gram461_run24 := by decide +kernel

private theorem box17503_7_gram461_run : box17503_7_gram459_right.bind (run row17503Orientation.signs 25 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180421053a8608484a140818031a3212180) = box17503_7_gram461_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180421053a8608484a140818031a3212180 box17503_7_gram461_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180 box17503_7_gram461_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8420429682a5a2534081a321849064806420 box17503_7_gram461_run16_eq (box17503_7_gram461_run24_eq)))

def box17503_7_gram461 : Tree 11 := .close 25 0x8420429682a5a2534081a321849064806420321053a8a38590629281428140812180421053a8608484a140818031a3212180
private theorem box17503_7_gram461_checked : box17503_7_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram459_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram461_run (by decide +kernel)

def box17503_7_gram459 : Tree 11 := .split 2 0x86716194 1 8 (25740584279472) box17503_7_gram460 box17503_7_gram461
private theorem box17503_7_gram459_checked : box17503_7_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram457_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram459_run box17503_7_gram459_left_eq box17503_7_gram459_right_eq box17503_7_gram460_checked box17503_7_gram461_checked

def box17503_7_gram457 : Tree 11 := .split 7 0x908191a4431092a1a07140314310 8 10 (-172313925735363) box17503_7_gram458 box17503_7_gram459
private theorem box17503_7_gram457_checked : box17503_7_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram456_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram457_run box17503_7_gram457_left_eq box17503_7_gram457_right_eq box17503_7_gram458_checked box17503_7_gram459_checked

private def box17503_7_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram456_right.bind (run row17503Orientation.signs 8 0x6194908191a4a980908153a8a38591a4a98053a8a385908153a891a4a071a341a04140314310))).map Grid.toRows)
private def box17503_7_gram462_run0 : Option (Grid 11) := box17503_7_gram462_run0Rows.map Grid.ofRows
private theorem box17503_7_gram462_run0_eq : (box17503_7_gram456_right.bind (run row17503Orientation.signs 8 0x6194908191a4a980908153a8a38591a4a98053a8a385908153a891a4a071a341a04140314310)) = box17503_7_gram462_run0 := by decide +kernel

private def box17503_7_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram462_run0.bind (run row17503Orientation.signs 8 0x6194908191a4a980908153a8a38591a4a98053a8a385))).map Grid.toRows)
private def box17503_7_gram462_run8 : Option (Grid 11) := box17503_7_gram462_run8Rows.map Grid.ofRows
private theorem box17503_7_gram462_run8_eq : (box17503_7_gram462_run0.bind (run row17503Orientation.signs 8 0x6194908191a4a980908153a8a38591a4a98053a8a385)) = box17503_7_gram462_run8 := by decide +kernel

private def box17503_7_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram462_run8.bind (run row17503Orientation.signs 3 0x6194908191a4))).map Grid.toRows)
private def box17503_7_gram462_run16 : Option (Grid 11) := box17503_7_gram462_run16Rows.map Grid.ofRows
private theorem box17503_7_gram462_run16_eq : (box17503_7_gram462_run8.bind (run row17503Orientation.signs 3 0x6194908191a4)) = box17503_7_gram462_run16 := by decide +kernel

private theorem box17503_7_gram462_run : box17503_7_gram456_right.bind (run row17503Orientation.signs 19 0x6194908191a4a980908153a8a38591a4a98053a8a385908153a891a4a071a341a04140314310) = box17503_7_gram462_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x6194908191a4a980908153a8a38591a4a98053a8a385908153a891a4a071a341a04140314310 box17503_7_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x6194908191a4a980908153a8a38591a4a98053a8a385 box17503_7_gram462_run8_eq (box17503_7_gram462_run16_eq))

private def box17503_7_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram462_run16 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram462_left : Option (Grid 11) := box17503_7_gram462_leftRows.map Grid.ofRows
private theorem box17503_7_gram462_left_eq : splitChild? row17503Orientation.signs box17503_7_gram462_run16 0 0 8 10 (-172313925735363) false = box17503_7_gram462_left := by decide +kernel

private def box17503_7_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram462_run16 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram462_right : Option (Grid 11) := box17503_7_gram462_rightRows.map Grid.ofRows
private theorem box17503_7_gram462_right_eq : splitChild? row17503Orientation.signs box17503_7_gram462_run16 0 0 8 10 (-172313925735363) true = box17503_7_gram462_right := by decide +kernel

private def box17503_7_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram462_left.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a38591a470a487a397814081867184a0a980))).map Grid.toRows)
private def box17503_7_gram463_run0 : Option (Grid 11) := box17503_7_gram463_run0Rows.map Grid.ofRows
private theorem box17503_7_gram463_run0_eq : (box17503_7_gram462_left.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a38591a470a487a397814081867184a0a980)) = box17503_7_gram463_run0 := by decide +kernel

private def box17503_7_gram463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram463_run0.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a385))).map Grid.toRows)
private def box17503_7_gram463_run8 : Option (Grid 11) := box17503_7_gram463_run8Rows.map Grid.ofRows
private theorem box17503_7_gram463_run8_eq : (box17503_7_gram463_run0.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a385)) = box17503_7_gram463_run8 := by decide +kernel

private def box17503_7_gram463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram463_run8.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a0))).map Grid.toRows)
private def box17503_7_gram463_run16 : Option (Grid 11) := box17503_7_gram463_run16Rows.map Grid.ofRows
private theorem box17503_7_gram463_run16_eq : (box17503_7_gram463_run8.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a0)) = box17503_7_gram463_run16 := by decide +kernel

private def box17503_7_gram463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram463_run16.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073))).map Grid.toRows)
private def box17503_7_gram463_run24 : Option (Grid 11) := box17503_7_gram463_run24Rows.map Grid.ofRows
private theorem box17503_7_gram463_run24_eq : (box17503_7_gram463_run16.bind (run row17503Orientation.signs 8 0x918484628162867184a042802180824084206420429682a56194608487a38073)) = box17503_7_gram463_run24 := by decide +kernel

private def box17503_7_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram463_run24.bind (run row17503Orientation.signs 8 0x918484628162867184a0428021808240))).map Grid.toRows)
private def box17503_7_gram463_run32 : Option (Grid 11) := box17503_7_gram463_run32Rows.map Grid.ofRows
private theorem box17503_7_gram463_run32_eq : (box17503_7_gram463_run24.bind (run row17503Orientation.signs 8 0x918484628162867184a0428021808240)) = box17503_7_gram463_run32 := by decide +kernel

private theorem box17503_7_gram463_run : box17503_7_gram462_left.bind (run row17503Orientation.signs 40 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a38591a470a487a397814081867184a0a980) = box17503_7_gram463_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a38591a470a487a397814081867184a0a980 box17503_7_gram463_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a385 box17503_7_gram463_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a0 box17503_7_gram463_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x918484628162867184a042802180824084206420429682a56194608487a38073 box17503_7_gram463_run24_eq (box17503_7_gram463_run32_eq))))

def box17503_7_gram463 : Tree 11 := .close 40 0x918484628162867184a042802180824084206420429682a56194608487a38073a2534281408186719271a341a03184a064804310421084a964a953a891a8a38591a470a487a397814081867184a0a980
private theorem box17503_7_gram463_checked : box17503_7_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram462_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram463_run (by decide +kernel)

private def box17503_7_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram462_right.bind (run row17503Orientation.signs 3 0x42a0a25353a8))).map Grid.toRows)
private def box17503_7_gram464_run0 : Option (Grid 11) := box17503_7_gram464_run0Rows.map Grid.ofRows
private theorem box17503_7_gram464_run0_eq : (box17503_7_gram462_right.bind (run row17503Orientation.signs 3 0x42a0a25353a8)) = box17503_7_gram464_run0 := by decide +kernel

private theorem box17503_7_gram464_run : box17503_7_gram462_right.bind (run row17503Orientation.signs 3 0x42a0a25353a8) = box17503_7_gram464_run0 :=
  box17503_7_gram464_run0_eq

private def box17503_7_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram464_run0 0 0 1 8 (25740584279472) false).map Grid.toRows)
private def box17503_7_gram464_left : Option (Grid 11) := box17503_7_gram464_leftRows.map Grid.ofRows
private theorem box17503_7_gram464_left_eq : splitChild? row17503Orientation.signs box17503_7_gram464_run0 0 0 1 8 (25740584279472) false = box17503_7_gram464_left := by decide +kernel

private def box17503_7_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram464_run0 0 0 1 8 (25740584279472) true).map Grid.toRows)
private def box17503_7_gram464_right : Option (Grid 11) := box17503_7_gram464_rightRows.map Grid.ofRows
private theorem box17503_7_gram464_right_eq : splitChild? row17503Orientation.signs box17503_7_gram464_run0 0 0 1 8 (25740584279472) true = box17503_7_gram464_right := by decide +kernel

private def box17503_7_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram464_left.bind (run row17503Orientation.signs 8 0x86424281824084206420429682a5a2536481a38192814281608140818671804187318431))).map Grid.toRows)
private def box17503_7_gram465_run0 : Option (Grid 11) := box17503_7_gram465_run0Rows.map Grid.ofRows
private theorem box17503_7_gram465_run0_eq : (box17503_7_gram464_left.bind (run row17503Orientation.signs 8 0x86424281824084206420429682a5a2536481a38192814281608140818671804187318431)) = box17503_7_gram465_run0 := by decide +kernel

private def box17503_7_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram465_run0.bind (run row17503Orientation.signs 8 0x86424281824084206420429682a5a2536481a381))).map Grid.toRows)
private def box17503_7_gram465_run8 : Option (Grid 11) := box17503_7_gram465_run8Rows.map Grid.ofRows
private theorem box17503_7_gram465_run8_eq : (box17503_7_gram465_run0.bind (run row17503Orientation.signs 8 0x86424281824084206420429682a5a2536481a381)) = box17503_7_gram465_run8 := by decide +kernel

private def box17503_7_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram465_run8.bind (run row17503Orientation.signs 2 0x86424281))).map Grid.toRows)
private def box17503_7_gram465_run16 : Option (Grid 11) := box17503_7_gram465_run16Rows.map Grid.ofRows
private theorem box17503_7_gram465_run16_eq : (box17503_7_gram465_run8.bind (run row17503Orientation.signs 2 0x86424281)) = box17503_7_gram465_run16 := by decide +kernel

private theorem box17503_7_gram465_run : box17503_7_gram464_left.bind (run row17503Orientation.signs 18 0x86424281824084206420429682a5a2536481a38192814281608140818671804187318431) = box17503_7_gram465_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x86424281824084206420429682a5a2536481a38192814281608140818671804187318431 box17503_7_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x86424281824084206420429682a5a2536481a381 box17503_7_gram465_run8_eq (box17503_7_gram465_run16_eq))

def box17503_7_gram465 : Tree 11 := .close 18 0x86424281824084206420429682a5a2536481a38192814281608140818671804187318431
private theorem box17503_7_gram465_checked : box17503_7_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram464_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram465_run (by decide +kernel)

private def box17503_7_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram464_right.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5928190816081408186718031a3212180))).map Grid.toRows)
private def box17503_7_gram466_run0 : Option (Grid 11) := box17503_7_gram466_run0Rows.map Grid.ofRows
private theorem box17503_7_gram466_run0_eq : (box17503_7_gram464_right.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5928190816081408186718031a3212180)) = box17503_7_gram466_run0 := by decide +kernel

private def box17503_7_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram466_run0.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5))).map Grid.toRows)
private def box17503_7_gram466_run8 : Option (Grid 11) := box17503_7_gram466_run8Rows.map Grid.ofRows
private theorem box17503_7_gram466_run8_eq : (box17503_7_gram466_run0.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5)) = box17503_7_gram466_run8 := by decide +kernel

private def box17503_7_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram466_run8.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180642082a591a4825487a3a25390624281))).map Grid.toRows)
private def box17503_7_gram466_run16 : Option (Grid 11) := box17503_7_gram466_run16Rows.map Grid.ofRows
private theorem box17503_7_gram466_run16_eq : (box17503_7_gram466_run8.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180642082a591a4825487a3a25390624281)) = box17503_7_gram466_run16 := by decide +kernel

private def box17503_7_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram466_run16.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180))).map Grid.toRows)
private def box17503_7_gram466_run24 : Option (Grid 11) := box17503_7_gram466_run24Rows.map Grid.ofRows
private theorem box17503_7_gram466_run24_eq : (box17503_7_gram466_run16.bind (run row17503Orientation.signs 8 0x2176619491a2729197817281648091802180)) = box17503_7_gram466_run24 := by decide +kernel

private def box17503_7_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram466_run24.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_7_gram466_run32 : Option (Grid 11) := box17503_7_gram466_run32Rows.map Grid.ofRows
private theorem box17503_7_gram466_run32_eq : (box17503_7_gram466_run24.bind (run row17503Orientation.signs 1 0x2176)) = box17503_7_gram466_run32 := by decide +kernel

private theorem box17503_7_gram466_run : box17503_7_gram464_right.bind (run row17503Orientation.signs 33 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5928190816081408186718031a3212180) = box17503_7_gram466_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5928190816081408186718031a3212180 box17503_7_gram466_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5 box17503_7_gram466_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x2176619491a2729197817281648091802180642082a591a4825487a3a25390624281 box17503_7_gram466_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x2176619491a2729197817281648091802180 box17503_7_gram466_run24_eq (box17503_7_gram466_run32_eq))))

def box17503_7_gram466 : Tree 11 := .close 33 0x2176619491a2729197817281648091802180642082a591a4825487a3a253906242818431a321a98021804310321053a882a5928190816081408186718031a3212180
private theorem box17503_7_gram466_checked : box17503_7_gram466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram464_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram466_run (by decide +kernel)

def box17503_7_gram464 : Tree 11 := .split 3 0x42a0a25353a8 1 8 (25740584279472) box17503_7_gram465 box17503_7_gram466
private theorem box17503_7_gram464_checked : box17503_7_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram462_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram464_run box17503_7_gram464_left_eq box17503_7_gram464_right_eq box17503_7_gram465_checked box17503_7_gram466_checked

def box17503_7_gram462 : Tree 11 := .split 19 0x6194908191a4a980908153a8a38591a4a98053a8a385908153a891a4a071a341a04140314310 8 10 (-172313925735363) box17503_7_gram463 box17503_7_gram464
private theorem box17503_7_gram462_checked : box17503_7_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram456_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram462_run box17503_7_gram462_left_eq box17503_7_gram462_right_eq box17503_7_gram463_checked box17503_7_gram464_checked

def box17503_7_gram456 : Tree 11 := .split 16 0x4031a980431090814031431091a4a98061203210438170814081904187312180 1 10 (172313925735362) box17503_7_gram457 box17503_7_gram462
private theorem box17503_7_gram456_checked : box17503_7_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram456_run box17503_7_gram456_left_eq box17503_7_gram456_right_eq box17503_7_gram457_checked box17503_7_gram462_checked

private def box17503_7_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram455_right.bind (run row17503Orientation.signs 6 0x91a4a980218091a890418031))).map Grid.toRows)
private def box17503_7_gram467_run0 : Option (Grid 11) := box17503_7_gram467_run0Rows.map Grid.ofRows
private theorem box17503_7_gram467_run0_eq : (box17503_7_gram455_right.bind (run row17503Orientation.signs 6 0x91a4a980218091a890418031)) = box17503_7_gram467_run0 := by decide +kernel

private theorem box17503_7_gram467_run : box17503_7_gram455_right.bind (run row17503Orientation.signs 6 0x91a4a980218091a890418031) = box17503_7_gram467_run0 :=
  box17503_7_gram467_run0_eq

private def box17503_7_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram467_run0 0 0 1 10 (172313925735362) false).map Grid.toRows)
private def box17503_7_gram467_left : Option (Grid 11) := box17503_7_gram467_leftRows.map Grid.ofRows
private theorem box17503_7_gram467_left_eq : splitChild? row17503Orientation.signs box17503_7_gram467_run0 0 0 1 10 (172313925735362) false = box17503_7_gram467_left := by decide +kernel

private def box17503_7_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram467_run0 0 0 1 10 (172313925735362) true).map Grid.toRows)
private def box17503_7_gram467_right : Option (Grid 11) := box17503_7_gram467_rightRows.map Grid.ofRows
private theorem box17503_7_gram467_right_eq : splitChild? row17503Orientation.signs box17503_7_gram467_run0 0 0 1 10 (172313925735362) true = box17503_7_gram467_right := by decide +kernel

private def box17503_7_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram467_left.bind (run row17503Orientation.signs 8 0x42a14210408184a9a98090819041408184a1))).map Grid.toRows)
private def box17503_7_gram468_run0 : Option (Grid 11) := box17503_7_gram468_run0Rows.map Grid.ofRows
private theorem box17503_7_gram468_run0_eq : (box17503_7_gram467_left.bind (run row17503Orientation.signs 8 0x42a14210408184a9a98090819041408184a1)) = box17503_7_gram468_run0 := by decide +kernel

private def box17503_7_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram468_run0.bind (run row17503Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box17503_7_gram468_run8 : Option (Grid 11) := box17503_7_gram468_run8Rows.map Grid.ofRows
private theorem box17503_7_gram468_run8_eq : (box17503_7_gram468_run0.bind (run row17503Orientation.signs 1 0x42a1)) = box17503_7_gram468_run8 := by decide +kernel

private theorem box17503_7_gram468_run : box17503_7_gram467_left.bind (run row17503Orientation.signs 9 0x42a14210408184a9a98090819041408184a1) = box17503_7_gram468_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x42a14210408184a9a98090819041408184a1 box17503_7_gram468_run0_eq (box17503_7_gram468_run8_eq)

private def box17503_7_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram468_run8 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram468_left : Option (Grid 11) := box17503_7_gram468_leftRows.map Grid.ofRows
private theorem box17503_7_gram468_left_eq : splitChild? row17503Orientation.signs box17503_7_gram468_run8 0 0 8 10 (-172313925735363) false = box17503_7_gram468_left := by decide +kernel

private def box17503_7_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram468_run8 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram468_right : Option (Grid 11) := box17503_7_gram468_rightRows.map Grid.ofRows
private theorem box17503_7_gram468_right_eq : splitChild? row17503Orientation.signs box17503_7_gram468_run8 0 0 8 10 (-172313925735363) true = box17503_7_gram468_right := by decide +kernel

private def box17503_7_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram468_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296619492a1428084a964a991a887a1a980))).map Grid.toRows)
private def box17503_7_gram469_run0 : Option (Grid 11) := box17503_7_gram469_run0Rows.map Grid.ofRows
private theorem box17503_7_gram469_run0_eq : (box17503_7_gram468_left.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296619492a1428084a964a991a887a1a980)) = box17503_7_gram469_run0 := by decide +kernel

private def box17503_7_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram469_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296))).map Grid.toRows)
private def box17503_7_gram469_run8 : Option (Grid 11) := box17503_7_gram469_run8Rows.map Grid.ofRows
private theorem box17503_7_gram469_run8_eq : (box17503_7_gram469_run0.bind (run row17503Orientation.signs 8 0x8420429682a5a2856482867182404296)) = box17503_7_gram469_run8 := by decide +kernel

private theorem box17503_7_gram469_run : box17503_7_gram468_left.bind (run row17503Orientation.signs 16 0x8420429682a5a2856482867182404296619492a1428084a964a991a887a1a980) = box17503_7_gram469_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8420429682a5a2856482867182404296619492a1428084a964a991a887a1a980 box17503_7_gram469_run0_eq (box17503_7_gram469_run8_eq)

def box17503_7_gram469 : Tree 11 := .close 16 0x8420429682a5a2856482867182404296619492a1428084a964a991a887a1a980
private theorem box17503_7_gram469_checked : box17503_7_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram468_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram469_run (by decide +kernel)

private def box17503_7_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram468_right.bind (run row17503Orientation.signs 8 0x53a8a385321053a882a5a321a28591a4))).map Grid.toRows)
private def box17503_7_gram470_run0 : Option (Grid 11) := box17503_7_gram470_run0Rows.map Grid.ofRows
private theorem box17503_7_gram470_run0_eq : (box17503_7_gram468_right.bind (run row17503Orientation.signs 8 0x53a8a385321053a882a5a321a28591a4)) = box17503_7_gram470_run0 := by decide +kernel

private theorem box17503_7_gram470_run : box17503_7_gram468_right.bind (run row17503Orientation.signs 8 0x53a8a385321053a882a5a321a28591a4) = box17503_7_gram470_run0 :=
  box17503_7_gram470_run0_eq

private def box17503_7_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram470_run0 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram470_left : Option (Grid 11) := box17503_7_gram470_leftRows.map Grid.ofRows
private theorem box17503_7_gram470_left_eq : splitChild? row17503Orientation.signs box17503_7_gram470_run0 0 0 1 8 (74859461473427) false = box17503_7_gram470_left := by decide +kernel

private def box17503_7_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram470_run0 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram470_right : Option (Grid 11) := box17503_7_gram470_rightRows.map Grid.ofRows
private theorem box17503_7_gram470_right_eq : splitChild? row17503Orientation.signs box17503_7_gram470_run0 0 0 1 8 (74859461473427) true = box17503_7_gram470_right := by decide +kernel

private def box17503_7_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram470_left.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a098518384a193819081708140818031a3212180))).map Grid.toRows)
private def box17503_7_gram471_run0 : Option (Grid 11) := box17503_7_gram471_run0Rows.map Grid.ofRows
private theorem box17503_7_gram471_run0_eq : (box17503_7_gram470_left.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a098518384a193819081708140818031a3212180)) = box17503_7_gram471_run0 := by decide +kernel

private def box17503_7_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run0.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a0985183))).map Grid.toRows)
private def box17503_7_gram471_run8 : Option (Grid 11) := box17503_7_gram471_run8Rows.map Grid.ofRows
private theorem box17503_7_gram471_run8_eq : (box17503_7_gram471_run0.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a0985183)) = box17503_7_gram471_run8 := by decide +kernel

private def box17503_7_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run8.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321))).map Grid.toRows)
private def box17503_7_gram471_run16 : Option (Grid 11) := box17503_7_gram471_run16Rows.map Grid.ofRows
private theorem box17503_7_gram471_run16_eq : (box17503_7_gram471_run8.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321)) = box17503_7_gram471_run16 := by decide +kernel

private def box17503_7_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run16.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4))).map Grid.toRows)
private def box17503_7_gram471_run24 : Option (Grid 11) := box17503_7_gram471_run24Rows.map Grid.ofRows
private theorem box17503_7_gram471_run24_eq : (box17503_7_gram471_run16.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4)) = box17503_7_gram471_run24 := by decide +kernel

private def box17503_7_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run24.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a321))).map Grid.toRows)
private def box17503_7_gram471_run32 : Option (Grid 11) := box17503_7_gram471_run32Rows.map Grid.ofRows
private theorem box17503_7_gram471_run32_eq : (box17503_7_gram471_run24.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a321)) = box17503_7_gram471_run32 := by decide +kernel

private def box17503_7_gram471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run32.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a3858254))).map Grid.toRows)
private def box17503_7_gram471_run40 : Option (Grid 11) := box17503_7_gram471_run40Rows.map Grid.ofRows
private theorem box17503_7_gram471_run40_eq : (box17503_7_gram471_run32.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a3858254)) = box17503_7_gram471_run40 := by decide +kernel

private def box17503_7_gram471_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run40.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980))).map Grid.toRows)
private def box17503_7_gram471_run48 : Option (Grid 11) := box17503_7_gram471_run48Rows.map Grid.ofRows
private theorem box17503_7_gram471_run48_eq : (box17503_7_gram471_run40.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980)) = box17503_7_gram471_run48 := by decide +kernel

private def box17503_7_gram471_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run48.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a5))).map Grid.toRows)
private def box17503_7_gram471_run56 : Option (Grid 11) := box17503_7_gram471_run56Rows.map Grid.ofRows
private theorem box17503_7_gram471_run56_eq : (box17503_7_gram471_run48.bind (run row17503Orientation.signs 8 0x816261528291928186718271726187212180824061207296429682a5)) = box17503_7_gram471_run56 := by decide +kernel

private def box17503_7_gram471_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram471_run56.bind (run row17503Orientation.signs 6 0x816261528291928186718271))).map Grid.toRows)
private def box17503_7_gram471_run64 : Option (Grid 11) := box17503_7_gram471_run64Rows.map Grid.ofRows
private theorem box17503_7_gram471_run64_eq : (box17503_7_gram471_run56.bind (run row17503Orientation.signs 6 0x816261528291928186718271)) = box17503_7_gram471_run64 := by decide +kernel

private theorem box17503_7_gram471_run : box17503_7_gram470_left.bind (run row17503Orientation.signs 70 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a098518384a193819081708140818031a3212180) = box17503_7_gram471_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a098518384a193819081708140818031a3212180 box17503_7_gram471_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a0985183 box17503_7_gram471_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321 box17503_7_gram471_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4 box17503_7_gram471_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a321 box17503_7_gram471_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a3858254 box17503_7_gram471_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980 box17503_7_gram471_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x816261528291928186718271726187212180824061207296429682a5 box17503_7_gram471_run56_eq (box17503_7_gram471_run64_eq))))))))

def box17503_7_gram471 : Tree 11 := .close 70 0x816261528291928186718271726187212180824061207296429682a591a46194a25391a2659292a1a321a980918021806420321053a882a5a385825495a3a2539052978192819081a041a32142802180321053a850a882a5a38591a4825495a35073a25354a14081a041a321a98042802180321075a853a8a098518384a193819081708140818031a3212180
private theorem box17503_7_gram471_checked : box17503_7_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram470_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram471_run (by decide +kernel)

private def box17503_7_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram470_right.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a980218091a882a5a28584a1a081908182318031))).map Grid.toRows)
private def box17503_7_gram472_run0 : Option (Grid 11) := box17503_7_gram472_run0Rows.map Grid.ofRows
private theorem box17503_7_gram472_run0_eq : (box17503_7_gram470_right.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a980218091a882a5a28584a1a081908182318031)) = box17503_7_gram472_run0 := by decide +kernel

private def box17503_7_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram472_run0.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a9802180))).map Grid.toRows)
private def box17503_7_gram472_run8 : Option (Grid 11) := box17503_7_gram472_run8Rows.map Grid.ofRows
private theorem box17503_7_gram472_run8_eq : (box17503_7_gram472_run0.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a9802180)) = box17503_7_gram472_run8 := by decide +kernel

private def box17503_7_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram472_run8.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a4))).map Grid.toRows)
private def box17503_7_gram472_run16 : Option (Grid 11) := box17503_7_gram472_run16Rows.map Grid.ofRows
private theorem box17503_7_gram472_run16_eq : (box17503_7_gram472_run8.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a4)) = box17503_7_gram472_run16 := by decide +kernel

private def box17503_7_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram472_run16.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231))).map Grid.toRows)
private def box17503_7_gram472_run24 : Option (Grid 11) := box17503_7_gram472_run24Rows.map Grid.ofRows
private theorem box17503_7_gram472_run24_eq : (box17503_7_gram472_run16.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231)) = box17503_7_gram472_run24 := by decide +kernel

private def box17503_7_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram472_run24.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a28692645261529052))).map Grid.toRows)
private def box17503_7_gram472_run32 : Option (Grid 11) := box17503_7_gram472_run32Rows.map Grid.ofRows
private theorem box17503_7_gram472_run32_eq : (box17503_7_gram472_run24.bind (run row17503Orientation.signs 8 0x8621829092802180824084204296619491a28692645261529052)) = box17503_7_gram472_run32 := by decide +kernel

private def box17503_7_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram472_run32.bind (run row17503Orientation.signs 5 0x86218290928021808240))).map Grid.toRows)
private def box17503_7_gram472_run40 : Option (Grid 11) := box17503_7_gram472_run40Rows.map Grid.ofRows
private theorem box17503_7_gram472_run40_eq : (box17503_7_gram472_run32.bind (run row17503Orientation.signs 5 0x86218290928021808240)) = box17503_7_gram472_run40 := by decide +kernel

private theorem box17503_7_gram472_run : box17503_7_gram470_right.bind (run row17503Orientation.signs 45 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a980218091a882a5a28584a1a081908182318031) = box17503_7_gram472_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a980218091a882a5a28584a1a081908182318031 box17503_7_gram472_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a9802180 box17503_7_gram472_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a4 box17503_7_gram472_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231 box17503_7_gram472_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8621829092802180824084204296619491a28692645261529052 box17503_7_gram472_run32_eq (box17503_7_gram472_run40_eq)))))

def box17503_7_gram472 : Tree 11 := .close 45 0x8621829092802180824084204296619491a2869264526152905250a8a09854a35043659254a192a18231a321428021803210519882a5a28591a495a39381438140818231a321a980218091a882a5a28584a1a081908182318031
private theorem box17503_7_gram472_checked : box17503_7_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram470_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram472_run (by decide +kernel)

def box17503_7_gram470 : Tree 11 := .split 8 0x53a8a385321053a882a5a321a28591a4 1 8 (74859461473427) box17503_7_gram471 box17503_7_gram472
private theorem box17503_7_gram470_checked : box17503_7_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram468_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram470_run box17503_7_gram470_left_eq box17503_7_gram470_right_eq box17503_7_gram471_checked box17503_7_gram472_checked

def box17503_7_gram468 : Tree 11 := .split 9 0x42a14210408184a9a98090819041408184a1 8 10 (-172313925735363) box17503_7_gram469 box17503_7_gram470
private theorem box17503_7_gram468_checked : box17503_7_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram467_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram468_run box17503_7_gram468_left_eq box17503_7_gram468_right_eq box17503_7_gram469_checked box17503_7_gram470_checked

private def box17503_7_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram467_right.bind (run row17503Orientation.signs 5 0x408191a887a184a1a041))).map Grid.toRows)
private def box17503_7_gram473_run0 : Option (Grid 11) := box17503_7_gram473_run0Rows.map Grid.ofRows
private theorem box17503_7_gram473_run0_eq : (box17503_7_gram467_right.bind (run row17503Orientation.signs 5 0x408191a887a184a1a041)) = box17503_7_gram473_run0 := by decide +kernel

private theorem box17503_7_gram473_run : box17503_7_gram467_right.bind (run row17503Orientation.signs 5 0x408191a887a184a1a041) = box17503_7_gram473_run0 :=
  box17503_7_gram473_run0_eq

private def box17503_7_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram473_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram473_left : Option (Grid 11) := box17503_7_gram473_leftRows.map Grid.ofRows
private theorem box17503_7_gram473_left_eq : splitChild? row17503Orientation.signs box17503_7_gram473_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram473_left := by decide +kernel

private def box17503_7_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram473_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram473_right : Option (Grid 11) := box17503_7_gram473_rightRows.map Grid.ofRows
private theorem box17503_7_gram473_right_eq : splitChild? row17503Orientation.signs box17503_7_gram473_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram473_right := by decide +kernel

private def box17503_7_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram473_left.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_7_gram474_run0 : Option (Grid 11) := box17503_7_gram474_run0Rows.map Grid.ofRows
private theorem box17503_7_gram474_run0_eq : (box17503_7_gram473_left.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_7_gram474_run0 := by decide +kernel

private theorem box17503_7_gram474_run : box17503_7_gram473_left.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_7_gram474_run0 :=
  box17503_7_gram474_run0_eq

def box17503_7_gram474 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_7_gram474_checked : box17503_7_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram473_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram474_run (by decide +kernel)

private def box17503_7_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram473_right.bind (run row17503Orientation.signs 8 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a9804210321053a8a3859081a321218053a890a882a5))).map Grid.toRows)
private def box17503_7_gram475_run0 : Option (Grid 11) := box17503_7_gram475_run0Rows.map Grid.ofRows
private theorem box17503_7_gram475_run0_eq : (box17503_7_gram473_right.bind (run row17503Orientation.signs 8 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a9804210321053a8a3859081a321218053a890a882a5)) = box17503_7_gram475_run0 := by decide +kernel

private def box17503_7_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram475_run0.bind (run row17503Orientation.signs 8 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a98042103210))).map Grid.toRows)
private def box17503_7_gram475_run8 : Option (Grid 11) := box17503_7_gram475_run8Rows.map Grid.ofRows
private theorem box17503_7_gram475_run8_eq : (box17503_7_gram475_run0.bind (run row17503Orientation.signs 8 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a98042103210)) = box17503_7_gram475_run8 := by decide +kernel

private def box17503_7_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram475_run8.bind (run row17503Orientation.signs 8 0x91a46194a321a98021806120321053a882a5a2539081a031a3212180))).map Grid.toRows)
private def box17503_7_gram475_run16 : Option (Grid 11) := box17503_7_gram475_run16Rows.map Grid.ofRows
private theorem box17503_7_gram475_run16_eq : (box17503_7_gram475_run8.bind (run row17503Orientation.signs 8 0x91a46194a321a98021806120321053a882a5a2539081a031a3212180)) = box17503_7_gram475_run16 := by decide +kernel

private def box17503_7_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram475_run16.bind (run row17503Orientation.signs 6 0x91a46194a321a98021806120))).map Grid.toRows)
private def box17503_7_gram475_run24 : Option (Grid 11) := box17503_7_gram475_run24Rows.map Grid.ofRows
private theorem box17503_7_gram475_run24_eq : (box17503_7_gram475_run16.bind (run row17503Orientation.signs 6 0x91a46194a321a98021806120)) = box17503_7_gram475_run24 := by decide +kernel

private theorem box17503_7_gram475_run : box17503_7_gram473_right.bind (run row17503Orientation.signs 30 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a9804210321053a8a3859081a321218053a890a882a5) = box17503_7_gram475_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a9804210321053a8a3859081a321218053a890a882a5 box17503_7_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a98042103210 box17503_7_gram475_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x91a46194a321a98021806120321053a882a5a2539081a031a3212180 box17503_7_gram475_run16_eq (box17503_7_gram475_run24_eq)))

private def box17503_7_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram475_run24 0 0 1 8 (74859461473427) false).map Grid.toRows)
private def box17503_7_gram475_left : Option (Grid 11) := box17503_7_gram475_leftRows.map Grid.ofRows
private theorem box17503_7_gram475_left_eq : splitChild? row17503Orientation.signs box17503_7_gram475_run24 0 0 1 8 (74859461473427) false = box17503_7_gram475_left := by decide +kernel

private def box17503_7_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram475_run24 0 0 1 8 (74859461473427) true).map Grid.toRows)
private def box17503_7_gram475_right : Option (Grid 11) := box17503_7_gram475_rightRows.map Grid.ofRows
private theorem box17503_7_gram475_right_eq : splitChild? row17503Orientation.signs box17503_7_gram475_run24 0 0 1 8 (74859461473427) true = box17503_7_gram475_right := by decide +kernel

private def box17503_7_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram475_left.bind (run row17503Orientation.signs 8 0x429692716480428084a1978142814081867180312180))).map Grid.toRows)
private def box17503_7_gram476_run0 : Option (Grid 11) := box17503_7_gram476_run0Rows.map Grid.ofRows
private theorem box17503_7_gram476_run0_eq : (box17503_7_gram475_left.bind (run row17503Orientation.signs 8 0x429692716480428084a1978142814081867180312180)) = box17503_7_gram476_run0 := by decide +kernel

private def box17503_7_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram476_run0.bind (run row17503Orientation.signs 3 0x429692716480))).map Grid.toRows)
private def box17503_7_gram476_run8 : Option (Grid 11) := box17503_7_gram476_run8Rows.map Grid.ofRows
private theorem box17503_7_gram476_run8_eq : (box17503_7_gram476_run0.bind (run row17503Orientation.signs 3 0x429692716480)) = box17503_7_gram476_run8 := by decide +kernel

private theorem box17503_7_gram476_run : box17503_7_gram475_left.bind (run row17503Orientation.signs 11 0x429692716480428084a1978142814081867180312180) = box17503_7_gram476_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x429692716480428084a1978142814081867180312180 box17503_7_gram476_run0_eq (box17503_7_gram476_run8_eq)

def box17503_7_gram476 : Tree 11 := .close 11 0x429692716480428084a1978142814081867180312180
private theorem box17503_7_gram476_checked : box17503_7_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram475_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram476_run (by decide +kernel)

private def box17503_7_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram475_right.bind (run row17503Orientation.signs 8 0x983193212130321032a921a991a891a4a253a98193813281))).map Grid.toRows)
private def box17503_7_gram477_run0 : Option (Grid 11) := box17503_7_gram477_run0Rows.map Grid.ofRows
private theorem box17503_7_gram477_run0_eq : (box17503_7_gram475_right.bind (run row17503Orientation.signs 8 0x983193212130321032a921a991a891a4a253a98193813281)) = box17503_7_gram477_run0 := by decide +kernel

private def box17503_7_gram477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram477_run0.bind (run row17503Orientation.signs 4 0x9831932121303210))).map Grid.toRows)
private def box17503_7_gram477_run8 : Option (Grid 11) := box17503_7_gram477_run8Rows.map Grid.ofRows
private theorem box17503_7_gram477_run8_eq : (box17503_7_gram477_run0.bind (run row17503Orientation.signs 4 0x9831932121303210)) = box17503_7_gram477_run8 := by decide +kernel

private theorem box17503_7_gram477_run : box17503_7_gram475_right.bind (run row17503Orientation.signs 12 0x983193212130321032a921a991a891a4a253a98193813281) = box17503_7_gram477_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x983193212130321032a921a991a891a4a253a98193813281 box17503_7_gram477_run0_eq (box17503_7_gram477_run8_eq)

def box17503_7_gram477 : Tree 11 := .close 12 0x983193212130321032a921a991a891a4a253a98193813281
private theorem box17503_7_gram477_checked : box17503_7_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram475_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram477_run (by decide +kernel)

def box17503_7_gram475 : Tree 11 := .split 30 0x91a46194a321a98021806120321053a882a5a2539081a031a321218053a882a5a38591a4a253a9804210321053a8a3859081a321218053a890a882a5 1 8 (74859461473427) box17503_7_gram476 box17503_7_gram477
private theorem box17503_7_gram475_checked : box17503_7_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram473_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram475_run box17503_7_gram475_left_eq box17503_7_gram475_right_eq box17503_7_gram476_checked box17503_7_gram477_checked

def box17503_7_gram473 : Tree 11 := .split 5 0x408191a887a184a1a041 8 10 (-172313925735363) box17503_7_gram474 box17503_7_gram475
private theorem box17503_7_gram473_checked : box17503_7_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram467_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram473_run box17503_7_gram473_left_eq box17503_7_gram473_right_eq box17503_7_gram474_checked box17503_7_gram475_checked

def box17503_7_gram467 : Tree 11 := .split 6 0x91a4a980218091a890418031 1 10 (172313925735362) box17503_7_gram468 box17503_7_gram473
private theorem box17503_7_gram467_checked : box17503_7_gram467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram467_run box17503_7_gram467_left_eq box17503_7_gram467_right_eq box17503_7_gram468_checked box17503_7_gram473_checked

def box17503_7_gram455 : Tree 11 := .split 13 0x91a4a28582a5a28582a5a28582a5a285408184a582a5a985a285 1 8 (50300022876450) box17503_7_gram456 box17503_7_gram467
theorem box17503_7_gram455_checked : box17503_7_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram454_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram455_run box17503_7_gram455_left_eq box17503_7_gram455_right_eq box17503_7_gram456_checked box17503_7_gram467_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
