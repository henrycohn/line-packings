module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

/-! # Gram checks for row 29424 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram11_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_6_gram12_run0 : Option (Grid 12) := box29424_6_gram12_run0Rows.map Grid.ofRows
private theorem box29424_6_gram12_run0_eq : (box29424_6_gram11_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_6_gram12_run0 := by decide +kernel

private theorem box29424_6_gram12_run : box29424_6_gram11_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_6_gram12_run0 :=
  box29424_6_gram12_run0_eq

private def box29424_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram12_run0 0 0 2 4 (-139240354903860) false).map Grid.toRows)
private def box29424_6_gram12_left : Option (Grid 12) := box29424_6_gram12_leftRows.map Grid.ofRows
private theorem box29424_6_gram12_left_eq : splitChild? row29424Orientation.signs box29424_6_gram12_run0 0 0 2 4 (-139240354903860) false = box29424_6_gram12_left := by decide +kernel

private def box29424_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram12_run0 0 0 2 4 (-139240354903860) true).map Grid.toRows)
private def box29424_6_gram12_right : Option (Grid 12) := box29424_6_gram12_rightRows.map Grid.ofRows
private theorem box29424_6_gram12_right_eq : splitChild? row29424Orientation.signs box29424_6_gram12_run0 0 0 2 4 (-139240354903860) true = box29424_6_gram12_right := by decide +kernel

private def box29424_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram12_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_6_gram13_run0 : Option (Grid 12) := box29424_6_gram13_run0Rows.map Grid.ofRows
private theorem box29424_6_gram13_run0_eq : (box29424_6_gram12_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_6_gram13_run0 := by decide +kernel

private theorem box29424_6_gram13_run : box29424_6_gram12_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_6_gram13_run0 :=
  box29424_6_gram13_run0_eq

def box29424_6_gram13 : Tree 12 := .close 1 0x4120
private theorem box29424_6_gram13_checked : box29424_6_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram13_run (by decide +kernel)

private def box29424_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram12_right.bind (run row29424Orientation.signs 7 0x7082847287408472876484727642))).map Grid.toRows)
private def box29424_6_gram14_run0 : Option (Grid 12) := box29424_6_gram14_run0Rows.map Grid.ofRows
private theorem box29424_6_gram14_run0_eq : (box29424_6_gram12_right.bind (run row29424Orientation.signs 7 0x7082847287408472876484727642)) = box29424_6_gram14_run0 := by decide +kernel

private theorem box29424_6_gram14_run : box29424_6_gram12_right.bind (run row29424Orientation.signs 7 0x7082847287408472876484727642) = box29424_6_gram14_run0 :=
  box29424_6_gram14_run0_eq

private def box29424_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram14_run0 0 0 0 8 (141173838831653) false).map Grid.toRows)
private def box29424_6_gram14_left : Option (Grid 12) := box29424_6_gram14_leftRows.map Grid.ofRows
private theorem box29424_6_gram14_left_eq : splitChild? row29424Orientation.signs box29424_6_gram14_run0 0 0 0 8 (141173838831653) false = box29424_6_gram14_left := by decide +kernel

private def box29424_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram14_run0 0 0 0 8 (141173838831653) true).map Grid.toRows)
private def box29424_6_gram14_right : Option (Grid 12) := box29424_6_gram14_rightRows.map Grid.ofRows
private theorem box29424_6_gram14_right_eq : splitChild? row29424Orientation.signs box29424_6_gram14_run0 0 0 0 8 (141173838831653) true = box29424_6_gram14_right := by decide +kernel

private def box29424_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram14_left.bind (run row29424Orientation.signs 27 0xa084a470a471a098a186a684617421749043a682a0827082867276219480847087407140a28790837082328087408340814081308420))).map Grid.toRows)
private def box29424_6_gram15_run0 : Option (Grid 12) := box29424_6_gram15_run0Rows.map Grid.ofRows
private theorem box29424_6_gram15_run0_eq : (box29424_6_gram14_left.bind (run row29424Orientation.signs 27 0xa084a470a471a098a186a684617421749043a682a0827082867276219480847087407140a28790837082328087408340814081308420)) = box29424_6_gram15_run0 := by decide +kernel

private theorem box29424_6_gram15_run : box29424_6_gram14_left.bind (run row29424Orientation.signs 27 0xa084a470a471a098a186a684617421749043a682a0827082867276219480847087407140a28790837082328087408340814081308420) = box29424_6_gram15_run0 :=
  box29424_6_gram15_run0_eq

private def box29424_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram15_run0 0 0 2 4 (-120663147192119) false).map Grid.toRows)
private def box29424_6_gram15_left : Option (Grid 12) := box29424_6_gram15_leftRows.map Grid.ofRows
private theorem box29424_6_gram15_left_eq : splitChild? row29424Orientation.signs box29424_6_gram15_run0 0 0 2 4 (-120663147192119) false = box29424_6_gram15_left := by decide +kernel

private def box29424_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram15_run0 0 0 2 4 (-120663147192119) true).map Grid.toRows)
private def box29424_6_gram15_right : Option (Grid 12) := box29424_6_gram15_rightRows.map Grid.ofRows
private theorem box29424_6_gram15_right_eq : splitChild? row29424Orientation.signs box29424_6_gram15_run0 0 0 2 4 (-120663147192119) true = box29424_6_gram15_right := by decide +kernel

private def box29424_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram15_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3b192a372913292815471b261a37032707340814071405210a287a087b1656584a3846174217487645073768270828672847271627642804291329281862184708740324081408420))).map Grid.toRows)
private def box29424_6_gram16_run0 : Option (Grid 12) := box29424_6_gram16_run0Rows.map Grid.ofRows
private theorem box29424_6_gram16_run0_eq : (box29424_6_gram15_left.bind (run row29424Orientation.signs 32 0x21b55284217452a3b192a372913292815471b261a37032707340814071405210a287a087b1656584a3846174217487645073768270828672847271627642804291329281862184708740324081408420)) = box29424_6_gram16_run0 := by decide +kernel

private def box29424_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram16_run0.bind (run row29424Orientation.signs 8 0x21b55284217452a3b192a37291329281))).map Grid.toRows)
private def box29424_6_gram16_run32 : Option (Grid 12) := box29424_6_gram16_run32Rows.map Grid.ofRows
private theorem box29424_6_gram16_run32_eq : (box29424_6_gram16_run0.bind (run row29424Orientation.signs 8 0x21b55284217452a3b192a37291329281)) = box29424_6_gram16_run32 := by decide +kernel

private theorem box29424_6_gram16_run : box29424_6_gram15_left.bind (run row29424Orientation.signs 40 0x21b55284217452a3b192a372913292815471b261a37032707340814071405210a287a087b1656584a3846174217487645073768270828672847271627642804291329281862184708740324081408420) = box29424_6_gram16_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0x21b55284217452a3b192a372913292815471b261a37032707340814071405210a287a087b1656584a3846174217487645073768270828672847271627642804291329281862184708740324081408420 box29424_6_gram16_run0_eq (box29424_6_gram16_run32_eq)

def box29424_6_gram16 : Tree 12 := .close 40 0x21b55284217452a3b192a372913292815471b261a37032707340814071405210a287a087b1656584a3846174217487645073768270828672847271627642804291329281862184708740324081408420
private theorem box29424_6_gram16_checked : box29424_6_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram16_run (by decide +kernel)

private def box29424_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram15_right.bind (run row29424Orientation.signs 32 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740714021303210b396a08470829132968192817541962186216321a470874081408120a084a6746174708286728472b7628742764291329281b261a47032402140))).map Grid.toRows)
private def box29424_6_gram17_run0 : Option (Grid 12) := box29424_6_gram17_run0Rows.map Grid.ofRows
private theorem box29424_6_gram17_run0_eq : (box29424_6_gram15_right.bind (run row29424Orientation.signs 32 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740714021303210b396a08470829132968192817541962186216321a470874081408120a084a6746174708286728472b7628742764291329281b261a47032402140)) = box29424_6_gram17_run0 := by decide +kernel

private def box29424_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram17_run0.bind (run row29424Orientation.signs 32 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740))).map Grid.toRows)
private def box29424_6_gram17_run32 : Option (Grid 12) := box29424_6_gram17_run32Rows.map Grid.ofRows
private theorem box29424_6_gram17_run32_eq : (box29424_6_gram17_run0.bind (run row29424Orientation.signs 32 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740)) = box29424_6_gram17_run32 := by decide +kernel

private def box29424_6_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram17_run32.bind (run row29424Orientation.signs 32 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140))).map Grid.toRows)
private def box29424_6_gram17_run64 : Option (Grid 12) := box29424_6_gram17_run64Rows.map Grid.ofRows
private theorem box29424_6_gram17_run64_eq : (box29424_6_gram17_run32.bind (run row29424Orientation.signs 32 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140)) = box29424_6_gram17_run64 := by decide +kernel

private def box29424_6_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram17_run64.bind (run row29424Orientation.signs 31 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043))).map Grid.toRows)
private def box29424_6_gram17_run96 : Option (Grid 12) := box29424_6_gram17_run96Rows.map Grid.ofRows
private theorem box29424_6_gram17_run96_eq : (box29424_6_gram17_run64.bind (run row29424Orientation.signs 31 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043)) = box29424_6_gram17_run96 := by decide +kernel

private theorem box29424_6_gram17_run : box29424_6_gram15_right.bind (run row29424Orientation.signs 127 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740714021303210b396a08470829132968192817541962186216321a470874081408120a084a6746174708286728472b7628742764291329281b261a47032402140) = box29424_6_gram17_run96 :=
  run_from_eq row29424Orientation.signs 32 95 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740714021303210b396a08470829132968192817541962186216321a470874081408120a084a6746174708286728472b7628742764291329281b261a47032402140 box29424_6_gram17_run0_eq (run_from_eq row29424Orientation.signs 32 63 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740 box29424_6_gram17_run32_eq (run_from_eq row29424Orientation.signs 32 31 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140 box29424_6_gram17_run64_eq (box29424_6_gram17_run96_eq)))

private def box29424_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram17_run96 0 0 0 8 (130307156222421) false).map Grid.toRows)
private def box29424_6_gram17_left : Option (Grid 12) := box29424_6_gram17_leftRows.map Grid.ofRows
private theorem box29424_6_gram17_left_eq : splitChild? row29424Orientation.signs box29424_6_gram17_run96 0 0 0 8 (130307156222421) false = box29424_6_gram17_left := by decide +kernel

private def box29424_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram17_run96 0 0 0 8 (130307156222421) true).map Grid.toRows)
private def box29424_6_gram17_right : Option (Grid 12) := box29424_6_gram17_rightRows.map Grid.ofRows
private theorem box29424_6_gram17_right_eq : splitChild? row29424Orientation.signs box29424_6_gram17_run96 0 0 0 8 (130307156222421) true = box29424_6_gram17_right := by decide +kernel

private def box29424_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram17_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73ba63b763913296819281a3719621a37073407140a398b397a186a684a084b7637082973291329281a971a05186219780a470874083408140842083208120))).map Grid.toRows)
private def box29424_6_gram18_run0 : Option (Grid 12) := box29424_6_gram18_run0Rows.map Grid.ofRows
private theorem box29424_6_gram18_run0_eq : (box29424_6_gram17_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73ba63b763913296819281a3719621a37073407140a398b397a186a684a084b7637082973291329281a971a05186219780a470874083408140842083208120)) = box29424_6_gram18_run0 := by decide +kernel

private def box29424_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram18_run0.bind (run row29424Orientation.signs 3 0x91b6b1a56174))).map Grid.toRows)
private def box29424_6_gram18_run32 : Option (Grid 12) := box29424_6_gram18_run32Rows.map Grid.ofRows
private theorem box29424_6_gram18_run32_eq : (box29424_6_gram18_run0.bind (run row29424Orientation.signs 3 0x91b6b1a56174)) = box29424_6_gram18_run32 := by decide +kernel

private theorem box29424_6_gram18_run : box29424_6_gram17_left.bind (run row29424Orientation.signs 35 0x91b6b1a56174ba73ba63b763913296819281a3719621a37073407140a398b397a186a684a084b7637082973291329281a971a05186219780a470874083408140842083208120) = box29424_6_gram18_run32 :=
  run_from_eq row29424Orientation.signs 32 3 0x91b6b1a56174ba73ba63b763913296819281a3719621a37073407140a398b397a186a684a084b7637082973291329281a971a05186219780a470874083408140842083208120 box29424_6_gram18_run0_eq (box29424_6_gram18_run32_eq)

def box29424_6_gram18 : Tree 12 := .close 35 0x91b6b1a56174ba73ba63b763913296819281a3719621a37073407140a398b397a186a684a084b7637082973291329281a971a05186219780a470874083408140842083208120
private theorem box29424_6_gram18_checked : box29424_6_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram18_run (by decide +kernel)

private def box29424_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram17_right.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a5a174ba73ba63b763b392913296819281b26196216321a670a470a3707340a398b196b165a084617460749621a970a4707140a098b396a08470829132968192819780a470874081408320))).map Grid.toRows)
private def box29424_6_gram19_run0 : Option (Grid 12) := box29424_6_gram19_run0Rows.map Grid.ofRows
private theorem box29424_6_gram19_run0_eq : (box29424_6_gram17_right.bind (run row29424Orientation.signs 32 0xb291b261923191b6b196b1a5a174ba73ba63b763b392913296819281b26196216321a670a470a3707340a398b196b165a084617460749621a970a4707140a098b396a08470829132968192819780a470874081408320)) = box29424_6_gram19_run0 := by decide +kernel

private def box29424_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram19_run0.bind (run row29424Orientation.signs 11 0xb291b261923191b6b196b1a5a174ba73ba63b763b392))).map Grid.toRows)
private def box29424_6_gram19_run32 : Option (Grid 12) := box29424_6_gram19_run32Rows.map Grid.ofRows
private theorem box29424_6_gram19_run32_eq : (box29424_6_gram19_run0.bind (run row29424Orientation.signs 11 0xb291b261923191b6b196b1a5a174ba73ba63b763b392)) = box29424_6_gram19_run32 := by decide +kernel

private theorem box29424_6_gram19_run : box29424_6_gram17_right.bind (run row29424Orientation.signs 43 0xb291b261923191b6b196b1a5a174ba73ba63b763b392913296819281b26196216321a670a470a3707340a398b196b165a084617460749621a970a4707140a098b396a08470829132968192819780a470874081408320) = box29424_6_gram19_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0xb291b261923191b6b196b1a5a174ba73ba63b763b392913296819281b26196216321a670a470a3707340a398b196b165a084617460749621a970a4707140a098b396a08470829132968192819780a470874081408320 box29424_6_gram19_run0_eq (box29424_6_gram19_run32_eq)

def box29424_6_gram19 : Tree 12 := .close 43 0xb291b261923191b6b196b1a5a174ba73ba63b763b392913296819281b26196216321a670a470a3707340a398b196b165a084617460749621a970a4707140a098b396a08470829132968192819780a470874081408320
private theorem box29424_6_gram19_checked : box29424_6_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram19_run (by decide +kernel)

def box29424_6_gram17 : Tree 12 := .split 127 0xb397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b763a051a470b397a18650a4a684a084b7639043a05194219780a470a18650a4a684a084a051a4708120a18650a4a684a084708297329132a051a47087407340a18650a4a684a08461745471a0519780a4707140213081203210a18650a4a684a0846174904370825471a051862194216321a47087407140213081203210a18650a4a6846584a0846174708292815471a4708740714021303210b396a08470829132968192817541962186216321a470874081408120a084a6746174708286728472b7628742764291329281b261a47032402140 0 8 (130307156222421) box29424_6_gram18 box29424_6_gram19
private theorem box29424_6_gram17_checked : box29424_6_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram17_run box29424_6_gram17_left_eq box29424_6_gram17_right_eq box29424_6_gram18_checked box29424_6_gram19_checked

def box29424_6_gram15 : Tree 12 := .split 27 0xa084a470a471a098a186a684617421749043a682a0827082867276219480847087407140a28790837082328087408340814081308420 2 4 (-120663147192119) box29424_6_gram16 box29424_6_gram17
private theorem box29424_6_gram15_checked : box29424_6_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram15_run box29424_6_gram15_left_eq box29424_6_gram15_right_eq box29424_6_gram16_checked box29424_6_gram17_checked

private def box29424_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram14_right.bind (run row29424Orientation.signs 12 0x526161742174547175419731762132707340714070828130))).map Grid.toRows)
private def box29424_6_gram20_run0 : Option (Grid 12) := box29424_6_gram20_run0Rows.map Grid.ofRows
private theorem box29424_6_gram20_run0_eq : (box29424_6_gram14_right.bind (run row29424Orientation.signs 12 0x526161742174547175419731762132707340714070828130)) = box29424_6_gram20_run0 := by decide +kernel

private theorem box29424_6_gram20_run : box29424_6_gram14_right.bind (run row29424Orientation.signs 12 0x526161742174547175419731762132707340714070828130) = box29424_6_gram20_run0 :=
  box29424_6_gram20_run0_eq

private def box29424_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram20_run0 0 0 2 4 (-120663147192119) false).map Grid.toRows)
private def box29424_6_gram20_left : Option (Grid 12) := box29424_6_gram20_leftRows.map Grid.ofRows
private theorem box29424_6_gram20_left_eq : splitChild? row29424Orientation.signs box29424_6_gram20_run0 0 0 2 4 (-120663147192119) false = box29424_6_gram20_left := by decide +kernel

private def box29424_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram20_run0 0 0 2 4 (-120663147192119) true).map Grid.toRows)
private def box29424_6_gram20_right : Option (Grid 12) := box29424_6_gram20_rightRows.map Grid.ofRows
private theorem box29424_6_gram20_right_eq : splitChild? row29424Orientation.signs box29424_6_gram20_run0 0 0 2 4 (-120663147192119) true = box29424_6_gram20_right := by decide +kernel

private def box29424_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram20_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a184b8919681b8619621a470a098a087b496b196b165a07291329032968165819481928194218140a287617421748672847271628742764291329281324081408420))).map Grid.toRows)
private def box29424_6_gram21_run0 : Option (Grid 12) := box29424_6_gram21_run0Rows.map Grid.ofRows
private theorem box29424_6_gram21_run0_eq : (box29424_6_gram20_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a184b8919681b8619621a470a098a087b496b196b165a07291329032968165819481928194218140a287617421748672847271628742764291329281324081408420)) = box29424_6_gram21_run0 := by decide +kernel

private def box29424_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram21_run0.bind (run row29424Orientation.signs 4 0x91b6b1a5ba84a184))).map Grid.toRows)
private def box29424_6_gram21_run32 : Option (Grid 12) := box29424_6_gram21_run32Rows.map Grid.ofRows
private theorem box29424_6_gram21_run32_eq : (box29424_6_gram21_run0.bind (run row29424Orientation.signs 4 0x91b6b1a5ba84a184)) = box29424_6_gram21_run32 := by decide +kernel

private theorem box29424_6_gram21_run : box29424_6_gram20_left.bind (run row29424Orientation.signs 36 0x91b6b1a5ba84a184b8919681b8619621a470a098a087b496b196b165a07291329032968165819481928194218140a287617421748672847271628742764291329281324081408420) = box29424_6_gram21_run32 :=
  run_from_eq row29424Orientation.signs 32 4 0x91b6b1a5ba84a184b8919681b8619621a470a098a087b496b196b165a07291329032968165819481928194218140a287617421748672847271628742764291329281324081408420 box29424_6_gram21_run0_eq (box29424_6_gram21_run32_eq)

def box29424_6_gram21 : Tree 12 := .close 36 0x91b6b1a5ba84a184b8919681b8619621a470a098a087b496b196b165a07291329032968165819481928194218140a287617421748672847271628742764291329281324081408420
private theorem box29424_6_gram21_checked : box29424_6_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram21_run (by decide +kernel)

private def box29424_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram20_right.bind (run row29424Orientation.signs 32 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b261952121308120321065b9b396a186a684b192913296819281b2619621862195216321213081203210b1656584a6746174764291329281523187403240814021408420))).map Grid.toRows)
private def box29424_6_gram22_run0 : Option (Grid 12) := box29424_6_gram22_run0Rows.map Grid.ofRows
private theorem box29424_6_gram22_run0_eq : (box29424_6_gram20_right.bind (run row29424Orientation.signs 32 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b261952121308120321065b9b396a186a684b192913296819281b2619621862195216321213081203210b1656584a6746174764291329281523187403240814021408420)) = box29424_6_gram22_run0 := by decide +kernel

private def box29424_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram22_run0.bind (run row29424Orientation.signs 32 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b2619521))).map Grid.toRows)
private def box29424_6_gram22_run32 : Option (Grid 12) := box29424_6_gram22_run32Rows.map Grid.ofRows
private theorem box29424_6_gram22_run32_eq : (box29424_6_gram22_run0.bind (run row29424Orientation.signs 32 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b2619521)) = box29424_6_gram22_run32 := by decide +kernel

private def box29424_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram22_run32.bind (run row29424Orientation.signs 32 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061))).map Grid.toRows)
private def box29424_6_gram22_run64 : Option (Grid 12) := box29424_6_gram22_run64Rows.map Grid.ofRows
private theorem box29424_6_gram22_run64_eq : (box29424_6_gram22_run32.bind (run row29424Orientation.signs 32 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061)) = box29424_6_gram22_run64 := by decide +kernel

private def box29424_6_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram22_run64.bind (run row29424Orientation.signs 2 0x61a5a185))).map Grid.toRows)
private def box29424_6_gram22_run96 : Option (Grid 12) := box29424_6_gram22_run96Rows.map Grid.ofRows
private theorem box29424_6_gram22_run96_eq : (box29424_6_gram22_run64.bind (run row29424Orientation.signs 2 0x61a5a185)) = box29424_6_gram22_run96 := by decide +kernel

private theorem box29424_6_gram22_run : box29424_6_gram20_right.bind (run row29424Orientation.signs 98 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b261952121308120321065b9b396a186a684b192913296819281b2619621862195216321213081203210b1656584a6746174764291329281523187403240814021408420) = box29424_6_gram22_run96 :=
  run_from_eq row29424Orientation.signs 32 66 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b261952121308120321065b9b396a186a684b192913296819281b2619621862195216321213081203210b1656584a6746174764291329281523187403240814021408420 box29424_6_gram22_run0_eq (run_from_eq row29424Orientation.signs 32 34 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b2619521 box29424_6_gram22_run32_eq (run_from_eq row29424Orientation.signs 32 2 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061 box29424_6_gram22_run64_eq (box29424_6_gram22_run96_eq)))

def box29424_6_gram22 : Tree 12 := .close 98 0x61a5a185a16585a4a68465b3b3929281547185615361b261a65186215421a670a47075a885a7a186b165a674a05465b35073b392b1929132928185617561b26152615061a65163216021a470213081203210a098b16575b365b3b7639043b392b19291329281a971b261942165b9a186b165a674b192b762973291329281a471b261952121308120321065b9b396a186a684b192913296819281b2619621862195216321213081203210b1656584a6746174764291329281523187403240814021408420
private theorem box29424_6_gram22_checked : box29424_6_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram22_run (by decide +kernel)

def box29424_6_gram20 : Tree 12 := .split 12 0x526161742174547175419731762132707340714070828130 2 4 (-120663147192119) box29424_6_gram21 box29424_6_gram22
private theorem box29424_6_gram20_checked : box29424_6_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram20_run box29424_6_gram20_left_eq box29424_6_gram20_right_eq box29424_6_gram21_checked box29424_6_gram22_checked

def box29424_6_gram14 : Tree 12 := .split 7 0x7082847287408472876484727642 0 8 (141173838831653) box29424_6_gram15 box29424_6_gram20
private theorem box29424_6_gram14_checked : box29424_6_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram14_run box29424_6_gram14_left_eq box29424_6_gram14_right_eq box29424_6_gram15_checked box29424_6_gram20_checked

def box29424_6_gram12 : Tree 12 := .split 1 0x8420 2 4 (-139240354903860) box29424_6_gram13 box29424_6_gram14
theorem box29424_6_gram12_checked : box29424_6_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram12_run box29424_6_gram12_left_eq box29424_6_gram12_right_eq box29424_6_gram13_checked box29424_6_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
