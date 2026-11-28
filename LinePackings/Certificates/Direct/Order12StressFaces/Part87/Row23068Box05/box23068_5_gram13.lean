module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box05.Bounds

/-! # Gram checks for row 23068 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram3_right.bind (run row23068Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box23068_5_gram13_run0 : Option (Grid 12) := box23068_5_gram13_run0Rows.map Grid.ofRows
private theorem box23068_5_gram13_run0_eq : (box23068_5_gram3_right.bind (run row23068Orientation.signs 1 0x85b1)) = box23068_5_gram13_run0 := by decide +kernel

private theorem box23068_5_gram13_run : box23068_5_gram3_right.bind (run row23068Orientation.signs 1 0x85b1) = box23068_5_gram13_run0 :=
  box23068_5_gram13_run0_eq

private def box23068_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram13_run0 0 0 0 5 (184471778013021) false).map Grid.toRows)
private def box23068_5_gram13_left : Option (Grid 12) := box23068_5_gram13_leftRows.map Grid.ofRows
private theorem box23068_5_gram13_left_eq : splitChild? row23068Orientation.signs box23068_5_gram13_run0 0 0 0 5 (184471778013021) false = box23068_5_gram13_left := by decide +kernel

private def box23068_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram13_run0 0 0 0 5 (184471778013021) true).map Grid.toRows)
private def box23068_5_gram13_right : Option (Grid 12) := box23068_5_gram13_rightRows.map Grid.ofRows
private theorem box23068_5_gram13_right_eq : splitChild? row23068Orientation.signs box23068_5_gram13_run0 0 0 0 5 (184471778013021) true = box23068_5_gram13_right := by decide +kernel

private def box23068_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram13_left.bind (run row23068Orientation.signs 20 0x703221303210215321303210215321303210213032106570b4602130321061b5b051805121505310))).map Grid.toRows)
private def box23068_5_gram14_run0 : Option (Grid 12) := box23068_5_gram14_run0Rows.map Grid.ofRows
private theorem box23068_5_gram14_run0_eq : (box23068_5_gram13_left.bind (run row23068Orientation.signs 20 0x703221303210215321303210215321303210213032106570b4602130321061b5b051805121505310)) = box23068_5_gram14_run0 := by decide +kernel

private theorem box23068_5_gram14_run : box23068_5_gram13_left.bind (run row23068Orientation.signs 20 0x703221303210215321303210215321303210213032106570b4602130321061b5b051805121505310) = box23068_5_gram14_run0 :=
  box23068_5_gram14_run0_eq

private def box23068_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram14_run0 0 0 1 11 (65230812919983) false).map Grid.toRows)
private def box23068_5_gram14_left : Option (Grid 12) := box23068_5_gram14_leftRows.map Grid.ofRows
private theorem box23068_5_gram14_left_eq : splitChild? row23068Orientation.signs box23068_5_gram14_run0 0 0 1 11 (65230812919983) false = box23068_5_gram14_left := by decide +kernel

private def box23068_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram14_run0 0 0 1 11 (65230812919983) true).map Grid.toRows)
private def box23068_5_gram14_right : Option (Grid 12) := box23068_5_gram14_rightRows.map Grid.ofRows
private theorem box23068_5_gram14_right_eq : splitChild? row23068Orientation.signs box23068_5_gram14_run0 0 0 1 11 (65230812919983) true = box23068_5_gram14_right := by decide +kernel

private def box23068_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram14_left.bind (run row23068Orientation.signs 32 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640719470944051b76254b165b091b061b0b490b96074607640843060527632b751b351405165b0b3108753805363527532713285b154b180b1b251b05121303210))).map Grid.toRows)
private def box23068_5_gram15_run0 : Option (Grid 12) := box23068_5_gram15_run0Rows.map Grid.ofRows
private theorem box23068_5_gram15_run0_eq : (box23068_5_gram14_left.bind (run row23068Orientation.signs 32 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640719470944051b76254b165b091b061b0b490b96074607640843060527632b751b351405165b0b3108753805363527532713285b154b180b1b251b05121303210)) = box23068_5_gram15_run0 := by decide +kernel

private def box23068_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram15_run0.bind (run row23068Orientation.signs 31 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640))).map Grid.toRows)
private def box23068_5_gram15_run32 : Option (Grid 12) := box23068_5_gram15_run32Rows.map Grid.ofRows
private theorem box23068_5_gram15_run32_eq : (box23068_5_gram15_run0.bind (run row23068Orientation.signs 31 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640)) = box23068_5_gram15_run32 := by decide +kernel

private theorem box23068_5_gram15_run : box23068_5_gram14_left.bind (run row23068Orientation.signs 63 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640719470944051b76254b165b091b061b0b490b96074607640843060527632b751b351405165b0b3108753805363527532713285b154b180b1b251b05121303210) = box23068_5_gram15_run32 :=
  run_from_eq row23068Orientation.signs 32 31 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640719470944051b76254b165b091b061b0b490b96074607640843060527632b751b351405165b0b3108753805363527532713285b154b180b1b251b05121303210 box23068_5_gram15_run0_eq (box23068_5_gram15_run32_eq)

private def box23068_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram15_run32 0 0 0 5 (173705417729477) false).map Grid.toRows)
private def box23068_5_gram15_left : Option (Grid 12) := box23068_5_gram15_leftRows.map Grid.ofRows
private theorem box23068_5_gram15_left_eq : splitChild? row23068Orientation.signs box23068_5_gram15_run32 0 0 0 5 (173705417729477) false = box23068_5_gram15_left := by decide +kernel

private def box23068_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram15_run32 0 0 0 5 (173705417729477) true).map Grid.toRows)
private def box23068_5_gram15_right : Option (Grid 12) := box23068_5_gram15_rightRows.map Grid.ofRows
private theorem box23068_5_gram15_right_eq : splitChild? row23068Orientation.signs box23068_5_gram15_run32 0 0 0 5 (173705417729477) true = box23068_5_gram15_right := by decide +kernel

private def box23068_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram15_left.bind (run row23068Orientation.signs 32 0x71a4a164a672a1327132a6b1ba81ba71b75161b021303210a3b87194a164a683a273a672635260527532713286b1ba71b75165b061b064907460764021303210a3b8a27360527532b351b051405165b0325021505310))).map Grid.toRows)
private def box23068_5_gram16_run0 : Option (Grid 12) := box23068_5_gram16_run0Rows.map Grid.ofRows
private theorem box23068_5_gram16_run0_eq : (box23068_5_gram15_left.bind (run row23068Orientation.signs 32 0x71a4a164a672a1327132a6b1ba81ba71b75161b021303210a3b87194a164a683a273a672635260527532713286b1ba71b75165b061b064907460764021303210a3b8a27360527532b351b051405165b0325021505310)) = box23068_5_gram16_run0 := by decide +kernel

private def box23068_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram16_run0.bind (run row23068Orientation.signs 11 0x71a4a164a672a1327132a6b1ba81ba71b75161b02130))).map Grid.toRows)
private def box23068_5_gram16_run32 : Option (Grid 12) := box23068_5_gram16_run32Rows.map Grid.ofRows
private theorem box23068_5_gram16_run32_eq : (box23068_5_gram16_run0.bind (run row23068Orientation.signs 11 0x71a4a164a672a1327132a6b1ba81ba71b75161b02130)) = box23068_5_gram16_run32 := by decide +kernel

private theorem box23068_5_gram16_run : box23068_5_gram15_left.bind (run row23068Orientation.signs 43 0x71a4a164a672a1327132a6b1ba81ba71b75161b021303210a3b87194a164a683a273a672635260527532713286b1ba71b75165b061b064907460764021303210a3b8a27360527532b351b051405165b0325021505310) = box23068_5_gram16_run32 :=
  run_from_eq row23068Orientation.signs 32 11 0x71a4a164a672a1327132a6b1ba81ba71b75161b021303210a3b87194a164a683a273a672635260527532713286b1ba71b75165b061b064907460764021303210a3b8a27360527532b351b051405165b0325021505310 box23068_5_gram16_run0_eq (box23068_5_gram16_run32_eq)

def box23068_5_gram16 : Tree 12 := .close 43 0x71a4a164a672a1327132a6b1ba81ba71b75161b021303210a3b87194a164a683a273a672635260527532713286b1ba71b75165b061b064907460764021303210a3b8a27360527532b351b051405165b0325021505310
private theorem box23068_5_gram16_checked : box23068_5_gram16.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram16_run (by decide +kernel)

private def box23068_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram15_right.bind (run row23068Orientation.signs 32 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a2736352605275327132703286b1ba718461b751953165b091b061b06490b9607460764084303210a3b880536052753271327032b351b05165b03250215095305310))).map Grid.toRows)
private def box23068_5_gram17_run0 : Option (Grid 12) := box23068_5_gram17_run0Rows.map Grid.ofRows
private theorem box23068_5_gram17_run0_eq : (box23068_5_gram15_right.bind (run row23068Orientation.signs 32 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a2736352605275327132703286b1ba718461b751953165b091b061b06490b9607460764084303210a3b880536052753271327032b351b05165b03250215095305310)) = box23068_5_gram17_run0 := by decide +kernel

private def box23068_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram17_run0.bind (run row23068Orientation.signs 20 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a273))).map Grid.toRows)
private def box23068_5_gram17_run32 : Option (Grid 12) := box23068_5_gram17_run32Rows.map Grid.ofRows
private theorem box23068_5_gram17_run32_eq : (box23068_5_gram17_run0.bind (run row23068Orientation.signs 20 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a273)) = box23068_5_gram17_run32 := by decide +kernel

private theorem box23068_5_gram17_run : box23068_5_gram15_right.bind (run row23068Orientation.signs 52 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a2736352605275327132703286b1ba718461b751953165b091b061b06490b9607460764084303210a3b880536052753271327032b351b05165b03250215095305310) = box23068_5_gram17_run32 :=
  run_from_eq row23068Orientation.signs 32 20 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a2736352605275327132703286b1ba718461b751953165b091b061b06490b9607460764084303210a3b880536052753271327032b351b05165b03250215095305310 box23068_5_gram17_run0_eq (box23068_5_gram17_run32_eq)

def box23068_5_gram17 : Tree 12 := .close 52 0xba81ba41b460a1b881a4a184a132ba71846161b0b790b4906490b960a3b8b7957194a1846193a2736352605275327132703286b1ba718461b751953165b091b061b06490b9607460764084303210a3b880536052753271327032b351b05165b03250215095305310
private theorem box23068_5_gram17_checked : box23068_5_gram17.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram17_run (by decide +kernel)

def box23068_5_gram15 : Tree 12 := .split 63 0xb78187a3a3b8ba71b7517194b781a18487a384b1b460746076408430a3b8ba71b7516490439071947094a1844051605286b184b154b1b781b46074607640719470944051b76254b165b091b061b0b490b96074607640843060527632b751b351405165b0b3108753805363527532713285b154b180b1b251b05121303210 0 5 (173705417729477) box23068_5_gram16 box23068_5_gram17
private theorem box23068_5_gram15_checked : box23068_5_gram15.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram15_run box23068_5_gram15_left_eq box23068_5_gram15_right_eq box23068_5_gram16_checked box23068_5_gram17_checked

private def box23068_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram14_right.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b4607460764065106052763254b1405165b061b0b4906490b960b46074606352605254b1b35165b0b490b960b460b310875380537532713285b1ba81b05121303210))).map Grid.toRows)
private def box23068_5_gram18_run0 : Option (Grid 12) := box23068_5_gram18_run0Rows.map Grid.ofRows
private theorem box23068_5_gram18_run0_eq : (box23068_5_gram14_right.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b4607460764065106052763254b1405165b061b0b4906490b960b46074606352605254b1b35165b0b490b960b460b310875380537532713285b1ba81b05121303210)) = box23068_5_gram18_run0 := by decide +kernel

private def box23068_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram18_run0.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b460))).map Grid.toRows)
private def box23068_5_gram18_run32 : Option (Grid 12) := box23068_5_gram18_run32Rows.map Grid.ofRows
private theorem box23068_5_gram18_run32_eq : (box23068_5_gram18_run0.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b460)) = box23068_5_gram18_run32 := by decide +kernel

private def box23068_5_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram18_run32.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430))).map Grid.toRows)
private def box23068_5_gram18_run64 : Option (Grid 12) := box23068_5_gram18_run64Rows.map Grid.ofRows
private theorem box23068_5_gram18_run64_eq : (box23068_5_gram18_run32.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430)) = box23068_5_gram18_run64 := by decide +kernel

private def box23068_5_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram18_run64.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b1))).map Grid.toRows)
private def box23068_5_gram18_run96 : Option (Grid 12) := box23068_5_gram18_run96Rows.map Grid.ofRows
private theorem box23068_5_gram18_run96_eq : (box23068_5_gram18_run64.bind (run row23068Orientation.signs 32 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b1)) = box23068_5_gram18_run96 := by decide +kernel

private def box23068_5_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram18_run96.bind (run row23068Orientation.signs 13 0x71947094a18487a3605284b154b1b781405164904390b4607460))).map Grid.toRows)
private def box23068_5_gram18_run128 : Option (Grid 12) := box23068_5_gram18_run128Rows.map Grid.ofRows
private theorem box23068_5_gram18_run128_eq : (box23068_5_gram18_run96.bind (run row23068Orientation.signs 13 0x71947094a18487a3605284b154b1b781405164904390b4607460)) = box23068_5_gram18_run128 := by decide +kernel

private theorem box23068_5_gram18_run : box23068_5_gram14_right.bind (run row23068Orientation.signs 141 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b4607460764065106052763254b1405165b061b0b4906490b960b46074606352605254b1b35165b0b490b960b460b310875380537532713285b1ba81b05121303210) = box23068_5_gram18_run128 :=
  run_from_eq row23068Orientation.signs 32 109 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b4607460764065106052763254b1405165b061b0b4906490b960b46074606352605254b1b35165b0b490b960b460b310875380537532713285b1ba81b05121303210 box23068_5_gram18_run0_eq (run_from_eq row23068Orientation.signs 32 77 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b460 box23068_5_gram18_run32_eq (run_from_eq row23068Orientation.signs 32 45 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430 box23068_5_gram18_run64_eq (run_from_eq row23068Orientation.signs 32 13 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b1 box23068_5_gram18_run96_eq (box23068_5_gram18_run128_eq))))

private def box23068_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram18_run128 0 0 0 5 (173705417729477) false).map Grid.toRows)
private def box23068_5_gram18_left : Option (Grid 12) := box23068_5_gram18_leftRows.map Grid.ofRows
private theorem box23068_5_gram18_left_eq : splitChild? row23068Orientation.signs box23068_5_gram18_run128 0 0 0 5 (173705417729477) false = box23068_5_gram18_left := by decide +kernel

private def box23068_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram18_run128 0 0 0 5 (173705417729477) true).map Grid.toRows)
private def box23068_5_gram18_right : Option (Grid 12) := box23068_5_gram18_rightRows.map Grid.ofRows
private theorem box23068_5_gram18_right_eq : splitChild? row23068Orientation.signs box23068_5_gram18_run128 0 0 0 5 (173705417729477) true = box23068_5_gram18_right := by decide +kernel

private def box23068_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram18_left.bind (run row23068Orientation.signs 32 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753a672635260527532a132713286b1ba71b75161b064907460764021303210a3b8a27365b26052753271327032ba71b751b351b251b05140513250215065105310))).map Grid.toRows)
private def box23068_5_gram19_run0 : Option (Grid 12) := box23068_5_gram19_run0Rows.map Grid.ofRows
private theorem box23068_5_gram19_run0_eq : (box23068_5_gram18_left.bind (run row23068Orientation.signs 32 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753a672635260527532a132713286b1ba71b75161b064907460764021303210a3b8a27365b26052753271327032ba71b751b351b251b05140513250215065105310)) = box23068_5_gram19_run0 := by decide +kernel

private def box23068_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram19_run0.bind (run row23068Orientation.signs 22 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753))).map Grid.toRows)
private def box23068_5_gram19_run32 : Option (Grid 12) := box23068_5_gram19_run32Rows.map Grid.ofRows
private theorem box23068_5_gram19_run32_eq : (box23068_5_gram19_run0.bind (run row23068Orientation.signs 22 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753)) = box23068_5_gram19_run32 := by decide +kernel

private theorem box23068_5_gram19_run : box23068_5_gram18_left.bind (run row23068Orientation.signs 54 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753a672635260527532a132713286b1ba71b75161b064907460764021303210a3b8a27365b26052753271327032ba71b751b351b251b05140513250215065105310) = box23068_5_gram19_run32 :=
  run_from_eq row23068Orientation.signs 32 22 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753a672635260527532a132713286b1ba71b75161b064907460764021303210a3b8a27365b26052753271327032ba71b751b351b251b05140513250215065105310 box23068_5_gram19_run0_eq (box23068_5_gram19_run32_eq)

def box23068_5_gram19 : Tree 12 := .close 54 0x817581a471a4a16487a3a132a6b1ba718461b75161b0649021303210a3b8b7a87194a16487a3a683a2738753a672635260527532a132713286b1ba71b75161b064907460764021303210a3b8a27365b26052753271327032ba71b751b351b251b05140513250215065105310
private theorem box23068_5_gram19_checked : box23068_5_gram19.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram19_run (by decide +kernel)

private def box23068_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram18_right.bind (run row23068Orientation.signs 32 0x7231732171a4a132a3b8a1b4a273ba71b790b490b960b4603210a3b87194a18460527132703284b1b781ba71b751b351b051405165b0b460746032502150764084305310))).map Grid.toRows)
private def box23068_5_gram20_run0 : Option (Grid 12) := box23068_5_gram20_run0Rows.map Grid.ofRows
private theorem box23068_5_gram20_run0_eq : (box23068_5_gram18_right.bind (run row23068Orientation.signs 32 0x7231732171a4a132a3b8a1b4a273ba71b790b490b960b4603210a3b87194a18460527132703284b1b781ba71b751b351b051405165b0b460746032502150764084305310)) = box23068_5_gram20_run0 := by decide +kernel

private def box23068_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram20_run0.bind (run row23068Orientation.signs 2 0x72317321))).map Grid.toRows)
private def box23068_5_gram20_run32 : Option (Grid 12) := box23068_5_gram20_run32Rows.map Grid.ofRows
private theorem box23068_5_gram20_run32_eq : (box23068_5_gram20_run0.bind (run row23068Orientation.signs 2 0x72317321)) = box23068_5_gram20_run32 := by decide +kernel

private theorem box23068_5_gram20_run : box23068_5_gram18_right.bind (run row23068Orientation.signs 34 0x7231732171a4a132a3b8a1b4a273ba71b790b490b960b4603210a3b87194a18460527132703284b1b781ba71b751b351b051405165b0b460746032502150764084305310) = box23068_5_gram20_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0x7231732171a4a132a3b8a1b4a273ba71b790b490b960b4603210a3b87194a18460527132703284b1b781ba71b751b351b051405165b0b460746032502150764084305310 box23068_5_gram20_run0_eq (box23068_5_gram20_run32_eq)

def box23068_5_gram20 : Tree 12 := .close 34 0x7231732171a4a132a3b8a1b4a273ba71b790b490b960b4603210a3b87194a18460527132703284b1b781ba71b751b351b051405165b0b460746032502150764084305310
private theorem box23068_5_gram20_checked : box23068_5_gram20.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram20_run (by decide +kernel)

def box23068_5_gram18 : Tree 12 := .split 141 0x71947094a18487a3605284b154b1b781405164904390b4607460764084306510a3b87194709487a3605254b1ba71405164904390b460746076406510a3b854b1b781ba71b751405161b0b460746071947094a18487a3605284b154b1b781b4607460764084306510a3b87194709487a3ba71b75161b06490439074607640a3b871947094a184ba71b751405184b154b1b781b460746076408430b7a871947094a184605284b1ba71b7514051b49064904390b960b4607460764084306510b79671947094a184605254b1405191b061b0b49064904390b960b4607460764065106052763254b1405165b061b0b4906490b960b46074606352605254b1b35165b0b490b960b460b310875380537532713285b1ba81b05121303210 0 5 (173705417729477) box23068_5_gram19 box23068_5_gram20
private theorem box23068_5_gram18_checked : box23068_5_gram18.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram18_run box23068_5_gram18_left_eq box23068_5_gram18_right_eq box23068_5_gram19_checked box23068_5_gram20_checked

def box23068_5_gram14 : Tree 12 := .split 20 0x703221303210215321303210215321303210213032106570b4602130321061b5b051805121505310 1 11 (65230812919983) box23068_5_gram15 box23068_5_gram18
private theorem box23068_5_gram14_checked : box23068_5_gram14.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram14_run box23068_5_gram14_left_eq box23068_5_gram14_right_eq box23068_5_gram15_checked box23068_5_gram18_checked

private def box23068_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram13_right.bind (run row23068Orientation.signs 8 0x32102153703242103210b05121505310))).map Grid.toRows)
private def box23068_5_gram21_run0 : Option (Grid 12) := box23068_5_gram21_run0Rows.map Grid.ofRows
private theorem box23068_5_gram21_run0_eq : (box23068_5_gram13_right.bind (run row23068Orientation.signs 8 0x32102153703242103210b05121505310)) = box23068_5_gram21_run0 := by decide +kernel

private theorem box23068_5_gram21_run : box23068_5_gram13_right.bind (run row23068Orientation.signs 8 0x32102153703242103210b05121505310) = box23068_5_gram21_run0 :=
  box23068_5_gram21_run0_eq

private def box23068_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram21_run0 0 0 1 11 (65230812919983) false).map Grid.toRows)
private def box23068_5_gram21_left : Option (Grid 12) := box23068_5_gram21_leftRows.map Grid.ofRows
private theorem box23068_5_gram21_left_eq : splitChild? row23068Orientation.signs box23068_5_gram21_run0 0 0 1 11 (65230812919983) false = box23068_5_gram21_left := by decide +kernel

private def box23068_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram21_run0 0 0 1 11 (65230812919983) true).map Grid.toRows)
private def box23068_5_gram21_right : Option (Grid 12) := box23068_5_gram21_rightRows.map Grid.ofRows
private theorem box23068_5_gram21_right_eq : splitChild? row23068Orientation.signs box23068_5_gram21_run0 0 0 1 11 (65230812919983) true = box23068_5_gram21_right := by decide +kernel

private def box23068_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram21_left.bind (run row23068Orientation.signs 14 0x42977460763263b9a18454b14391923191b0b960b460b31085b1b051))).map Grid.toRows)
private def box23068_5_gram22_run0 : Option (Grid 12) := box23068_5_gram22_run0Rows.map Grid.ofRows
private theorem box23068_5_gram22_run0_eq : (box23068_5_gram21_left.bind (run row23068Orientation.signs 14 0x42977460763263b9a18454b14391923191b0b960b460b31085b1b051)) = box23068_5_gram22_run0 := by decide +kernel

private theorem box23068_5_gram22_run : box23068_5_gram21_left.bind (run row23068Orientation.signs 14 0x42977460763263b9a18454b14391923191b0b960b460b31085b1b051) = box23068_5_gram22_run0 :=
  box23068_5_gram22_run0_eq

private def box23068_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram22_run0 0 0 0 5 (195238138296565) false).map Grid.toRows)
private def box23068_5_gram22_left : Option (Grid 12) := box23068_5_gram22_leftRows.map Grid.ofRows
private theorem box23068_5_gram22_left_eq : splitChild? row23068Orientation.signs box23068_5_gram22_run0 0 0 0 5 (195238138296565) false = box23068_5_gram22_left := by decide +kernel

private def box23068_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram22_run0 0 0 0 5 (195238138296565) true).map Grid.toRows)
private def box23068_5_gram22_right : Option (Grid 12) := box23068_5_gram22_rightRows.map Grid.ofRows
private theorem box23068_5_gram22_right_eq : splitChild? row23068Orientation.signs box23068_5_gram22_run0 0 0 0 5 (195238138296565) true = box23068_5_gram22_right := by decide +kernel

private def box23068_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram22_left.bind (run row23068Orientation.signs 30 0xa273a24373214321a3b871944273ba71b751745154317194b7627532743271324351432143b032104297b351b251b051405192314231325021505310))).map Grid.toRows)
private def box23068_5_gram23_run0 : Option (Grid 12) := box23068_5_gram23_run0Rows.map Grid.ofRows
private theorem box23068_5_gram23_run0_eq : (box23068_5_gram22_left.bind (run row23068Orientation.signs 30 0xa273a24373214321a3b871944273ba71b751745154317194b7627532743271324351432143b032104297b351b251b051405192314231325021505310)) = box23068_5_gram23_run0 := by decide +kernel

private theorem box23068_5_gram23_run : box23068_5_gram22_left.bind (run row23068Orientation.signs 30 0xa273a24373214321a3b871944273ba71b751745154317194b7627532743271324351432143b032104297b351b251b051405192314231325021505310) = box23068_5_gram23_run0 :=
  box23068_5_gram23_run0_eq

def box23068_5_gram23 : Tree 12 := .close 30 0xa273a24373214321a3b871944273ba71b751745154317194b7627532743271324351432143b032104297b351b251b051405192314231325021505310
private theorem box23068_5_gram23_checked : box23068_5_gram23.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram23_run (by decide +kernel)

private def box23068_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram22_right.bind (run row23068Orientation.signs 32 0x71a881a787957194a1748753745395437532713298b154b1543173214321b490b9603210719498b342734253215374327132b3514351b051953142313250215095305310))).map Grid.toRows)
private def box23068_5_gram24_run0 : Option (Grid 12) := box23068_5_gram24_run0Rows.map Grid.ofRows
private theorem box23068_5_gram24_run0_eq : (box23068_5_gram22_right.bind (run row23068Orientation.signs 32 0x71a881a787957194a1748753745395437532713298b154b1543173214321b490b9603210719498b342734253215374327132b3514351b051953142313250215095305310)) = box23068_5_gram24_run0 := by decide +kernel

private def box23068_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram24_run0.bind (run row23068Orientation.signs 2 0x71a881a7))).map Grid.toRows)
private def box23068_5_gram24_run32 : Option (Grid 12) := box23068_5_gram24_run32Rows.map Grid.ofRows
private theorem box23068_5_gram24_run32_eq : (box23068_5_gram24_run0.bind (run row23068Orientation.signs 2 0x71a881a7)) = box23068_5_gram24_run32 := by decide +kernel

private theorem box23068_5_gram24_run : box23068_5_gram22_right.bind (run row23068Orientation.signs 34 0x71a881a787957194a1748753745395437532713298b154b1543173214321b490b9603210719498b342734253215374327132b3514351b051953142313250215095305310) = box23068_5_gram24_run32 :=
  run_from_eq row23068Orientation.signs 32 2 0x71a881a787957194a1748753745395437532713298b154b1543173214321b490b9603210719498b342734253215374327132b3514351b051953142313250215095305310 box23068_5_gram24_run0_eq (box23068_5_gram24_run32_eq)

def box23068_5_gram24 : Tree 12 := .close 34 0x71a881a787957194a1748753745395437532713298b154b1543173214321b490b9603210719498b342734253215374327132b3514351b051953142313250215095305310
private theorem box23068_5_gram24_checked : box23068_5_gram24.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram24_run (by decide +kernel)

def box23068_5_gram22 : Tree 12 := .split 14 0x42977460763263b9a18454b14391923191b0b960b460b31085b1b051 0 5 (195238138296565) box23068_5_gram23 box23068_5_gram24
private theorem box23068_5_gram22_checked : box23068_5_gram22.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box23068_5_gram22_run box23068_5_gram22_left_eq box23068_5_gram22_right_eq box23068_5_gram23_checked box23068_5_gram24_checked

private def box23068_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram21_right.bind (run row23068Orientation.signs 12 0xb7967194a18454b191b0b960b460746085b1b0517690b310))).map Grid.toRows)
private def box23068_5_gram25_run0 : Option (Grid 12) := box23068_5_gram25_run0Rows.map Grid.ofRows
private theorem box23068_5_gram25_run0_eq : (box23068_5_gram21_right.bind (run row23068Orientation.signs 12 0xb7967194a18454b191b0b960b460746085b1b0517690b310)) = box23068_5_gram25_run0 := by decide +kernel

private theorem box23068_5_gram25_run : box23068_5_gram21_right.bind (run row23068Orientation.signs 12 0xb7967194a18454b191b0b960b460746085b1b0517690b310) = box23068_5_gram25_run0 :=
  box23068_5_gram25_run0_eq

private def box23068_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram25_run0 0 0 0 5 (195238138296565) false).map Grid.toRows)
private def box23068_5_gram25_left : Option (Grid 12) := box23068_5_gram25_leftRows.map Grid.ofRows
private theorem box23068_5_gram25_left_eq : splitChild? row23068Orientation.signs box23068_5_gram25_run0 0 0 0 5 (195238138296565) false = box23068_5_gram25_left := by decide +kernel

private def box23068_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram25_run0 0 0 0 5 (195238138296565) true).map Grid.toRows)
private def box23068_5_gram25_right : Option (Grid 12) := box23068_5_gram25_rightRows.map Grid.ofRows
private theorem box23068_5_gram25_right_eq : splitChild? row23068Orientation.signs box23068_5_gram25_run0 0 0 0 5 (195238138296565) true = box23068_5_gram25_right := by decide +kernel

private def box23068_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram25_left.bind (run row23068Orientation.signs 32 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b751405154314321a3b842977194a1847532713284b154b1b781ba71b75174319231423143b091b0b4904390b46084303210875375327132b351b0514051325021505310))).map Grid.toRows)
private def box23068_5_gram26_run0 : Option (Grid 12) := box23068_5_gram26_run0Rows.map Grid.ofRows
private theorem box23068_5_gram26_run0_eq : (box23068_5_gram25_left.bind (run row23068Orientation.signs 32 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b751405154314321a3b842977194a1847532713284b154b1b781ba71b75174319231423143b091b0b4904390b46084303210875375327132b351b0514051325021505310)) = box23068_5_gram26_run0 := by decide +kernel

private def box23068_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram26_run0.bind (run row23068Orientation.signs 17 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b7514051))).map Grid.toRows)
private def box23068_5_gram26_run32 : Option (Grid 12) := box23068_5_gram26_run32Rows.map Grid.ofRows
private theorem box23068_5_gram26_run32_eq : (box23068_5_gram26_run0.bind (run row23068Orientation.signs 17 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b7514051)) = box23068_5_gram26_run32 := by decide +kernel

private theorem box23068_5_gram26_run : box23068_5_gram25_left.bind (run row23068Orientation.signs 49 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b751405154314321a3b842977194a1847532713284b154b1b781ba71b75174319231423143b091b0b4904390b46084303210875375327132b351b0514051325021505310) = box23068_5_gram26_run32 :=
  run_from_eq row23068Orientation.signs 32 17 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b751405154314321a3b842977194a1847532713284b154b1b781ba71b75174319231423143b091b0b4904390b46084303210875375327132b351b0514051325021505310 box23068_5_gram26_run0_eq (box23068_5_gram26_run32_eq)

def box23068_5_gram26 : Tree 12 := .close 49 0x42a3a273a24343a24231732143214390a3b87194a27342737432ba714371b751405154314321a3b842977194a1847532713284b154b1b781ba71b75174319231423143b091b0b4904390b46084303210875375327132b351b0514051325021505310
private theorem box23068_5_gram26_checked : box23068_5_gram26.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box23068_5_gram26_run (by decide +kernel)

private def box23068_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram25_right.bind (run row23068Orientation.signs 32 0x71a881a771a4a17487a3a1738753745371537532547174515431732143213210a3b87194547342732153753274327132ba71b751435143b032104297b753215375327132b351b05192314231325021505310))).map Grid.toRows)
private def box23068_5_gram27_run0 : Option (Grid 12) := box23068_5_gram27_run0Rows.map Grid.ofRows
private theorem box23068_5_gram27_run0_eq : (box23068_5_gram25_right.bind (run row23068Orientation.signs 32 0x71a881a771a4a17487a3a1738753745371537532547174515431732143213210a3b87194547342732153753274327132ba71b751435143b032104297b753215375327132b351b05192314231325021505310)) = box23068_5_gram27_run0 := by decide +kernel

private def box23068_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram27_run0.bind (run row23068Orientation.signs 9 0x71a881a771a4a17487a3a173875374537153))).map Grid.toRows)
private def box23068_5_gram27_run32 : Option (Grid 12) := box23068_5_gram27_run32Rows.map Grid.ofRows
private theorem box23068_5_gram27_run32_eq : (box23068_5_gram27_run0.bind (run row23068Orientation.signs 9 0x71a881a771a4a17487a3a173875374537153)) = box23068_5_gram27_run32 := by decide +kernel

private theorem box23068_5_gram27_run : box23068_5_gram25_right.bind (run row23068Orientation.signs 41 0x71a881a771a4a17487a3a1738753745371537532547174515431732143213210a3b87194547342732153753274327132ba71b751435143b032104297b753215375327132b351b05192314231325021505310) = box23068_5_gram27_run32 :=
  run_from_eq row23068Orientation.signs 32 9 0x71a881a771a4a17487a3a1738753745371537532547174515431732143213210a3b87194547342732153753274327132ba71b751435143b032104297b753215375327132b351b05192314231325021505310 box23068_5_gram27_run0_eq (box23068_5_gram27_run32_eq)

def box23068_5_gram27 : Tree 12 := .close 41 0x71a881a771a4a17487a3a1738753745371537532547174515431732143213210a3b87194547342732153753274327132ba71b751435143b032104297b753215375327132b351b05192314231325021505310
private theorem box23068_5_gram27_checked : box23068_5_gram27.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box23068_5_gram27_run (by decide +kernel)

def box23068_5_gram25 : Tree 12 := .split 12 0xb7967194a18454b191b0b960b460746085b1b0517690b310 0 5 (195238138296565) box23068_5_gram26 box23068_5_gram27
private theorem box23068_5_gram25_checked : box23068_5_gram25.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram25_run box23068_5_gram25_left_eq box23068_5_gram25_right_eq box23068_5_gram26_checked box23068_5_gram27_checked

def box23068_5_gram21 : Tree 12 := .split 8 0x32102153703242103210b05121505310 1 11 (65230812919983) box23068_5_gram22 box23068_5_gram25
private theorem box23068_5_gram21_checked : box23068_5_gram21.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram21_run box23068_5_gram21_left_eq box23068_5_gram21_right_eq box23068_5_gram22_checked box23068_5_gram25_checked

def box23068_5_gram13 : Tree 12 := .split 1 0x85b1 0 5 (184471778013021) box23068_5_gram14 box23068_5_gram21
theorem box23068_5_gram13_checked : box23068_5_gram13.checkToFrom row23068Orientation.signs (fun _ => false) box23068_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_5_gram13_run box23068_5_gram13_left_eq box23068_5_gram13_right_eq box23068_5_gram14_checked box23068_5_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
