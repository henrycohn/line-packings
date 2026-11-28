module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram503_run : box36647_14_gram429_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram429_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram429_right

private def box36647_14_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram429_right 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram503_left : Option (Grid 11) := box36647_14_gram503_leftRows.map Grid.ofRows
private theorem box36647_14_gram503_left_eq : splitChild? row36647Orientation.signs box36647_14_gram429_right 0 0 5 6 (126695877778564) false = box36647_14_gram503_left := by decide +kernel

private def box36647_14_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram429_right 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram503_right : Option (Grid 11) := box36647_14_gram503_rightRows.map Grid.ofRows
private theorem box36647_14_gram503_right_eq : splitChild? row36647Orientation.signs box36647_14_gram429_right 0 0 5 6 (126695877778564) true = box36647_14_gram503_right := by decide +kernel

private def box36647_14_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram503_left.bind (run row36647Orientation.signs 8 0x2165615221a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_14_gram504_run0 : Option (Grid 11) := box36647_14_gram504_run0Rows.map Grid.ofRows
private theorem box36647_14_gram504_run0_eq : (box36647_14_gram503_left.bind (run row36647Orientation.signs 8 0x2165615221a642656194915442a6a2659564)) = box36647_14_gram504_run0 := by decide +kernel

private def box36647_14_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram504_run0.bind (run row36647Orientation.signs 1 0x2165))).map Grid.toRows)
private def box36647_14_gram504_run8 : Option (Grid 11) := box36647_14_gram504_run8Rows.map Grid.ofRows
private theorem box36647_14_gram504_run8_eq : (box36647_14_gram504_run0.bind (run row36647Orientation.signs 1 0x2165)) = box36647_14_gram504_run8 := by decide +kernel

private theorem box36647_14_gram504_run : box36647_14_gram503_left.bind (run row36647Orientation.signs 9 0x2165615221a642656194915442a6a2659564) = box36647_14_gram504_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2165615221a642656194915442a6a2659564 box36647_14_gram504_run0_eq (box36647_14_gram504_run8_eq)

private def box36647_14_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram504_run8 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram504_left : Option (Grid 11) := box36647_14_gram504_leftRows.map Grid.ofRows
private theorem box36647_14_gram504_left_eq : splitChild? row36647Orientation.signs box36647_14_gram504_run8 0 0 4 5 (40397740279893) false = box36647_14_gram504_left := by decide +kernel

private def box36647_14_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram504_run8 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram504_right : Option (Grid 11) := box36647_14_gram504_rightRows.map Grid.ofRows
private theorem box36647_14_gram504_right_eq : splitChild? row36647Orientation.signs box36647_14_gram504_run8 0 0 4 5 (40397740279893) true = box36647_14_gram504_right := by decide +kernel

private def box36647_14_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram504_left.bind (run row36647Orientation.signs 8 0x91544051502195642154a4526452a052506142654251))).map Grid.toRows)
private def box36647_14_gram505_run0 : Option (Grid 11) := box36647_14_gram505_run0Rows.map Grid.ofRows
private theorem box36647_14_gram505_run0_eq : (box36647_14_gram504_left.bind (run row36647Orientation.signs 8 0x91544051502195642154a4526452a052506142654251)) = box36647_14_gram505_run0 := by decide +kernel

private def box36647_14_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram505_run0.bind (run row36647Orientation.signs 3 0x915440515021))).map Grid.toRows)
private def box36647_14_gram505_run8 : Option (Grid 11) := box36647_14_gram505_run8Rows.map Grid.ofRows
private theorem box36647_14_gram505_run8_eq : (box36647_14_gram505_run0.bind (run row36647Orientation.signs 3 0x915440515021)) = box36647_14_gram505_run8 := by decide +kernel

private theorem box36647_14_gram505_run : box36647_14_gram504_left.bind (run row36647Orientation.signs 11 0x91544051502195642154a4526452a052506142654251) = box36647_14_gram505_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x91544051502195642154a4526452a052506142654251 box36647_14_gram505_run0_eq (box36647_14_gram505_run8_eq)

private def box36647_14_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram505_run8 0 0 5 6 (114367572421611) false).map Grid.toRows)
private def box36647_14_gram505_left : Option (Grid 11) := box36647_14_gram505_leftRows.map Grid.ofRows
private theorem box36647_14_gram505_left_eq : splitChild? row36647Orientation.signs box36647_14_gram505_run8 0 0 5 6 (114367572421611) false = box36647_14_gram505_left := by decide +kernel

private def box36647_14_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram505_run8 0 0 5 6 (114367572421611) true).map Grid.toRows)
private def box36647_14_gram505_right : Option (Grid 11) := box36647_14_gram505_rightRows.map Grid.ofRows
private theorem box36647_14_gram505_right_eq : splitChild? row36647Orientation.signs box36647_14_gram505_run8 0 0 5 6 (114367572421611) true = box36647_14_gram505_right := by decide +kernel

private def box36647_14_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram505_left.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a486948194956491646154645261526052))).map Grid.toRows)
private def box36647_14_gram506_run0 : Option (Grid 11) := box36647_14_gram506_run0Rows.map Grid.ofRows
private theorem box36647_14_gram506_run0_eq : (box36647_14_gram505_left.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a486948194956491646154645261526052)) = box36647_14_gram506_run0 := by decide +kernel

private def box36647_14_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run0.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a4))).map Grid.toRows)
private def box36647_14_gram506_run8 : Option (Grid 11) := box36647_14_gram506_run8Rows.map Grid.ofRows
private theorem box36647_14_gram506_run8_eq : (box36647_14_gram506_run0.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a4)) = box36647_14_gram506_run8 := by decide +kernel

private def box36647_14_gram506_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run8.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041))).map Grid.toRows)
private def box36647_14_gram506_run16 : Option (Grid 11) := box36647_14_gram506_run16Rows.map Grid.ofRows
private theorem box36647_14_gram506_run16_eq : (box36647_14_gram506_run8.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041)) = box36647_14_gram506_run16 := by decide +kernel

private def box36647_14_gram506_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run16.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a45264526052))).map Grid.toRows)
private def box36647_14_gram506_run24 : Option (Grid 11) := box36647_14_gram506_run24Rows.map Grid.ofRows
private theorem box36647_14_gram506_run24_eq : (box36647_14_gram506_run16.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a45264526052)) = box36647_14_gram506_run24 := by decide +kernel

private def box36647_14_gram506_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run24.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a9649864))).map Grid.toRows)
private def box36647_14_gram506_run32 : Option (Grid 11) := box36647_14_gram506_run32Rows.map Grid.ofRows
private theorem box36647_14_gram506_run32_eq : (box36647_14_gram506_run24.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a9649864)) = box36647_14_gram506_run32 := by decide +kernel

private def box36647_14_gram506_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run32.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a6))).map Grid.toRows)
private def box36647_14_gram506_run40 : Option (Grid 11) := box36647_14_gram506_run40Rows.map Grid.ofRows
private theorem box36647_14_gram506_run40_eq : (box36647_14_gram506_run32.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a6)) = box36647_14_gram506_run40 := by decide +kernel

private def box36647_14_gram506_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run40.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1))).map Grid.toRows)
private def box36647_14_gram506_run48 : Option (Grid 11) := box36647_14_gram506_run48Rows.map Grid.ofRows
private theorem box36647_14_gram506_run48_eq : (box36647_14_gram506_run40.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1)) = box36647_14_gram506_run48 := by decide +kernel

private def box36647_14_gram506_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run48.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254))).map Grid.toRows)
private def box36647_14_gram506_run56 : Option (Grid 11) := box36647_14_gram506_run56Rows.map Grid.ofRows
private theorem box36647_14_gram506_run56_eq : (box36647_14_gram506_run48.bind (run row36647Orientation.signs 8 0x807380728742745170518230712082a95097327498649254)) = box36647_14_gram506_run56 := by decide +kernel

private def box36647_14_gram506_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram506_run56.bind (run row36647Orientation.signs 4 0x8073807287427451))).map Grid.toRows)
private def box36647_14_gram506_run64 : Option (Grid 11) := box36647_14_gram506_run64Rows.map Grid.ofRows
private theorem box36647_14_gram506_run64_eq : (box36647_14_gram506_run56.bind (run row36647Orientation.signs 4 0x8073807287427451)) = box36647_14_gram506_run64 := by decide +kernel

private theorem box36647_14_gram506_run : box36647_14_gram505_left.bind (run row36647Orientation.signs 68 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a486948194956491646154645261526052) = box36647_14_gram506_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a486948194956491646154645261526052 box36647_14_gram506_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a4 box36647_14_gram506_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041 box36647_14_gram506_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a45264526052 box36647_14_gram506_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a9649864 box36647_14_gram506_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a6 box36647_14_gram506_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1 box36647_14_gram506_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x807380728742745170518230712082a95097327498649254 box36647_14_gram506_run56_eq (box36647_14_gram506_run64_eq))))))))

def box36647_14_gram506 : Tree 11 := .close 68 0x807380728742745170518230712082a95097327498649254725471547083749243824372874286a1806195419041821082a980a943a892a682a681a67495806586948194a964986495648564916492547254a4526452605286a190a1a961a0615061405195419041a02150217495a2654265a165216586a486948194956491646154645261526052
private theorem box36647_14_gram506_checked : box36647_14_gram506.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram505_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram506_run (by decide +kernel)

private def box36647_14_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram505_right.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a486948194956491646154645261526052))).map Grid.toRows)
private def box36647_14_gram507_run0 : Option (Grid 11) := box36647_14_gram507_run0Rows.map Grid.ofRows
private theorem box36647_14_gram507_run0_eq : (box36647_14_gram505_right.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a486948194956491646154645261526052)) = box36647_14_gram507_run0 := by decide +kernel

private def box36647_14_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram507_run0.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a4))).map Grid.toRows)
private def box36647_14_gram507_run8 : Option (Grid 11) := box36647_14_gram507_run8Rows.map Grid.ofRows
private theorem box36647_14_gram507_run8_eq : (box36647_14_gram507_run0.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a4)) = box36647_14_gram507_run8 := by decide +kernel

private def box36647_14_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram507_run8.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a0215021))).map Grid.toRows)
private def box36647_14_gram507_run16 : Option (Grid 11) := box36647_14_gram507_run16Rows.map Grid.ofRows
private theorem box36647_14_gram507_run16_eq : (box36647_14_gram507_run8.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a0215021)) = box36647_14_gram507_run16 := by decide +kernel

private def box36647_14_gram507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram507_run16.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1))).map Grid.toRows)
private def box36647_14_gram507_run24 : Option (Grid 11) := box36647_14_gram507_run24Rows.map Grid.ofRows
private theorem box36647_14_gram507_run24_eq : (box36647_14_gram507_run16.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1)) = box36647_14_gram507_run24 := by decide +kernel

private def box36647_14_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram507_run24.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164))).map Grid.toRows)
private def box36647_14_gram507_run32 : Option (Grid 11) := box36647_14_gram507_run32Rows.map Grid.ofRows
private theorem box36647_14_gram507_run32_eq : (box36647_14_gram507_run24.bind (run row36647Orientation.signs 8 0x9075507470838073874280617061765195419041821080a974958194a96498649164)) = box36647_14_gram507_run32 := by decide +kernel

private def box36647_14_gram507_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram507_run32.bind (run row36647Orientation.signs 8 0x907550747083807387428061706176519541))).map Grid.toRows)
private def box36647_14_gram507_run40 : Option (Grid 11) := box36647_14_gram507_run40Rows.map Grid.ofRows
private theorem box36647_14_gram507_run40_eq : (box36647_14_gram507_run32.bind (run row36647Orientation.signs 8 0x907550747083807387428061706176519541)) = box36647_14_gram507_run40 := by decide +kernel

private def box36647_14_gram507_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram507_run40.bind (run row36647Orientation.signs 1 0x9075))).map Grid.toRows)
private def box36647_14_gram507_run48 : Option (Grid 11) := box36647_14_gram507_run48Rows.map Grid.ofRows
private theorem box36647_14_gram507_run48_eq : (box36647_14_gram507_run40.bind (run row36647Orientation.signs 1 0x9075)) = box36647_14_gram507_run48 := by decide +kernel

private theorem box36647_14_gram507_run : box36647_14_gram505_right.bind (run row36647Orientation.signs 49 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a486948194956491646154645261526052) = box36647_14_gram507_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a486948194956491646154645261526052 box36647_14_gram507_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a4 box36647_14_gram507_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a0215021 box36647_14_gram507_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1 box36647_14_gram507_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x9075507470838073874280617061765195419041821080a974958194a96498649164 box36647_14_gram507_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x907550747083807387428061706176519541 box36647_14_gram507_run40_eq (box36647_14_gram507_run48_eq))))))

def box36647_14_gram507 : Tree 11 := .close 49 0x9075507470838073874280617061765195419041821080a974958194a96498649164725491547154a4526452605286a190a1a06150614051954190418041a021502182a681a67495a2654265a165216586a486948194956491646154645261526052
private theorem box36647_14_gram507_checked : box36647_14_gram507.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram505_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram507_run (by decide +kernel)

def box36647_14_gram505 : Tree 11 := .split 11 0x91544051502195642154a4526452a052506142654251 5 6 (114367572421611) box36647_14_gram506 box36647_14_gram507
private theorem box36647_14_gram505_checked : box36647_14_gram505.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram504_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram505_run box36647_14_gram505_left_eq box36647_14_gram505_right_eq box36647_14_gram506_checked box36647_14_gram507_checked

private def box36647_14_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram504_right.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_14_gram508_run0 : Option (Grid 11) := box36647_14_gram508_run0Rows.map Grid.ofRows
private theorem box36647_14_gram508_run0_eq : (box36647_14_gram504_right.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_14_gram508_run0 := by decide +kernel

private theorem box36647_14_gram508_run : box36647_14_gram504_right.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_14_gram508_run0 :=
  box36647_14_gram508_run0_eq

def box36647_14_gram508 : Tree 11 := .close 3 0x546265424251
private theorem box36647_14_gram508_checked : box36647_14_gram508.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram504_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram508_run (by decide +kernel)

def box36647_14_gram504 : Tree 11 := .split 9 0x2165615221a642656194915442a6a2659564 4 5 (40397740279893) box36647_14_gram505 box36647_14_gram508
private theorem box36647_14_gram504_checked : box36647_14_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram503_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram504_run box36647_14_gram504_left_eq box36647_14_gram504_right_eq box36647_14_gram505_checked box36647_14_gram508_checked

private def box36647_14_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram503_right.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_14_gram509_run0 : Option (Grid 11) := box36647_14_gram509_run0Rows.map Grid.ofRows
private theorem box36647_14_gram509_run0_eq : (box36647_14_gram503_right.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_14_gram509_run0 := by decide +kernel

private theorem box36647_14_gram509_run : box36647_14_gram503_right.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_14_gram509_run0 :=
  box36647_14_gram509_run0_eq

private def box36647_14_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram509_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram509_left : Option (Grid 11) := box36647_14_gram509_leftRows.map Grid.ofRows
private theorem box36647_14_gram509_left_eq : splitChild? row36647Orientation.signs box36647_14_gram509_run0 0 0 4 5 (40397740279893) false = box36647_14_gram509_left := by decide +kernel

private def box36647_14_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram509_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram509_right : Option (Grid 11) := box36647_14_gram509_rightRows.map Grid.ofRows
private theorem box36647_14_gram509_right_eq : splitChild? row36647Orientation.signs box36647_14_gram509_run0 0 0 4 5 (40397740279893) true = box36647_14_gram509_right := by decide +kernel

private def box36647_14_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram509_left.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a6619491546452425121a64265619495649154))).map Grid.toRows)
private def box36647_14_gram510_run0 : Option (Grid 11) := box36647_14_gram510_run0Rows.map Grid.ofRows
private theorem box36647_14_gram510_run0_eq : (box36647_14_gram509_left.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a6619491546452425121a64265619495649154)) = box36647_14_gram510_run0 := by decide +kernel

private def box36647_14_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram510_run0.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a66194))).map Grid.toRows)
private def box36647_14_gram510_run8 : Option (Grid 11) := box36647_14_gram510_run8Rows.map Grid.ofRows
private theorem box36647_14_gram510_run8_eq : (box36647_14_gram510_run0.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a66194)) = box36647_14_gram510_run8 := by decide +kernel

private def box36647_14_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram510_run8.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154))).map Grid.toRows)
private def box36647_14_gram510_run16 : Option (Grid 11) := box36647_14_gram510_run16Rows.map Grid.ofRows
private theorem box36647_14_gram510_run16_eq : (box36647_14_gram510_run8.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154)) = box36647_14_gram510_run16 := by decide +kernel

private def box36647_14_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram510_run16.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a492549154))).map Grid.toRows)
private def box36647_14_gram510_run24 : Option (Grid 11) := box36647_14_gram510_run24Rows.map Grid.ofRows
private theorem box36647_14_gram510_run24_eq : (box36647_14_gram510_run16.bind (run row36647Orientation.signs 8 0x6152a96140515021823086a492549154)) = box36647_14_gram510_run24 := by decide +kernel

private theorem box36647_14_gram510_run : box36647_14_gram509_left.bind (run row36647Orientation.signs 32 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a6619491546452425121a64265619495649154) = box36647_14_gram510_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a6619491546452425121a64265619495649154 box36647_14_gram510_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a66194 box36647_14_gram510_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x6152a96140515021823086a49254915421546152a46521658694a96495646154 box36647_14_gram510_run16_eq (box36647_14_gram510_run24_eq)))

private def box36647_14_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram510_run24 0 0 5 6 (139024183135517) false).map Grid.toRows)
private def box36647_14_gram510_left : Option (Grid 11) := box36647_14_gram510_leftRows.map Grid.ofRows
private theorem box36647_14_gram510_left_eq : splitChild? row36647Orientation.signs box36647_14_gram510_run24 0 0 5 6 (139024183135517) false = box36647_14_gram510_left := by decide +kernel

private def box36647_14_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram510_run24 0 0 5 6 (139024183135517) true).map Grid.toRows)
private def box36647_14_gram510_right : Option (Grid 11) := box36647_14_gram510_rightRows.map Grid.ofRows
private theorem box36647_14_gram510_right_eq : splitChild? row36647Orientation.signs box36647_14_gram510_run24 0 0 5 6 (139024183135517) true = box36647_14_gram510_right := by decide +kernel

private def box36647_14_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram510_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a165216586a48694819491646154645261526052))).map Grid.toRows)
private def box36647_14_gram511_run0 : Option (Grid 11) := box36647_14_gram511_run0Rows.map Grid.ofRows
private theorem box36647_14_gram511_run0_eq : (box36647_14_gram510_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a165216586a48694819491646154645261526052)) = box36647_14_gram511_run0 := by decide +kernel

private def box36647_14_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram511_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a1652165))).map Grid.toRows)
private def box36647_14_gram511_run8 : Option (Grid 11) := box36647_14_gram511_run8Rows.map Grid.ofRows
private theorem box36647_14_gram511_run8_eq : (box36647_14_gram511_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a1652165)) = box36647_14_gram511_run8 := by decide +kernel

private def box36647_14_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram511_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a0619541854165419041))).map Grid.toRows)
private def box36647_14_gram511_run16 : Option (Grid 11) := box36647_14_gram511_run16Rows.map Grid.ofRows
private theorem box36647_14_gram511_run16_eq : (box36647_14_gram511_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a0619541854165419041)) = box36647_14_gram511_run16 := by decide +kernel

private def box36647_14_gram511_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram511_run16.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452))).map Grid.toRows)
private def box36647_14_gram511_run24 : Option (Grid 11) := box36647_14_gram511_run24Rows.map Grid.ofRows
private theorem box36647_14_gram511_run24_eq : (box36647_14_gram511_run16.bind (run row36647Orientation.signs 8 0x84a2a482821082a980a990a8a26581949864916486549254a4526452)) = box36647_14_gram511_run24 := by decide +kernel

private def box36647_14_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram511_run24.bind (run row36647Orientation.signs 6 0x84a2a482821082a980a990a8))).map Grid.toRows)
private def box36647_14_gram511_run32 : Option (Grid 11) := box36647_14_gram511_run32Rows.map Grid.ofRows
private theorem box36647_14_gram511_run32_eq : (box36647_14_gram511_run24.bind (run row36647Orientation.signs 6 0x84a2a482821082a980a990a8)) = box36647_14_gram511_run32 := by decide +kernel

private theorem box36647_14_gram511_run : box36647_14_gram510_left.bind (run row36647Orientation.signs 38 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a165216586a48694819491646154645261526052) = box36647_14_gram511_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a165216586a48694819491646154645261526052 box36647_14_gram511_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a1652165 box36647_14_gram511_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a0619541854165419041 box36647_14_gram511_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x84a2a482821082a980a990a8a26581949864916486549254a4526452 box36647_14_gram511_run24_eq (box36647_14_gram511_run32_eq))))

def box36647_14_gram511 : Tree 11 := .close 38 0x84a2a482821082a980a990a8a26581949864916486549254a4526452615290a1a961a06195418541654190418041a02185a681a6a2654265a165216586a48694819491646154645261526052
private theorem box36647_14_gram511_checked : box36647_14_gram511.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram510_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram511_run (by decide +kernel)

private def box36647_14_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram510_right.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a165216598649564615464526152605250617651))).map Grid.toRows)
private def box36647_14_gram512_run0 : Option (Grid 11) := box36647_14_gram512_run0Rows.map Grid.ofRows
private theorem box36647_14_gram512_run0_eq : (box36647_14_gram510_right.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a165216598649564615464526152605250617651)) = box36647_14_gram512_run0 := by decide +kernel

private def box36647_14_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram512_run0.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a1652165))).map Grid.toRows)
private def box36647_14_gram512_run8 : Option (Grid 11) := box36647_14_gram512_run8Rows.map Grid.ofRows
private theorem box36647_14_gram512_run8_eq : (box36647_14_gram512_run0.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a1652165)) = box36647_14_gram512_run8 := by decide +kernel

private def box36647_14_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram512_run8.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051))).map Grid.toRows)
private def box36647_14_gram512_run16 : Option (Grid 11) := box36647_14_gram512_run16Rows.map Grid.ofRows
private theorem box36647_14_gram512_run16_eq : (box36647_14_gram512_run8.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051)) = box36647_14_gram512_run16 := by decide +kernel

private def box36647_14_gram512_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram512_run16.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154))).map Grid.toRows)
private def box36647_14_gram512_run24 : Option (Grid 11) := box36647_14_gram512_run24Rows.map Grid.ofRows
private theorem box36647_14_gram512_run24_eq : (box36647_14_gram512_run16.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154)) = box36647_14_gram512_run24 := by decide +kernel

private def box36647_14_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram512_run24.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6))).map Grid.toRows)
private def box36647_14_gram512_run32 : Option (Grid 11) := box36647_14_gram512_run32Rows.map Grid.ofRows
private theorem box36647_14_gram512_run32_eq : (box36647_14_gram512_run24.bind (run row36647Orientation.signs 8 0x90a8a0989854a961a06195419041804140a885a681a6)) = box36647_14_gram512_run32 := by decide +kernel

private def box36647_14_gram512_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram512_run32.bind (run row36647Orientation.signs 3 0x90a8a0989854))).map Grid.toRows)
private def box36647_14_gram512_run40 : Option (Grid 11) := box36647_14_gram512_run40Rows.map Grid.ofRows
private theorem box36647_14_gram512_run40_eq : (box36647_14_gram512_run32.bind (run row36647Orientation.signs 3 0x90a8a0989854)) = box36647_14_gram512_run40 := by decide +kernel

private theorem box36647_14_gram512_run : box36647_14_gram510_right.bind (run row36647Orientation.signs 43 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a165216598649564615464526152605250617651) = box36647_14_gram512_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a165216598649564615464526152605250617651 box36647_14_gram512_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a1652165 box36647_14_gram512_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051 box36647_14_gram512_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154 box36647_14_gram512_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x90a8a0989854a961a06195419041804140a885a681a6 box36647_14_gram512_run32_eq (box36647_14_gram512_run40_eq)))))

def box36647_14_gram512 : Tree 11 := .close 43 0x90a8a0989854a961a06195419041804140a885a681a6a165806586a486949564916491546154a4526452615260528542a06150614051502182a99276a465a2654265a165216598649564615464526152605250617651
private theorem box36647_14_gram512_checked : box36647_14_gram512.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram510_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram512_run (by decide +kernel)

def box36647_14_gram510 : Tree 11 := .split 32 0x6152a96140515021823086a49254915421546152a46521658694a96495646154a062a45264526052425182a621a6619491546452425121a64265619495649154 5 6 (139024183135517) box36647_14_gram511 box36647_14_gram512
private theorem box36647_14_gram510_checked : box36647_14_gram510.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram509_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram510_run box36647_14_gram510_left_eq box36647_14_gram510_right_eq box36647_14_gram511_checked box36647_14_gram512_checked

private def box36647_14_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram509_right.bind (run row36647Orientation.signs 8 0x42652154654242656542425121a661949154615221a64265619495649154))).map Grid.toRows)
private def box36647_14_gram513_run0 : Option (Grid 11) := box36647_14_gram513_run0Rows.map Grid.ofRows
private theorem box36647_14_gram513_run0_eq : (box36647_14_gram509_right.bind (run row36647Orientation.signs 8 0x42652154654242656542425121a661949154615221a64265619495649154)) = box36647_14_gram513_run0 := by decide +kernel

private def box36647_14_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram513_run0.bind (run row36647Orientation.signs 7 0x42652154654242656542425121a6))).map Grid.toRows)
private def box36647_14_gram513_run8 : Option (Grid 11) := box36647_14_gram513_run8Rows.map Grid.ofRows
private theorem box36647_14_gram513_run8_eq : (box36647_14_gram513_run0.bind (run row36647Orientation.signs 7 0x42652154654242656542425121a6)) = box36647_14_gram513_run8 := by decide +kernel

private theorem box36647_14_gram513_run : box36647_14_gram509_right.bind (run row36647Orientation.signs 15 0x42652154654242656542425121a661949154615221a64265619495649154) = box36647_14_gram513_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x42652154654242656542425121a661949154615221a64265619495649154 box36647_14_gram513_run0_eq (box36647_14_gram513_run8_eq)

private def box36647_14_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram513_run8 0 0 5 6 (140744413271450) false).map Grid.toRows)
private def box36647_14_gram513_left : Option (Grid 11) := box36647_14_gram513_leftRows.map Grid.ofRows
private theorem box36647_14_gram513_left_eq : splitChild? row36647Orientation.signs box36647_14_gram513_run8 0 0 5 6 (140744413271450) false = box36647_14_gram513_left := by decide +kernel

private def box36647_14_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram513_run8 0 0 5 6 (140744413271450) true).map Grid.toRows)
private def box36647_14_gram513_right : Option (Grid 11) := box36647_14_gram513_rightRows.map Grid.ofRows
private theorem box36647_14_gram513_right_eq : splitChild? row36647Orientation.signs box36647_14_gram513_run8 0 0 5 6 (140744413271450) true = box36647_14_gram513_right := by decide +kernel

private def box36647_14_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram513_left.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_14_gram514_run0 : Option (Grid 11) := box36647_14_gram514_run0Rows.map Grid.ofRows
private theorem box36647_14_gram514_run0_eq : (box36647_14_gram513_left.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_14_gram514_run0 := by decide +kernel

private theorem box36647_14_gram514_run : box36647_14_gram513_left.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_14_gram514_run0 :=
  box36647_14_gram514_run0_eq

def box36647_14_gram514 : Tree 11 := .close 3 0x654161546152
private theorem box36647_14_gram514_checked : box36647_14_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram513_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram514_run (by decide +kernel)

private def box36647_14_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram513_right.bind (run row36647Orientation.signs 7 0x5264546142516541615464526152))).map Grid.toRows)
private def box36647_14_gram515_run0 : Option (Grid 11) := box36647_14_gram515_run0Rows.map Grid.ofRows
private theorem box36647_14_gram515_run0_eq : (box36647_14_gram513_right.bind (run row36647Orientation.signs 7 0x5264546142516541615464526152)) = box36647_14_gram515_run0 := by decide +kernel

private theorem box36647_14_gram515_run : box36647_14_gram513_right.bind (run row36647Orientation.signs 7 0x5264546142516541615464526152) = box36647_14_gram515_run0 :=
  box36647_14_gram515_run0_eq

def box36647_14_gram515 : Tree 11 := .close 7 0x5264546142516541615464526152
private theorem box36647_14_gram515_checked : box36647_14_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram513_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram515_run (by decide +kernel)

def box36647_14_gram513 : Tree 11 := .split 15 0x42652154654242656542425121a661949154615221a64265619495649154 5 6 (140744413271450) box36647_14_gram514 box36647_14_gram515
private theorem box36647_14_gram513_checked : box36647_14_gram513.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram509_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram513_run box36647_14_gram513_left_eq box36647_14_gram513_right_eq box36647_14_gram514_checked box36647_14_gram515_checked

def box36647_14_gram509 : Tree 11 := .split 3 0x42a6a2659564 4 5 (40397740279893) box36647_14_gram510 box36647_14_gram513
private theorem box36647_14_gram509_checked : box36647_14_gram509.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram503_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram509_run box36647_14_gram509_left_eq box36647_14_gram509_right_eq box36647_14_gram510_checked box36647_14_gram513_checked

def box36647_14_gram503 : Tree 11 := .split 0 0x0 5 6 (126695877778564) box36647_14_gram504 box36647_14_gram509
theorem box36647_14_gram503_checked : box36647_14_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram429_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram503_run box36647_14_gram503_left_eq box36647_14_gram503_right_eq box36647_14_gram504_checked box36647_14_gram509_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
