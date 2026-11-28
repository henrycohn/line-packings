module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box11714_3_start : Option (Grid 12) := box11714_3_startRows.map Grid.ofRows
private theorem box11714_3_start_eq : (some (angleStart row11714Pattern row11714Cuts (204896190859312, 205265626766245))) = box11714_3_start := by decide +kernel

private def box11714_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_start.bind (run row11714Orientation.signs 23 0x85b7ba8774a5b2a52130321087ba75ba75a885b7ba87a387a4b5b1732130321087ba75a8ba87213087baba8787a3))).map Grid.toRows)
private def box11714_3_gram0_run0 : Option (Grid 12) := box11714_3_gram0_run0Rows.map Grid.ofRows
private theorem box11714_3_gram0_run0_eq : (box11714_3_start.bind (run row11714Orientation.signs 23 0x85b7ba8774a5b2a52130321087ba75ba75a885b7ba87a387a4b5b1732130321087ba75a8ba87213087baba8787a3)) = box11714_3_gram0_run0 := by decide +kernel

private theorem box11714_3_gram0_run : box11714_3_start.bind (run row11714Orientation.signs 23 0x85b7ba8774a5b2a52130321087ba75ba75a885b7ba87a387a4b5b1732130321087ba75a8ba87213087baba8787a3) = box11714_3_gram0_run0 :=
  box11714_3_gram0_run0_eq

private def box11714_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram0_run0 0 0 5 6 (111046945961443) false).map Grid.toRows)
private def box11714_3_gram0_left : Option (Grid 12) := box11714_3_gram0_leftRows.map Grid.ofRows
private theorem box11714_3_gram0_left_eq : splitChild? row11714Orientation.signs box11714_3_gram0_run0 0 0 5 6 (111046945961443) false = box11714_3_gram0_left := by decide +kernel

private def box11714_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram0_run0 0 0 5 6 (111046945961443) true).map Grid.toRows)
private def box11714_3_gram0_right : Option (Grid 12) := box11714_3_gram0_rightRows.map Grid.ofRows
private theorem box11714_3_gram0_right_eq : splitChild? row11714Orientation.signs box11714_3_gram0_run0 0 0 5 6 (111046945961443) true = box11714_3_gram0_right := by decide +kernel

private def box11714_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram0_left.bind (run row11714Orientation.signs 2 0x42b6b265))).map Grid.toRows)
private def box11714_3_gram1_run0 : Option (Grid 12) := box11714_3_gram1_run0Rows.map Grid.ofRows
private theorem box11714_3_gram1_run0_eq : (box11714_3_gram0_left.bind (run row11714Orientation.signs 2 0x42b6b265)) = box11714_3_gram1_run0 := by decide +kernel

private theorem box11714_3_gram1_run : box11714_3_gram0_left.bind (run row11714Orientation.signs 2 0x42b6b265) = box11714_3_gram1_run0 :=
  box11714_3_gram1_run0_eq

private def box11714_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram1_run0 0 0 5 9 (111032620057322) false).map Grid.toRows)
private def box11714_3_gram1_left : Option (Grid 12) := box11714_3_gram1_leftRows.map Grid.ofRows
private theorem box11714_3_gram1_left_eq : splitChild? row11714Orientation.signs box11714_3_gram1_run0 0 0 5 9 (111032620057322) false = box11714_3_gram1_left := by decide +kernel

private def box11714_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram1_run0 0 0 5 9 (111032620057322) true).map Grid.toRows)
private def box11714_3_gram1_right : Option (Grid 12) := box11714_3_gram1_rightRows.map Grid.ofRows
private theorem box11714_3_gram1_right_eq : splitChild? row11714Orientation.signs box11714_3_gram1_run0 0 0 5 9 (111032620057322) true = box11714_3_gram1_right := by decide +kernel

private def box11714_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram1_left.bind (run row11714Orientation.signs 9 0x403143204031432040314320403143204031))).map Grid.toRows)
private def box11714_3_gram2_run0 : Option (Grid 12) := box11714_3_gram2_run0Rows.map Grid.ofRows
private theorem box11714_3_gram2_run0_eq : (box11714_3_gram1_left.bind (run row11714Orientation.signs 9 0x403143204031432040314320403143204031)) = box11714_3_gram2_run0 := by decide +kernel

private theorem box11714_3_gram2_run : box11714_3_gram1_left.bind (run row11714Orientation.signs 9 0x403143204031432040314320403143204031) = box11714_3_gram2_run0 :=
  box11714_3_gram2_run0_eq

private def box11714_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram2_run0 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box11714_3_gram2_left : Option (Grid 12) := box11714_3_gram2_leftRows.map Grid.ofRows
private theorem box11714_3_gram2_left_eq : splitChild? row11714Orientation.signs box11714_3_gram2_run0 0 0 5 6 (63937605559042) false = box11714_3_gram2_left := by decide +kernel

private def box11714_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram2_run0 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box11714_3_gram2_right : Option (Grid 12) := box11714_3_gram2_rightRows.map Grid.ofRows
private theorem box11714_3_gram2_right_eq : splitChild? row11714Orientation.signs box11714_3_gram2_run0 0 0 5 6 (63937605559042) true = box11714_3_gram2_right := by decide +kernel

private def box11714_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram2_left.bind (run row11714Orientation.signs 32 0x80b7b08770b4b783b3a2b0623241403187b021304320b465b265426570b4605465b2b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320))).map Grid.toRows)
private def box11714_3_gram3_run0 : Option (Grid 12) := box11714_3_gram3_run0Rows.map Grid.ofRows
private theorem box11714_3_gram3_run0_eq : (box11714_3_gram2_left.bind (run row11714Orientation.signs 32 0x80b7b08770b4b783b3a2b0623241403187b021304320b465b265426570b4605465b2b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320)) = box11714_3_gram3_run0 := by decide +kernel

private def box11714_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram3_run0.bind (run row11714Orientation.signs 12 0x80b7b08770b4b783b3a2b0623241403187b021304320b465))).map Grid.toRows)
private def box11714_3_gram3_run32 : Option (Grid 12) := box11714_3_gram3_run32Rows.map Grid.ofRows
private theorem box11714_3_gram3_run32_eq : (box11714_3_gram3_run0.bind (run row11714Orientation.signs 12 0x80b7b08770b4b783b3a2b0623241403187b021304320b465)) = box11714_3_gram3_run32 := by decide +kernel

private theorem box11714_3_gram3_run : box11714_3_gram2_left.bind (run row11714Orientation.signs 44 0x80b7b08770b4b783b3a2b0623241403187b021304320b465b265426570b4605465b2b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320) = box11714_3_gram3_run32 :=
  run_from_eq row11714Orientation.signs 32 12 0x80b7b08770b4b783b3a2b0623241403187b021304320b465b265426570b4605465b2b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320 box11714_3_gram3_run0_eq (box11714_3_gram3_run32_eq)

def box11714_3_gram3 : Tree 12 := .close 44 0x80b7b08770b4b783b3a2b0623241403187b021304320b465b265426570b4605465b2b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320
private theorem box11714_3_gram3_checked : box11714_3_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_3_gram3_run (by decide +kernel)

private def box11714_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram2_right.bind (run row11714Orientation.signs 5 0x32414031432042b6b265))).map Grid.toRows)
private def box11714_3_gram4_run0 : Option (Grid 12) := box11714_3_gram4_run0Rows.map Grid.ofRows
private theorem box11714_3_gram4_run0_eq : (box11714_3_gram2_right.bind (run row11714Orientation.signs 5 0x32414031432042b6b265)) = box11714_3_gram4_run0 := by decide +kernel

private theorem box11714_3_gram4_run : box11714_3_gram2_right.bind (run row11714Orientation.signs 5 0x32414031432042b6b265) = box11714_3_gram4_run0 :=
  box11714_3_gram4_run0_eq

private def box11714_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram4_run0 0 0 5 9 (63930442606982) false).map Grid.toRows)
private def box11714_3_gram4_left : Option (Grid 12) := box11714_3_gram4_leftRows.map Grid.ofRows
private theorem box11714_3_gram4_left_eq : splitChild? row11714Orientation.signs box11714_3_gram4_run0 0 0 5 9 (63930442606982) false = box11714_3_gram4_left := by decide +kernel

private def box11714_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram4_run0 0 0 5 9 (63930442606982) true).map Grid.toRows)
private def box11714_3_gram4_right : Option (Grid 12) := box11714_3_gram4_rightRows.map Grid.ofRows
private theorem box11714_3_gram4_right_eq : splitChild? row11714Orientation.signs box11714_3_gram4_run0 0 0 5 9 (63930442606982) true = box11714_3_gram4_right := by decide +kernel

private def box11714_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram4_left.bind (run row11714Orientation.signs 32 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031402121402130432086a782b6a6958695a495429595a49364a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320))).map Grid.toRows)
private def box11714_3_gram5_run0 : Option (Grid 12) := box11714_3_gram5_run0Rows.map Grid.ofRows
private theorem box11714_3_gram5_run0_eq : (box11714_3_gram4_left.bind (run row11714Orientation.signs 32 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031402121402130432086a782b6a6958695a495429595a49364a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320)) = box11714_3_gram5_run0 := by decide +kernel

private def box11714_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram5_run0.bind (run row11714Orientation.signs 32 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031))).map Grid.toRows)
private def box11714_3_gram5_run32 : Option (Grid 12) := box11714_3_gram5_run32Rows.map Grid.ofRows
private theorem box11714_3_gram5_run32_eq : (box11714_3_gram5_run0.bind (run row11714Orientation.signs 32 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031)) = box11714_3_gram5_run32 := by decide +kernel

private def box11714_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram5_run32.bind (run row11714Orientation.signs 13 0xa821a1302130321021a882b68695a29595a4a194a054a0738592))).map Grid.toRows)
private def box11714_3_gram5_run64 : Option (Grid 12) := box11714_3_gram5_run64Rows.map Grid.ofRows
private theorem box11714_3_gram5_run64_eq : (box11714_3_gram5_run32.bind (run row11714Orientation.signs 13 0xa821a1302130321021a882b68695a29595a4a194a054a0738592)) = box11714_3_gram5_run64 := by decide +kernel

private theorem box11714_3_gram5_run : box11714_3_gram4_left.bind (run row11714Orientation.signs 77 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031402121402130432086a782b6a6958695a495429595a49364a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320) = box11714_3_gram5_run64 :=
  run_from_eq row11714Orientation.signs 32 45 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031402121402130432086a782b6a6958695a495429595a49364a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320 box11714_3_gram5_run0_eq (run_from_eq row11714Orientation.signs 32 13 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031 box11714_3_gram5_run32_eq (box11714_3_gram5_run64_eq))

def box11714_3_gram5 : Tree 12 := .close 77 0xa821a1302130321021a882b68695a29595a4a194a054a07385925042a13291328132703272a1324182314031a32140212140823021304320321021a886a782b6a6958695a495a295429595a4a194915481a25142a13232414031402121402130432086a782b6a6958695a495429595a49364a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320
private theorem box11714_3_gram5_checked : box11714_3_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_3_gram5_run (by decide +kernel)

private def box11714_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram4_right.bind (run row11714Orientation.signs 3 0x82b68695a495))).map Grid.toRows)
private def box11714_3_gram6_run0 : Option (Grid 12) := box11714_3_gram6_run0Rows.map Grid.ofRows
private theorem box11714_3_gram6_run0_eq : (box11714_3_gram4_right.bind (run row11714Orientation.signs 3 0x82b68695a495)) = box11714_3_gram6_run0 := by decide +kernel

private theorem box11714_3_gram6_run : box11714_3_gram4_right.bind (run row11714Orientation.signs 3 0x82b68695a495) = box11714_3_gram6_run0 :=
  box11714_3_gram6_run0_eq

private def box11714_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram6_run0 0 0 5 6 (87492275760242) false).map Grid.toRows)
private def box11714_3_gram6_left : Option (Grid 12) := box11714_3_gram6_leftRows.map Grid.ofRows
private theorem box11714_3_gram6_left_eq : splitChild? row11714Orientation.signs box11714_3_gram6_run0 0 0 5 6 (87492275760242) false = box11714_3_gram6_left := by decide +kernel

private def box11714_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram6_run0 0 0 5 6 (87492275760242) true).map Grid.toRows)
private def box11714_3_gram6_right : Option (Grid 12) := box11714_3_gram6_rightRows.map Grid.ofRows
private theorem box11714_3_gram6_right_eq : splitChild? row11714Orientation.signs box11714_3_gram6_run0 0 0 5 6 (87492275760242) true = box11714_3_gram6_right := by decide +kernel

private def box11714_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram6_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a8a19481a2a1329132324121304320a194913232412140213043209365539493643241403140212130432032414031213043204265324140312130432042b6b26540314320))).map Grid.toRows)
private def box11714_3_gram7_run0 : Option (Grid 12) := box11714_3_gram7_run0Rows.map Grid.ofRows
private theorem box11714_3_gram7_run0_eq : (box11714_3_gram6_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a8a19481a2a1329132324121304320a194913232412140213043209365539493643241403140212130432032414031213043204265324140312130432042b6b26540314320)) = box11714_3_gram7_run0 := by decide +kernel

private def box11714_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram7_run0.bind (run row11714Orientation.signs 8 0xa87387a1a3212130321021a8a19481a2))).map Grid.toRows)
private def box11714_3_gram7_run32 : Option (Grid 12) := box11714_3_gram7_run32Rows.map Grid.ofRows
private theorem box11714_3_gram7_run32_eq : (box11714_3_gram7_run0.bind (run row11714Orientation.signs 8 0xa87387a1a3212130321021a8a19481a2)) = box11714_3_gram7_run32 := by decide +kernel

private theorem box11714_3_gram7_run : box11714_3_gram6_left.bind (run row11714Orientation.signs 40 0xa87387a1a3212130321021a8a19481a2a1329132324121304320a194913232412140213043209365539493643241403140212130432032414031213043204265324140312130432042b6b26540314320) = box11714_3_gram7_run32 :=
  run_from_eq row11714Orientation.signs 32 8 0xa87387a1a3212130321021a8a19481a2a1329132324121304320a194913232412140213043209365539493643241403140212130432032414031213043204265324140312130432042b6b26540314320 box11714_3_gram7_run0_eq (box11714_3_gram7_run32_eq)

def box11714_3_gram7 : Tree 12 := .close 40 0xa87387a1a3212130321021a8a19481a2a1329132324121304320a194913232412140213043209365539493643241403140212130432032414031213043204265324140312130432042b6b26540314320
private theorem box11714_3_gram7_checked : box11714_3_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_3_gram7_run (by decide +kernel)

private def box11714_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram6_right.bind (run row11714Orientation.signs 32 0x82312130321021a8a1b781b7a194b183b3a29132324121304320936591b4b17481735362324140312130432074a997b8ba87b987b387638782b687968695b96597657465b2654265))).map Grid.toRows)
private def box11714_3_gram8_run0 : Option (Grid 12) := box11714_3_gram8_run0Rows.map Grid.ofRows
private theorem box11714_3_gram8_run0_eq : (box11714_3_gram6_right.bind (run row11714Orientation.signs 32 0x82312130321021a8a1b781b7a194b183b3a29132324121304320936591b4b17481735362324140312130432074a997b8ba87b987b387638782b687968695b96597657465b2654265)) = box11714_3_gram8_run0 := by decide +kernel

private def box11714_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram8_run0.bind (run row11714Orientation.signs 4 0x82312130321021a8))).map Grid.toRows)
private def box11714_3_gram8_run32 : Option (Grid 12) := box11714_3_gram8_run32Rows.map Grid.ofRows
private theorem box11714_3_gram8_run32_eq : (box11714_3_gram8_run0.bind (run row11714Orientation.signs 4 0x82312130321021a8)) = box11714_3_gram8_run32 := by decide +kernel

private theorem box11714_3_gram8_run : box11714_3_gram6_right.bind (run row11714Orientation.signs 36 0x82312130321021a8a1b781b7a194b183b3a29132324121304320936591b4b17481735362324140312130432074a997b8ba87b987b387638782b687968695b96597657465b2654265) = box11714_3_gram8_run32 :=
  run_from_eq row11714Orientation.signs 32 4 0x82312130321021a8a1b781b7a194b183b3a29132324121304320936591b4b17481735362324140312130432074a997b8ba87b987b387638782b687968695b96597657465b2654265 box11714_3_gram8_run0_eq (box11714_3_gram8_run32_eq)

def box11714_3_gram8 : Tree 12 := .close 36 0x82312130321021a8a1b781b7a194b183b3a29132324121304320936591b4b17481735362324140312130432074a997b8ba87b987b387638782b687968695b96597657465b2654265
private theorem box11714_3_gram8_checked : box11714_3_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_3_gram8_run (by decide +kernel)

def box11714_3_gram6 : Tree 12 := .split 3 0x82b68695a495 5 6 (87492275760242) box11714_3_gram7 box11714_3_gram8
private theorem box11714_3_gram6_checked : box11714_3_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_3_gram6_run box11714_3_gram6_left_eq box11714_3_gram6_right_eq box11714_3_gram7_checked box11714_3_gram8_checked

def box11714_3_gram4 : Tree 12 := .split 5 0x32414031432042b6b265 5 9 (63930442606982) box11714_3_gram5 box11714_3_gram6
private theorem box11714_3_gram4_checked : box11714_3_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_3_gram4_run box11714_3_gram4_left_eq box11714_3_gram4_right_eq box11714_3_gram5_checked box11714_3_gram6_checked

def box11714_3_gram2 : Tree 12 := .split 9 0x403143204031432040314320403143204031 5 6 (63937605559042) box11714_3_gram3 box11714_3_gram4
private theorem box11714_3_gram2_checked : box11714_3_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_3_gram2_run box11714_3_gram2_left_eq box11714_3_gram2_right_eq box11714_3_gram3_checked box11714_3_gram4_checked

private def box11714_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram1_right.bind (run row11714Orientation.signs 20 0x4031432040314320b1949154403143205187a4958592958297b872a893b682b686958295b9524031))).map Grid.toRows)
private def box11714_3_gram9_run0 : Option (Grid 12) := box11714_3_gram9_run0Rows.map Grid.ofRows
private theorem box11714_3_gram9_run0_eq : (box11714_3_gram1_right.bind (run row11714Orientation.signs 20 0x4031432040314320b1949154403143205187a4958592958297b872a893b682b686958295b9524031)) = box11714_3_gram9_run0 := by decide +kernel

private theorem box11714_3_gram9_run : box11714_3_gram1_right.bind (run row11714Orientation.signs 20 0x4031432040314320b1949154403143205187a4958592958297b872a893b682b686958295b9524031) = box11714_3_gram9_run0 :=
  box11714_3_gram9_run0_eq

private def box11714_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram9_run0 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box11714_3_gram9_left : Option (Grid 12) := box11714_3_gram9_leftRows.map Grid.ofRows
private theorem box11714_3_gram9_left_eq : splitChild? row11714Orientation.signs box11714_3_gram9_run0 0 0 5 6 (63937605559042) false = box11714_3_gram9_left := by decide +kernel

private def box11714_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram9_run0 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box11714_3_gram9_right : Option (Grid 12) := box11714_3_gram9_rightRows.map Grid.ofRows
private theorem box11714_3_gram9_right_eq : splitChild? row11714Orientation.signs box11714_3_gram9_run0 0 0 5 6 (63937605559042) true = box11714_3_gram9_right := by decide +kernel

private def box11714_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram9_left.bind (run row11714Orientation.signs 25 0x718551948592913232412130432075a991b782b687968695b965976593654265539465b232414031432042b6b26540314320))).map Grid.toRows)
private def box11714_3_gram10_run0 : Option (Grid 12) := box11714_3_gram10_run0Rows.map Grid.ofRows
private theorem box11714_3_gram10_run0_eq : (box11714_3_gram9_left.bind (run row11714Orientation.signs 25 0x718551948592913232412130432075a991b782b687968695b965976593654265539465b232414031432042b6b26540314320)) = box11714_3_gram10_run0 := by decide +kernel

private theorem box11714_3_gram10_run : box11714_3_gram9_left.bind (run row11714Orientation.signs 25 0x718551948592913232412130432075a991b782b687968695b965976593654265539465b232414031432042b6b26540314320) = box11714_3_gram10_run0 :=
  box11714_3_gram10_run0_eq

def box11714_3_gram10 : Tree 12 := .close 25 0x718551948592913232412130432075a991b782b687968695b965976593654265539465b232414031432042b6b26540314320
private theorem box11714_3_gram10_checked : box11714_3_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box11714_3_gram10_run (by decide +kernel)

private def box11714_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram9_right.bind (run row11714Orientation.signs 18 0xba323291324121304320321043ba42ba93b8ba87b387a3879387218782b6879686959765))).map Grid.toRows)
private def box11714_3_gram11_run0 : Option (Grid 12) := box11714_3_gram11_run0Rows.map Grid.ofRows
private theorem box11714_3_gram11_run0_eq : (box11714_3_gram9_right.bind (run row11714Orientation.signs 18 0xba323291324121304320321043ba42ba93b8ba87b387a3879387218782b6879686959765)) = box11714_3_gram11_run0 := by decide +kernel

private theorem box11714_3_gram11_run : box11714_3_gram9_right.bind (run row11714Orientation.signs 18 0xba323291324121304320321043ba42ba93b8ba87b387a3879387218782b6879686959765) = box11714_3_gram11_run0 :=
  box11714_3_gram11_run0_eq

def box11714_3_gram11 : Tree 12 := .close 18 0xba323291324121304320321043ba42ba93b8ba87b387a3879387218782b6879686959765
private theorem box11714_3_gram11_checked : box11714_3_gram11.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box11714_3_gram11_run (by decide +kernel)

def box11714_3_gram9 : Tree 12 := .split 20 0x4031432040314320b1949154403143205187a4958592958297b872a893b682b686958295b9524031 5 6 (63937605559042) box11714_3_gram10 box11714_3_gram11
private theorem box11714_3_gram9_checked : box11714_3_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_3_gram9_run box11714_3_gram9_left_eq box11714_3_gram9_right_eq box11714_3_gram10_checked box11714_3_gram11_checked

def box11714_3_gram1 : Tree 12 := .split 2 0x42b6b265 5 9 (111032620057322) box11714_3_gram2 box11714_3_gram9
private theorem box11714_3_gram1_checked : box11714_3_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_3_gram1_run box11714_3_gram1_left_eq box11714_3_gram1_right_eq box11714_3_gram2_checked box11714_3_gram9_checked

private def box11714_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram0_right.bind (run row11714Orientation.signs 14 0x91b46574b17474a963a9a4b7b98774a5a4959765746595647564a654))).map Grid.toRows)
private def box11714_3_gram12_run0 : Option (Grid 12) := box11714_3_gram12_run0Rows.map Grid.ofRows
private theorem box11714_3_gram12_run0_eq : (box11714_3_gram0_right.bind (run row11714Orientation.signs 14 0x91b46574b17474a963a9a4b7b98774a5a4959765746595647564a654)) = box11714_3_gram12_run0 := by decide +kernel

private theorem box11714_3_gram12_run : box11714_3_gram0_right.bind (run row11714Orientation.signs 14 0x91b46574b17474a963a9a4b7b98774a5a4959765746595647564a654) = box11714_3_gram12_run0 :=
  box11714_3_gram12_run0_eq

private def box11714_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram12_run0 0 0 5 9 (76049332053826) false).map Grid.toRows)
private def box11714_3_gram12_left : Option (Grid 12) := box11714_3_gram12_leftRows.map Grid.ofRows
private theorem box11714_3_gram12_left_eq : splitChild? row11714Orientation.signs box11714_3_gram12_run0 0 0 5 9 (76049332053826) false = box11714_3_gram12_left := by decide +kernel

private def box11714_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_3_gram12_run0 0 0 5 9 (76049332053826) true).map Grid.toRows)
private def box11714_3_gram12_right : Option (Grid 12) := box11714_3_gram12_rightRows.map Grid.ofRows
private theorem box11714_3_gram12_right_eq : splitChild? row11714Orientation.signs box11714_3_gram12_run0 0 0 5 9 (76049332053826) true = box11714_3_gram12_right := by decide +kernel

private def box11714_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram12_left.bind (run row11714Orientation.signs 32 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a4956395829593759765b26591b495a4a1946574b17475645364536232412130432074a942a986a763a7a4956395976595a4a654536232414031432042a9a4954031))).map Grid.toRows)
private def box11714_3_gram13_run0 : Option (Grid 12) := box11714_3_gram13_run0Rows.map Grid.ofRows
private theorem box11714_3_gram13_run0_eq : (box11714_3_gram12_left.bind (run row11714Orientation.signs 32 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a4956395829593759765b26591b495a4a1946574b17475645364536232412130432074a942a986a763a7a4956395976595a4a654536232414031432042a9a4954031)) = box11714_3_gram13_run0 := by decide +kernel

private def box11714_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram13_run0.bind (run row11714Orientation.signs 28 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a495))).map Grid.toRows)
private def box11714_3_gram13_run32 : Option (Grid 12) := box11714_3_gram13_run32Rows.map Grid.ofRows
private theorem box11714_3_gram13_run32_eq : (box11714_3_gram13_run0.bind (run row11714Orientation.signs 28 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a495)) = box11714_3_gram13_run32 := by decide +kernel

private theorem box11714_3_gram13_run : box11714_3_gram12_left.bind (run row11714Orientation.signs 60 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a4956395829593759765b26591b495a4a1946574b17475645364536232412130432074a942a986a763a7a4956395976595a4a654536232414031432042a9a4954031) = box11714_3_gram13_run32 :=
  run_from_eq row11714Orientation.signs 32 28 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a4956395829593759765b26591b495a4a1946574b17475645364536232412130432074a942a986a763a7a4956395976595a4a654536232414031432042a9a4954031 box11714_3_gram13_run0_eq (box11714_3_gram13_run32_eq)

def box11714_3_gram13 : Tree 12 := .close 60 0x836286526352857182312130321021a882b68695b26595a4a194657451745173875381a25362a13291323241213074a985b682b68695a4956395829593759765b26591b495a4a1946574b17475645364536232412130432074a942a986a763a7a4956395976595a4a654536232414031432042a9a4954031
private theorem box11714_3_gram13_checked : box11714_3_gram13.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box11714_3_gram13_run (by decide +kernel)

private def box11714_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_3_gram12_right.bind (run row11714Orientation.signs 3 0x879686959765))).map Grid.toRows)
private def box11714_3_gram14_run0 : Option (Grid 12) := box11714_3_gram14_run0Rows.map Grid.ofRows
private theorem box11714_3_gram14_run0_eq : (box11714_3_gram12_right.bind (run row11714Orientation.signs 3 0x879686959765)) = box11714_3_gram14_run0 := by decide +kernel

private theorem box11714_3_gram14_run : box11714_3_gram12_right.bind (run row11714Orientation.signs 3 0x879686959765) = box11714_3_gram14_run0 :=
  box11714_3_gram14_run0_eq

def box11714_3_gram14 : Tree 12 := .close 3 0x879686959765
private theorem box11714_3_gram14_checked : box11714_3_gram14.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box11714_3_gram14_run (by decide +kernel)

def box11714_3_gram12 : Tree 12 := .split 14 0x91b46574b17474a963a9a4b7b98774a5a4959765746595647564a654 5 9 (76049332053826) box11714_3_gram13 box11714_3_gram14
private theorem box11714_3_gram12_checked : box11714_3_gram12.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11714_3_gram12_run box11714_3_gram12_left_eq box11714_3_gram12_right_eq box11714_3_gram13_checked box11714_3_gram14_checked

def box11714_3_gram0 : Tree 12 := .split 23 0x85b7ba8774a5b2a52130321087ba75ba75a885b7ba87a387a4b5b1732130321087ba75a8ba87213087baba8787a3 5 6 (111046945961443) box11714_3_gram1 box11714_3_gram12
private theorem box11714_3_gram0_checked : box11714_3_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_3_start = true :=
  Tree.checkToFrom_split_eq box11714_3_gram0_run box11714_3_gram0_left_eq box11714_3_gram0_right_eq box11714_3_gram1_checked box11714_3_gram12_checked

def box11714_3 : CoherenceTree 12 := .box box11714_3_gram0

theorem box11714_3_checked : box11714_3.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box11714_3_gram0)
    box11714_3_start_eq box11714_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
