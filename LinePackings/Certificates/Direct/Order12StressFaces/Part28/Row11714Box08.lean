module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11714_8_start : Option (Grid 12) := box11714_8_startRows.map Grid.ofRows
private theorem box11714_8_start_eq : (some (angleStart row11714Pattern row11714Cuts (206743370393976, 207112806300908))) = box11714_8_start := by decide +kernel

private def box11714_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_start.bind (run row11714Orientation.signs 32 0xb183a08370838173a07387baba87b387a387a4b574b582b5b2a5321087ba75a8b3a885b7a3b7ba8774a57083b17387ba85ba75ba75a885b7ba87a4b5ba7587a3))).map Grid.toRows)
private def box11714_8_gram0_run0 : Option (Grid 12) := box11714_8_gram0_run0Rows.map Grid.ofRows
private theorem box11714_8_gram0_run0_eq : (box11714_8_start.bind (run row11714Orientation.signs 32 0xb183a08370838173a07387baba87b387a387a4b574b582b5b2a5321087ba75a8b3a885b7a3b7ba8774a57083b17387ba85ba75ba75a885b7ba87a4b5ba7587a3)) = box11714_8_gram0_run0 := by decide +kernel

private theorem box11714_8_gram0_run : box11714_8_start.bind (run row11714Orientation.signs 32 0xb183a08370838173a07387baba87b387a387a4b574b582b5b2a5321087ba75a8b3a885b7a3b7ba8774a57083b17387ba85ba75ba75a885b7ba87a4b5ba7587a3) = box11714_8_gram0_run0 :=
  box11714_8_gram0_run0_eq

private def box11714_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram0_run0 0 0 5 9 (108588317855251) false).map Grid.toRows)
private def box11714_8_gram0_left : Option (Grid 12) := box11714_8_gram0_leftRows.map Grid.ofRows
private theorem box11714_8_gram0_left_eq : splitChild? row11714Orientation.signs box11714_8_gram0_run0 0 0 5 9 (108588317855251) false = box11714_8_gram0_left := by decide +kernel

private def box11714_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram0_run0 0 0 5 9 (108588317855251) true).map Grid.toRows)
private def box11714_8_gram0_right : Option (Grid 12) := box11714_8_gram0_rightRows.map Grid.ofRows
private theorem box11714_8_gram0_right_eq : splitChild? row11714Orientation.signs box11714_8_gram0_run0 0 0 5 9 (108588317855251) true = box11714_8_gram0_right := by decide +kernel

private def box11714_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram0_left.bind (run row11714Orientation.signs 4 0x74ba42baa4958295))).map Grid.toRows)
private def box11714_8_gram1_run0 : Option (Grid 12) := box11714_8_gram1_run0Rows.map Grid.ofRows
private theorem box11714_8_gram1_run0_eq : (box11714_8_gram0_left.bind (run row11714Orientation.signs 4 0x74ba42baa4958295)) = box11714_8_gram1_run0 := by decide +kernel

private theorem box11714_8_gram1_run : box11714_8_gram0_left.bind (run row11714Orientation.signs 4 0x74ba42baa4958295) = box11714_8_gram1_run0 :=
  box11714_8_gram1_run0_eq

private def box11714_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram1_run0 0 0 5 6 (88705680657007) false).map Grid.toRows)
private def box11714_8_gram1_left : Option (Grid 12) := box11714_8_gram1_leftRows.map Grid.ofRows
private theorem box11714_8_gram1_left_eq : splitChild? row11714Orientation.signs box11714_8_gram1_run0 0 0 5 6 (88705680657007) false = box11714_8_gram1_left := by decide +kernel

private def box11714_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram1_run0 0 0 5 6 (88705680657007) true).map Grid.toRows)
private def box11714_8_gram1_right : Option (Grid 12) := box11714_8_gram1_rightRows.map Grid.ofRows
private theorem box11714_8_gram1_right_eq : splitChild? row11714Orientation.signs box11714_8_gram1_run0 0 0 5 6 (88705680657007) true = box11714_8_gram1_right := by decide +kernel

private def box11714_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram1_left.bind (run row11714Orientation.signs 2 0x7465b265))).map Grid.toRows)
private def box11714_8_gram2_run0 : Option (Grid 12) := box11714_8_gram2_run0Rows.map Grid.ofRows
private theorem box11714_8_gram2_run0_eq : (box11714_8_gram1_left.bind (run row11714Orientation.signs 2 0x7465b265)) = box11714_8_gram2_run0 := by decide +kernel

private theorem box11714_8_gram2_run : box11714_8_gram1_left.bind (run row11714Orientation.signs 2 0x7465b265) = box11714_8_gram2_run0 :=
  box11714_8_gram2_run0_eq

private def box11714_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram2_run0 0 0 5 9 (65409676126671) false).map Grid.toRows)
private def box11714_8_gram2_left : Option (Grid 12) := box11714_8_gram2_leftRows.map Grid.ofRows
private theorem box11714_8_gram2_left_eq : splitChild? row11714Orientation.signs box11714_8_gram2_run0 0 0 5 9 (65409676126671) false = box11714_8_gram2_left := by decide +kernel

private def box11714_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram2_run0 0 0 5 9 (65409676126671) true).map Grid.toRows)
private def box11714_8_gram2_right : Option (Grid 12) := box11714_8_gram2_rightRows.map Grid.ofRows
private theorem box11714_8_gram2_right_eq : splitChild? row11714Orientation.signs box11714_8_gram2_run0 0 0 5 9 (65409676126671) true = box11714_8_gram2_right := by decide +kernel

private def box11714_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram2_left.bind (run row11714Orientation.signs 2 0xa954a495))).map Grid.toRows)
private def box11714_8_gram3_run0 : Option (Grid 12) := box11714_8_gram3_run0Rows.map Grid.ofRows
private theorem box11714_8_gram3_run0_eq : (box11714_8_gram2_left.bind (run row11714Orientation.signs 2 0xa954a495)) = box11714_8_gram3_run0 := by decide +kernel

private theorem box11714_8_gram3_run : box11714_8_gram2_left.bind (run row11714Orientation.signs 2 0xa954a495) = box11714_8_gram3_run0 :=
  box11714_8_gram3_run0_eq

def box11714_8_gram3 : Tree 12 := .close 2 0xa954a495
private theorem box11714_8_gram3_checked : box11714_8_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_8_gram3_run (by decide +kernel)

private def box11714_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram2_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b174324140312130432042baa4954031))).map Grid.toRows)
private def box11714_8_gram4_run0 : Option (Grid 12) := box11714_8_gram4_run0Rows.map Grid.ofRows
private theorem box11714_8_gram4_run0_eq : (box11714_8_gram2_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b174324140312130432042baa4954031)) = box11714_8_gram4_run0 := by decide +kernel

private theorem box11714_8_gram4_run : box11714_8_gram2_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b174324140312130432042baa4954031) = box11714_8_gram4_run0 :=
  box11714_8_gram4_run0_eq

private def box11714_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram4_run0 0 0 5 6 (55468357527549) false).map Grid.toRows)
private def box11714_8_gram4_left : Option (Grid 12) := box11714_8_gram4_leftRows.map Grid.ofRows
private theorem box11714_8_gram4_left_eq : splitChild? row11714Orientation.signs box11714_8_gram4_run0 0 0 5 6 (55468357527549) false = box11714_8_gram4_left := by decide +kernel

private def box11714_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram4_run0 0 0 5 6 (55468357527549) true).map Grid.toRows)
private def box11714_8_gram4_right : Option (Grid 12) := box11714_8_gram4_rightRows.map Grid.ofRows
private theorem box11714_8_gram4_right_eq : splitChild? row11714Orientation.signs box11714_8_gram4_run0 0 0 5 6 (55468357527549) true = box11714_8_gram4_right := by decide +kernel

private def box11714_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram4_left.bind (run row11714Orientation.signs 1 0xb652))).map Grid.toRows)
private def box11714_8_gram5_run0 : Option (Grid 12) := box11714_8_gram5_run0Rows.map Grid.ofRows
private theorem box11714_8_gram5_run0_eq : (box11714_8_gram4_left.bind (run row11714Orientation.signs 1 0xb652)) = box11714_8_gram5_run0 := by decide +kernel

private theorem box11714_8_gram5_run : box11714_8_gram4_left.bind (run row11714Orientation.signs 1 0xb652) = box11714_8_gram5_run0 :=
  box11714_8_gram5_run0_eq

def box11714_8_gram5 : Tree 12 := .close 1 0xb652
private theorem box11714_8_gram5_checked : box11714_8_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_8_gram5_run (by decide +kernel)

private def box11714_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram4_right.bind (run row11714Orientation.signs 32 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a23241403121304320a3b793655394a194b3a2b0623241403121304320936591b460a2a0825362324140312130432082bab987a68763878695976542653241403121304320))).map Grid.toRows)
private def box11714_8_gram6_run0 : Option (Grid 12) := box11714_8_gram6_run0Rows.map Grid.ofRows
private theorem box11714_8_gram6_run0_eq : (box11714_8_gram4_right.bind (run row11714Orientation.signs 32 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a23241403121304320a3b793655394a194b3a2b0623241403121304320936591b460a2a0825362324140312130432082bab987a68763878695976542653241403121304320)) = box11714_8_gram6_run0 := by decide +kernel

private def box11714_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram6_run0.bind (run row11714Orientation.signs 32 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a232414031))).map Grid.toRows)
private def box11714_8_gram6_run32 : Option (Grid 12) := box11714_8_gram6_run32Rows.map Grid.ofRows
private theorem box11714_8_gram6_run32_eq : (box11714_8_gram6_run0.bind (run row11714Orientation.signs 32 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a232414031)) = box11714_8_gram6_run32 := by decide +kernel

private def box11714_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram6_run32.bind (run row11714Orientation.signs 13 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130))).map Grid.toRows)
private def box11714_8_gram6_run64 : Option (Grid 12) := box11714_8_gram6_run64Rows.map Grid.ofRows
private theorem box11714_8_gram6_run64_eq : (box11714_8_gram6_run32.bind (run row11714Orientation.signs 13 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130)) = box11714_8_gram6_run64 := by decide +kernel

private theorem box11714_8_gram6_run : box11714_8_gram4_right.bind (run row11714Orientation.signs 77 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a23241403121304320a3b793655394a194b3a2b0623241403121304320936591b460a2a0825362324140312130432082bab987a68763878695976542653241403121304320) = box11714_8_gram6_run64 :=
  run_from_eq row11714Orientation.signs 32 45 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a23241403121304320a3b793655394a194b3a2b0623241403121304320936591b460a2a0825362324140312130432082bab987a68763878695976542653241403121304320 box11714_8_gram6_run0_eq (run_from_eq row11714Orientation.signs 32 13 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a232414031 box11714_8_gram6_run32_eq (box11714_8_gram6_run64_eq))

def box11714_8_gram6 : Tree 12 := .close 77 0xb1a8a1b781b7b1a7ba87a1b4b783b183a873b3a287a1a3212130321021a881a7a187a1b4a19481a2913232412140a1302130431040b7a0b470b4a19491a2b0a232412130b0a8a1b7b187a08793655394b183a073b3a23241403121304320a3b793655394a194b3a2b0623241403121304320936591b460a2a0825362324140312130432082bab987a68763878695976542653241403121304320
private theorem box11714_8_gram6_checked : box11714_8_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box11714_8_gram6_run (by decide +kernel)

def box11714_8_gram4 : Tree 12 := .split 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b174324140312130432042baa4954031 5 6 (55468357527549) box11714_8_gram5 box11714_8_gram6
private theorem box11714_8_gram4_checked : box11714_8_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_8_gram4_run box11714_8_gram4_left_eq box11714_8_gram4_right_eq box11714_8_gram5_checked box11714_8_gram6_checked

def box11714_8_gram2 : Tree 12 := .split 2 0x7465b265 5 9 (65409676126671) box11714_8_gram3 box11714_8_gram4
private theorem box11714_8_gram2_checked : box11714_8_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_8_gram2_run box11714_8_gram2_left_eq box11714_8_gram2_right_eq box11714_8_gram3_checked box11714_8_gram4_checked

private def box11714_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram1_right.bind (run row11714Orientation.signs 10 0x6574a082403182ba82b6746586a786957564a654))).map Grid.toRows)
private def box11714_8_gram7_run0 : Option (Grid 12) := box11714_8_gram7_run0Rows.map Grid.ofRows
private theorem box11714_8_gram7_run0_eq : (box11714_8_gram1_right.bind (run row11714Orientation.signs 10 0x6574a082403182ba82b6746586a786957564a654)) = box11714_8_gram7_run0 := by decide +kernel

private theorem box11714_8_gram7_run : box11714_8_gram1_right.bind (run row11714Orientation.signs 10 0x6574a082403182ba82b6746586a786957564a654) = box11714_8_gram7_run0 :=
  box11714_8_gram7_run0_eq

private def box11714_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram7_run0 0 0 5 9 (65409676126671) false).map Grid.toRows)
private def box11714_8_gram7_left : Option (Grid 12) := box11714_8_gram7_leftRows.map Grid.ofRows
private theorem box11714_8_gram7_left_eq : splitChild? row11714Orientation.signs box11714_8_gram7_run0 0 0 5 9 (65409676126671) false = box11714_8_gram7_left := by decide +kernel

private def box11714_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_8_gram7_run0 0 0 5 9 (65409676126671) true).map Grid.toRows)
private def box11714_8_gram7_right : Option (Grid 12) := box11714_8_gram7_rightRows.map Grid.ofRows
private theorem box11714_8_gram7_right_eq : splitChild? row11714Orientation.signs box11714_8_gram7_run0 0 0 5 9 (65409676126671) true = box11714_8_gram7_right := by decide +kernel

private def box11714_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram7_left.bind (run row11714Orientation.signs 2 0xa954a495))).map Grid.toRows)
private def box11714_8_gram8_run0 : Option (Grid 12) := box11714_8_gram8_run0Rows.map Grid.ofRows
private theorem box11714_8_gram8_run0_eq : (box11714_8_gram7_left.bind (run row11714Orientation.signs 2 0xa954a495)) = box11714_8_gram8_run0 := by decide +kernel

private theorem box11714_8_gram8_run : box11714_8_gram7_left.bind (run row11714Orientation.signs 2 0xa954a495) = box11714_8_gram8_run0 :=
  box11714_8_gram8_run0_eq

def box11714_8_gram8 : Tree 12 := .close 2 0xa954a495
private theorem box11714_8_gram8_checked : box11714_8_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box11714_8_gram8_run (by decide +kernel)

private def box11714_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram7_right.bind (run row11714Orientation.signs 32 0xb087b7968796869570857564b0a3b3a2a08250828562b0625062605282a032a0a28074a964a997b860a886a7ba87b987a687b387a087508785b682b6879686959765b952324121304320))).map Grid.toRows)
private def box11714_8_gram9_run0 : Option (Grid 12) := box11714_8_gram9_run0Rows.map Grid.ofRows
private theorem box11714_8_gram9_run0_eq : (box11714_8_gram7_right.bind (run row11714Orientation.signs 32 0xb087b7968796869570857564b0a3b3a2a08250828562b0625062605282a032a0a28074a964a997b860a886a7ba87b987a687b387a087508785b682b6879686959765b952324121304320)) = box11714_8_gram9_run0 := by decide +kernel

private def box11714_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram9_run0.bind (run row11714Orientation.signs 5 0xb087b796879686957085))).map Grid.toRows)
private def box11714_8_gram9_run32 : Option (Grid 12) := box11714_8_gram9_run32Rows.map Grid.ofRows
private theorem box11714_8_gram9_run32_eq : (box11714_8_gram9_run0.bind (run row11714Orientation.signs 5 0xb087b796879686957085)) = box11714_8_gram9_run32 := by decide +kernel

private theorem box11714_8_gram9_run : box11714_8_gram7_right.bind (run row11714Orientation.signs 37 0xb087b7968796869570857564b0a3b3a2a08250828562b0625062605282a032a0a28074a964a997b860a886a7ba87b987a687b387a087508785b682b6879686959765b952324121304320) = box11714_8_gram9_run32 :=
  run_from_eq row11714Orientation.signs 32 5 0xb087b7968796869570857564b0a3b3a2a08250828562b0625062605282a032a0a28074a964a997b860a886a7ba87b987a687b387a087508785b682b6879686959765b952324121304320 box11714_8_gram9_run0_eq (box11714_8_gram9_run32_eq)

def box11714_8_gram9 : Tree 12 := .close 37 0xb087b7968796869570857564b0a3b3a2a08250828562b0625062605282a032a0a28074a964a997b860a886a7ba87b987a687b387a087508785b682b6879686959765b952324121304320
private theorem box11714_8_gram9_checked : box11714_8_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11714_8_gram9_run (by decide +kernel)

def box11714_8_gram7 : Tree 12 := .split 10 0x6574a082403182ba82b6746586a786957564a654 5 9 (65409676126671) box11714_8_gram8 box11714_8_gram9
private theorem box11714_8_gram7_checked : box11714_8_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_8_gram7_run box11714_8_gram7_left_eq box11714_8_gram7_right_eq box11714_8_gram8_checked box11714_8_gram9_checked

def box11714_8_gram1 : Tree 12 := .split 4 0x74ba42baa4958295 5 6 (88705680657007) box11714_8_gram2 box11714_8_gram7
private theorem box11714_8_gram1_checked : box11714_8_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_8_gram1_run box11714_8_gram1_left_eq box11714_8_gram1_right_eq box11714_8_gram2_checked box11714_8_gram7_checked

private def box11714_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_8_gram0_right.bind (run row11714Orientation.signs 18 0x519771855194915475a991b75187b1748592958274a997b8b98782b6869582959765b952))).map Grid.toRows)
private def box11714_8_gram10_run0 : Option (Grid 12) := box11714_8_gram10_run0Rows.map Grid.ofRows
private theorem box11714_8_gram10_run0_eq : (box11714_8_gram0_right.bind (run row11714Orientation.signs 18 0x519771855194915475a991b75187b1748592958274a997b8b98782b6869582959765b952)) = box11714_8_gram10_run0 := by decide +kernel

private theorem box11714_8_gram10_run : box11714_8_gram0_right.bind (run row11714Orientation.signs 18 0x519771855194915475a991b75187b1748592958274a997b8b98782b6869582959765b952) = box11714_8_gram10_run0 :=
  box11714_8_gram10_run0_eq

def box11714_8_gram10 : Tree 12 := .close 18 0x519771855194915475a991b75187b1748592958274a997b8b98782b6869582959765b952
private theorem box11714_8_gram10_checked : box11714_8_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11714_8_gram10_run (by decide +kernel)

def box11714_8_gram0 : Tree 12 := .split 32 0xb183a08370838173a07387baba87b387a387a4b574b582b5b2a5321087ba75a8b3a885b7a3b7ba8774a57083b17387ba85ba75ba75a885b7ba87a4b5ba7587a3 5 9 (108588317855251) box11714_8_gram1 box11714_8_gram10
private theorem box11714_8_gram0_checked : box11714_8_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_8_start = true :=
  Tree.checkToFrom_split_eq box11714_8_gram0_run box11714_8_gram0_left_eq box11714_8_gram0_right_eq box11714_8_gram1_checked box11714_8_gram10_checked

def box11714_8 : CoherenceTree 12 := .box box11714_8_gram0

theorem box11714_8_checked : box11714_8.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11714_8_gram0)
    box11714_8_start_eq box11714_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
