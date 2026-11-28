module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11714_2_start : Option (Grid 12) := box11714_2_startRows.map Grid.ofRows
private theorem box11714_2_start_eq : (some (angleStart row11714Pattern row11714Cuts (204526754952379, 204896190859312))) = box11714_2_start := by decide +kernel

private def box11714_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_start.bind (run row11714Orientation.signs 19 0xba87a38781732130321087ba75ba75a885b7b3a7ba87a3872130321087ba75a8ba87213087a3))).map Grid.toRows)
private def box11714_2_gram0_run0 : Option (Grid 12) := box11714_2_gram0_run0Rows.map Grid.ofRows
private theorem box11714_2_gram0_run0_eq : (box11714_2_start.bind (run row11714Orientation.signs 19 0xba87a38781732130321087ba75ba75a885b7b3a7ba87a3872130321087ba75a8ba87213087a3)) = box11714_2_gram0_run0 := by decide +kernel

private theorem box11714_2_gram0_run : box11714_2_start.bind (run row11714Orientation.signs 19 0xba87a38781732130321087ba75ba75a885b7b3a7ba87a3872130321087ba75a8ba87213087a3) = box11714_2_gram0_run0 :=
  box11714_2_gram0_run0_eq

private def box11714_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram0_run0 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box11714_2_gram0_left : Option (Grid 12) := box11714_2_gram0_leftRows.map Grid.ofRows
private theorem box11714_2_gram0_left_eq : splitChild? row11714Orientation.signs box11714_2_gram0_run0 0 0 5 6 (110324860391599) false = box11714_2_gram0_left := by decide +kernel

private def box11714_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram0_run0 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box11714_2_gram0_right : Option (Grid 12) := box11714_2_gram0_rightRows.map Grid.ofRows
private theorem box11714_2_gram0_right_eq : splitChild? row11714Orientation.signs box11714_2_gram0_run0 0 0 5 6 (110324860391599) true = box11714_2_gram0_right := by decide +kernel

private def box11714_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram0_left.bind (run row11714Orientation.signs 3 0x42b6a4b5b265))).map Grid.toRows)
private def box11714_2_gram1_run0 : Option (Grid 12) := box11714_2_gram1_run0Rows.map Grid.ofRows
private theorem box11714_2_gram1_run0_eq : (box11714_2_gram0_left.bind (run row11714Orientation.signs 3 0x42b6a4b5b265)) = box11714_2_gram1_run0 := by decide +kernel

private theorem box11714_2_gram1_run : box11714_2_gram0_left.bind (run row11714Orientation.signs 3 0x42b6a4b5b265) = box11714_2_gram1_run0 :=
  box11714_2_gram1_run0_eq

private def box11714_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram1_run0 0 0 5 9 (110324860391599) false).map Grid.toRows)
private def box11714_2_gram1_left : Option (Grid 12) := box11714_2_gram1_leftRows.map Grid.ofRows
private theorem box11714_2_gram1_left_eq : splitChild? row11714Orientation.signs box11714_2_gram1_run0 0 0 5 9 (110324860391599) false = box11714_2_gram1_left := by decide +kernel

private def box11714_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram1_run0 0 0 5 9 (110324860391599) true).map Grid.toRows)
private def box11714_2_gram1_right : Option (Grid 12) := box11714_2_gram1_rightRows.map Grid.ofRows
private theorem box11714_2_gram1_right_eq : splitChild? row11714Orientation.signs box11714_2_gram1_run0 0 0 5 9 (110324860391599) true = box11714_2_gram1_right := by decide +kernel

private def box11714_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram1_left.bind (run row11714Orientation.signs 2 0x403174a5))).map Grid.toRows)
private def box11714_2_gram2_run0 : Option (Grid 12) := box11714_2_gram2_run0Rows.map Grid.ofRows
private theorem box11714_2_gram2_run0_eq : (box11714_2_gram1_left.bind (run row11714Orientation.signs 2 0x403174a5)) = box11714_2_gram2_run0 := by decide +kernel

private theorem box11714_2_gram2_run : box11714_2_gram1_left.bind (run row11714Orientation.signs 2 0x403174a5) = box11714_2_gram2_run0 :=
  box11714_2_gram2_run0_eq

private def box11714_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram2_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box11714_2_gram2_left : Option (Grid 12) := box11714_2_gram2_leftRows.map Grid.ofRows
private theorem box11714_2_gram2_left_eq : splitChild? row11714Orientation.signs box11714_2_gram2_run0 0 0 5 6 (63039195157742) false = box11714_2_gram2_left := by decide +kernel

private def box11714_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram2_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box11714_2_gram2_right : Option (Grid 12) := box11714_2_gram2_rightRows.map Grid.ofRows
private theorem box11714_2_gram2_right_eq : splitChild? row11714Orientation.signs box11714_2_gram2_run0 0 0 5 6 (63039195157742) true = box11714_2_gram2_right := by decide +kernel

private def box11714_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram2_left.bind (run row11714Orientation.signs 32 0xb78387b0b340432070b4b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320))).map Grid.toRows)
private def box11714_2_gram3_run0 : Option (Grid 12) := box11714_2_gram3_run0Rows.map Grid.ofRows
private theorem box11714_2_gram3_run0_eq : (box11714_2_gram2_left.bind (run row11714Orientation.signs 32 0xb78387b0b340432070b4b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320)) = box11714_2_gram3_run0 := by decide +kernel

private theorem box11714_2_gram3_run : box11714_2_gram2_left.bind (run row11714Orientation.signs 32 0xb78387b0b340432070b4b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320) = box11714_2_gram3_run0 :=
  box11714_2_gram3_run0_eq

def box11714_2_gram3 : Tree 12 := .close 32 0xb78387b0b340432070b4b062605250423241403140212140213043207465b265426565b23241403121304320b265426565b232414031432042b6b26540314320
private theorem box11714_2_gram3_checked : box11714_2_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_2_gram3_run (by decide +kernel)

private def box11714_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram2_right.bind (run row11714Orientation.signs 8 0x32414031432042b6b265536440314320))).map Grid.toRows)
private def box11714_2_gram4_run0 : Option (Grid 12) := box11714_2_gram4_run0Rows.map Grid.ofRows
private theorem box11714_2_gram4_run0_eq : (box11714_2_gram2_right.bind (run row11714Orientation.signs 8 0x32414031432042b6b265536440314320)) = box11714_2_gram4_run0 := by decide +kernel

private theorem box11714_2_gram4_run : box11714_2_gram2_right.bind (run row11714Orientation.signs 8 0x32414031432042b6b265536440314320) = box11714_2_gram4_run0 :=
  box11714_2_gram4_run0_eq

private def box11714_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram4_run0 0 0 5 9 (63039195157742) false).map Grid.toRows)
private def box11714_2_gram4_left : Option (Grid 12) := box11714_2_gram4_leftRows.map Grid.ofRows
private theorem box11714_2_gram4_left_eq : splitChild? row11714Orientation.signs box11714_2_gram4_run0 0 0 5 9 (63039195157742) false = box11714_2_gram4_left := by decide +kernel

private def box11714_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram4_run0 0 0 5 9 (63039195157742) true).map Grid.toRows)
private def box11714_2_gram4_right : Option (Grid 12) := box11714_2_gram4_rightRows.map Grid.ofRows
private theorem box11714_2_gram4_right_eq : splitChild? row11714Orientation.signs box11714_2_gram4_run0 0 0 5 9 (63039195157742) true = box11714_2_gram4_right := by decide +kernel

private def box11714_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram4_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142a132324121402130432086a782b6a6958695a495429595a4a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320))).map Grid.toRows)
private def box11714_2_gram5_run0 : Option (Grid 12) := box11714_2_gram5_run0Rows.map Grid.ofRows
private theorem box11714_2_gram5_run0_eq : (box11714_2_gram4_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142a132324121402130432086a782b6a6958695a495429595a4a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320)) = box11714_2_gram5_run0 := by decide +kernel

private def box11714_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram5_run0.bind (run row11714Orientation.signs 15 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142))).map Grid.toRows)
private def box11714_2_gram5_run32 : Option (Grid 12) := box11714_2_gram5_run32Rows.map Grid.ofRows
private theorem box11714_2_gram5_run32_eq : (box11714_2_gram5_run0.bind (run row11714Orientation.signs 15 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142)) = box11714_2_gram5_run32 := by decide +kernel

private theorem box11714_2_gram5_run : box11714_2_gram4_left.bind (run row11714Orientation.signs 47 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142a132324121402130432086a782b6a6958695a495429595a4a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320) = box11714_2_gram5_run32 :=
  run_from_eq row11714Orientation.signs 32 15 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142a132324121402130432086a782b6a6958695a495429595a4a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320 box11714_2_gram5_run0_eq (box11714_2_gram5_run32_eq)

def box11714_2_gram5 : Tree 12 := .close 47 0xa87387a1a3212130321021a882b68695a29595a4a19491a281a291525142a132324121402130432086a782b6a6958695a495429595a4a154324140312130432086a7a695a495429595a4324140312130432042a9a4953241403121304320
private theorem box11714_2_gram5_checked : box11714_2_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_2_gram5_run (by decide +kernel)

private def box11714_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram4_right.bind (run row11714Orientation.signs 32 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432074a982b68695a49597653241403121304320))).map Grid.toRows)
private def box11714_2_gram6_run0 : Option (Grid 12) := box11714_2_gram6_run0Rows.map Grid.ofRows
private theorem box11714_2_gram6_run0_eq : (box11714_2_gram4_right.bind (run row11714Orientation.signs 32 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432074a982b68695a49597653241403121304320)) = box11714_2_gram6_run0 := by decide +kernel

private def box11714_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram6_run0.bind (run row11714Orientation.signs 9 0x324140312130432032414031213043203241))).map Grid.toRows)
private def box11714_2_gram6_run32 : Option (Grid 12) := box11714_2_gram6_run32Rows.map Grid.ofRows
private theorem box11714_2_gram6_run32_eq : (box11714_2_gram6_run0.bind (run row11714Orientation.signs 9 0x324140312130432032414031213043203241)) = box11714_2_gram6_run32 := by decide +kernel

private theorem box11714_2_gram6_run : box11714_2_gram4_right.bind (run row11714Orientation.signs 41 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432074a982b68695a49597653241403121304320) = box11714_2_gram6_run32 :=
  run_from_eq row11714Orientation.signs 32 9 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432074a982b68695a49597653241403121304320 box11714_2_gram6_run0_eq (box11714_2_gram6_run32_eq)

private def box11714_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram6_run32 0 0 5 6 (86682027774670) false).map Grid.toRows)
private def box11714_2_gram6_left : Option (Grid 12) := box11714_2_gram6_leftRows.map Grid.ofRows
private theorem box11714_2_gram6_left_eq : splitChild? row11714Orientation.signs box11714_2_gram6_run32 0 0 5 6 (86682027774670) false = box11714_2_gram6_left := by decide +kernel

private def box11714_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram6_run32 0 0 5 6 (86682027774670) true).map Grid.toRows)
private def box11714_2_gram6_right : Option (Grid 12) := box11714_2_gram6_rightRows.map Grid.ofRows
private theorem box11714_2_gram6_right_eq : splitChild? row11714Orientation.signs box11714_2_gram6_run32 0 0 5 6 (86682027774670) true = box11714_2_gram6_right := by decide +kernel

private def box11714_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram6_left.bind (run row11714Orientation.signs 32 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b45394a054b0436043b3a26392b0625042603232414031402121304320936553949364324140312130432032414031213043207465b26542653241403121304320))).map Grid.toRows)
private def box11714_2_gram7_run0 : Option (Grid 12) := box11714_2_gram7_run0Rows.map Grid.ofRows
private theorem box11714_2_gram7_run0_eq : (box11714_2_gram6_left.bind (run row11714Orientation.signs 32 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b45394a054b0436043b3a26392b0625042603232414031402121304320936553949364324140312130432032414031213043207465b26542653241403121304320)) = box11714_2_gram7_run0 := by decide +kernel

private def box11714_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram7_run0.bind (run row11714Orientation.signs 32 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b4))).map Grid.toRows)
private def box11714_2_gram7_run32 : Option (Grid 12) := box11714_2_gram7_run32Rows.map Grid.ofRows
private theorem box11714_2_gram7_run32_eq : (box11714_2_gram7_run0.bind (run row11714Orientation.signs 32 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b4)) = box11714_2_gram7_run32 := by decide +kernel

private def box11714_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram7_run32.bind (run row11714Orientation.signs 32 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321))).map Grid.toRows)
private def box11714_2_gram7_run64 : Option (Grid 12) := box11714_2_gram7_run64Rows.map Grid.ofRows
private theorem box11714_2_gram7_run64_eq : (box11714_2_gram7_run32.bind (run row11714Orientation.signs 32 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321)) = box11714_2_gram7_run64 := by decide +kernel

private def box11714_2_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram7_run64.bind (run row11714Orientation.signs 1 0x8573))).map Grid.toRows)
private def box11714_2_gram7_run96 : Option (Grid 12) := box11714_2_gram7_run96Rows.map Grid.ofRows
private theorem box11714_2_gram7_run96_eq : (box11714_2_gram7_run64.bind (run row11714Orientation.signs 1 0x8573)) = box11714_2_gram7_run96 := by decide +kernel

private theorem box11714_2_gram7_run : box11714_2_gram6_left.bind (run row11714Orientation.signs 97 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b45394a054b0436043b3a26392b0625042603232414031402121304320936553949364324140312130432032414031213043207465b26542653241403121304320) = box11714_2_gram7_run96 :=
  run_from_eq row11714Orientation.signs 32 65 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b45394a054b0436043b3a26392b0625042603232414031402121304320936553949364324140312130432032414031213043207465b26542653241403121304320 box11714_2_gram7_run0_eq (run_from_eq row11714Orientation.signs 32 33 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b4 box11714_2_gram7_run32_eq (run_from_eq row11714Orientation.signs 32 1 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321 box11714_2_gram7_run64_eq (box11714_2_gram7_run96_eq)))

def box11714_2_gram7 : Tree 12 := .close 97 0x8573536287a175a1758187b085b0a130321021a8b0a8ba87a38785b682b68695a0b4a1945194637487a3a073704381a2b0625062a432a1329132857132414031a321402121407430a1302130432042109365a3b4a0b45394a1945194a0737043604363929382b0629132324182314031402121407430823021304320a3b7936570b45394a054b0436043b3a26392b0625042603232414031402121304320936553949364324140312130432032414031213043207465b26542653241403121304320
private theorem box11714_2_gram7_checked : box11714_2_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_2_gram7_run (by decide +kernel)

private def box11714_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram6_right.bind (run row11714Orientation.signs 23 0x82312130321021833241213081b782b6b174b183b1738173b3a23241432074a986a7879686959765b2654265a654))).map Grid.toRows)
private def box11714_2_gram8_run0 : Option (Grid 12) := box11714_2_gram8_run0Rows.map Grid.ofRows
private theorem box11714_2_gram8_run0_eq : (box11714_2_gram6_right.bind (run row11714Orientation.signs 23 0x82312130321021833241213081b782b6b174b183b1738173b3a23241432074a986a7879686959765b2654265a654)) = box11714_2_gram8_run0 := by decide +kernel

private theorem box11714_2_gram8_run : box11714_2_gram6_right.bind (run row11714Orientation.signs 23 0x82312130321021833241213081b782b6b174b183b1738173b3a23241432074a986a7879686959765b2654265a654) = box11714_2_gram8_run0 :=
  box11714_2_gram8_run0_eq

def box11714_2_gram8 : Tree 12 := .close 23 0x82312130321021833241213081b782b6b174b183b1738173b3a23241432074a986a7879686959765b2654265a654
private theorem box11714_2_gram8_checked : box11714_2_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_2_gram8_run (by decide +kernel)

def box11714_2_gram6 : Tree 12 := .split 41 0x3241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432074a982b68695a49597653241403121304320 5 6 (86682027774670) box11714_2_gram7 box11714_2_gram8
private theorem box11714_2_gram6_checked : box11714_2_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_2_gram6_run box11714_2_gram6_left_eq box11714_2_gram6_right_eq box11714_2_gram7_checked box11714_2_gram8_checked

def box11714_2_gram4 : Tree 12 := .split 8 0x32414031432042b6b265536440314320 5 9 (63039195157742) box11714_2_gram5 box11714_2_gram6
private theorem box11714_2_gram4_checked : box11714_2_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_2_gram4_run box11714_2_gram4_left_eq box11714_2_gram4_right_eq box11714_2_gram5_checked box11714_2_gram6_checked

def box11714_2_gram2 : Tree 12 := .split 2 0x403174a5 5 6 (63039195157742) box11714_2_gram3 box11714_2_gram4
private theorem box11714_2_gram2_checked : box11714_2_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_2_gram2_run box11714_2_gram2_left_eq box11714_2_gram2_right_eq box11714_2_gram3_checked box11714_2_gram4_checked

private def box11714_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram1_right.bind (run row11714Orientation.signs 13 0x72a88295859295824031432072b997b893b682b68695b9524031))).map Grid.toRows)
private def box11714_2_gram9_run0 : Option (Grid 12) := box11714_2_gram9_run0Rows.map Grid.ofRows
private theorem box11714_2_gram9_run0_eq : (box11714_2_gram1_right.bind (run row11714Orientation.signs 13 0x72a88295859295824031432072b997b893b682b68695b9524031)) = box11714_2_gram9_run0 := by decide +kernel

private theorem box11714_2_gram9_run : box11714_2_gram1_right.bind (run row11714Orientation.signs 13 0x72a88295859295824031432072b997b893b682b68695b9524031) = box11714_2_gram9_run0 :=
  box11714_2_gram9_run0_eq

private def box11714_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram9_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box11714_2_gram9_left : Option (Grid 12) := box11714_2_gram9_leftRows.map Grid.ofRows
private theorem box11714_2_gram9_left_eq : splitChild? row11714Orientation.signs box11714_2_gram9_run0 0 0 5 6 (63039195157742) false = box11714_2_gram9_left := by decide +kernel

private def box11714_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram9_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box11714_2_gram9_right : Option (Grid 12) := box11714_2_gram9_rightRows.map Grid.ofRows
private theorem box11714_2_gram9_right_eq : splitChild? row11714Orientation.signs box11714_2_gram9_run0 0 0 5 6 (63039195157742) true = box11714_2_gram9_right := by decide +kernel

private def box11714_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram9_left.bind (run row11714Orientation.signs 31 0xb197b187b1749154b183b1738173b39232412130432074a9b987b387518787968695b9659765746593654265539465b232414031432042b6b26540314320))).map Grid.toRows)
private def box11714_2_gram10_run0 : Option (Grid 12) := box11714_2_gram10_run0Rows.map Grid.ofRows
private theorem box11714_2_gram10_run0_eq : (box11714_2_gram9_left.bind (run row11714Orientation.signs 31 0xb197b187b1749154b183b1738173b39232412130432074a9b987b387518787968695b9659765746593654265539465b232414031432042b6b26540314320)) = box11714_2_gram10_run0 := by decide +kernel

private theorem box11714_2_gram10_run : box11714_2_gram9_left.bind (run row11714Orientation.signs 31 0xb197b187b1749154b183b1738173b39232412130432074a9b987b387518787968695b9659765746593654265539465b232414031432042b6b26540314320) = box11714_2_gram10_run0 :=
  box11714_2_gram10_run0_eq

def box11714_2_gram10 : Tree 12 := .close 31 0xb197b187b1749154b183b1738173b39232412130432074a9b987b387518787968695b9659765746593654265539465b232414031432042b6b26540314320
private theorem box11714_2_gram10_checked : box11714_2_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box11714_2_gram10_run (by decide +kernel)

private def box11714_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram9_right.bind (run row11714Orientation.signs 13 0x915491322130321093875187218782b687967596957686959765))).map Grid.toRows)
private def box11714_2_gram11_run0 : Option (Grid 12) := box11714_2_gram11_run0Rows.map Grid.ofRows
private theorem box11714_2_gram11_run0_eq : (box11714_2_gram9_right.bind (run row11714Orientation.signs 13 0x915491322130321093875187218782b687967596957686959765)) = box11714_2_gram11_run0 := by decide +kernel

private theorem box11714_2_gram11_run : box11714_2_gram9_right.bind (run row11714Orientation.signs 13 0x915491322130321093875187218782b687967596957686959765) = box11714_2_gram11_run0 :=
  box11714_2_gram11_run0_eq

def box11714_2_gram11 : Tree 12 := .close 13 0x915491322130321093875187218782b687967596957686959765
private theorem box11714_2_gram11_checked : box11714_2_gram11.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box11714_2_gram11_run (by decide +kernel)

def box11714_2_gram9 : Tree 12 := .split 13 0x72a88295859295824031432072b997b893b682b68695b9524031 5 6 (63039195157742) box11714_2_gram10 box11714_2_gram11
private theorem box11714_2_gram9_checked : box11714_2_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_2_gram9_run box11714_2_gram9_left_eq box11714_2_gram9_right_eq box11714_2_gram10_checked box11714_2_gram11_checked

def box11714_2_gram1 : Tree 12 := .split 3 0x42b6a4b5b265 5 9 (110324860391599) box11714_2_gram2 box11714_2_gram9
private theorem box11714_2_gram1_checked : box11714_2_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_2_gram1_run box11714_2_gram1_left_eq box11714_2_gram1_right_eq box11714_2_gram2_checked box11714_2_gram9_checked

private def box11714_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram0_right.bind (run row11714Orientation.signs 5 0x403143b7b2a597657465))).map Grid.toRows)
private def box11714_2_gram12_run0 : Option (Grid 12) := box11714_2_gram12_run0Rows.map Grid.ofRows
private theorem box11714_2_gram12_run0_eq : (box11714_2_gram0_right.bind (run row11714Orientation.signs 5 0x403143b7b2a597657465)) = box11714_2_gram12_run0 := by decide +kernel

private theorem box11714_2_gram12_run : box11714_2_gram0_right.bind (run row11714Orientation.signs 5 0x403143b7b2a597657465) = box11714_2_gram12_run0 :=
  box11714_2_gram12_run0_eq

private def box11714_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram12_run0 0 0 5 9 (77747045627367) false).map Grid.toRows)
private def box11714_2_gram12_left : Option (Grid 12) := box11714_2_gram12_leftRows.map Grid.ofRows
private theorem box11714_2_gram12_left_eq : splitChild? row11714Orientation.signs box11714_2_gram12_run0 0 0 5 9 (77747045627367) false = box11714_2_gram12_left := by decide +kernel

private def box11714_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_2_gram12_run0 0 0 5 9 (77747045627367) true).map Grid.toRows)
private def box11714_2_gram12_right : Option (Grid 12) := box11714_2_gram12_rightRows.map Grid.ofRows
private theorem box11714_2_gram12_right_eq : splitChild? row11714Orientation.signs box11714_2_gram12_run0 0 0 5 9 (77747045627367) true = box11714_2_gram12_right := by decide +kernel

private def box11714_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram12_left.bind (run row11714Orientation.signs 32 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a19432414031213043209765b26591b495a46574b174b173b3a2324140312130432074a942a986a7b987a49597657465b26595a46574a65432414031432074a942a9a495))).map Grid.toRows)
private def box11714_2_gram13_run0 : Option (Grid 12) := box11714_2_gram13_run0Rows.map Grid.ofRows
private theorem box11714_2_gram13_run0_eq : (box11714_2_gram12_left.bind (run row11714Orientation.signs 32 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a19432414031213043209765b26591b495a46574b174b173b3a2324140312130432074a942a986a7b987a49597657465b26595a46574a65432414031432074a942a9a495)) = box11714_2_gram13_run0 := by decide +kernel

private def box11714_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram13_run0.bind (run row11714Orientation.signs 28 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a1943241))).map Grid.toRows)
private def box11714_2_gram13_run32 : Option (Grid 12) := box11714_2_gram13_run32Rows.map Grid.ofRows
private theorem box11714_2_gram13_run32_eq : (box11714_2_gram13_run0.bind (run row11714Orientation.signs 28 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a1943241)) = box11714_2_gram13_run32 := by decide +kernel

private theorem box11714_2_gram13_run : box11714_2_gram12_left.bind (run row11714Orientation.signs 60 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a19432414031213043209765b26591b495a46574b174b173b3a2324140312130432074a942a986a7b987a49597657465b26595a46574a65432414031432074a942a9a495) = box11714_2_gram13_run32 :=
  run_from_eq row11714Orientation.signs 32 28 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a19432414031213043209765b26591b495a46574b174b173b3a2324140312130432074a942a986a7b987a49597657465b26595a46574a65432414031432074a942a9a495 box11714_2_gram13_run0_eq (box11714_2_gram13_run32_eq)

def box11714_2_gram13 : Tree 12 := .close 60 0x85b686b58695856282a12130321021a882b68695b26595a4a194657491a281a2a132324182302130432074a985b682b68695a495a19432414031213043209765b26591b495a46574b174b173b3a2324140312130432074a942a986a7b987a49597657465b26595a46574a65432414031432074a942a9a495
private theorem box11714_2_gram13_checked : box11714_2_gram13.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box11714_2_gram13_run (by decide +kernel)

private def box11714_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_2_gram12_right.bind (run row11714Orientation.signs 3 0x879686959765))).map Grid.toRows)
private def box11714_2_gram14_run0 : Option (Grid 12) := box11714_2_gram14_run0Rows.map Grid.ofRows
private theorem box11714_2_gram14_run0_eq : (box11714_2_gram12_right.bind (run row11714Orientation.signs 3 0x879686959765)) = box11714_2_gram14_run0 := by decide +kernel

private theorem box11714_2_gram14_run : box11714_2_gram12_right.bind (run row11714Orientation.signs 3 0x879686959765) = box11714_2_gram14_run0 :=
  box11714_2_gram14_run0_eq

def box11714_2_gram14 : Tree 12 := .close 3 0x879686959765
private theorem box11714_2_gram14_checked : box11714_2_gram14.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box11714_2_gram14_run (by decide +kernel)

def box11714_2_gram12 : Tree 12 := .split 5 0x403143b7b2a597657465 5 9 (77747045627367) box11714_2_gram13 box11714_2_gram14
private theorem box11714_2_gram12_checked : box11714_2_gram12.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11714_2_gram12_run box11714_2_gram12_left_eq box11714_2_gram12_right_eq box11714_2_gram13_checked box11714_2_gram14_checked

def box11714_2_gram0 : Tree 12 := .split 19 0xba87a38781732130321087ba75ba75a885b7b3a7ba87a3872130321087ba75a8ba87213087a3 5 6 (110324860391599) box11714_2_gram1 box11714_2_gram12
private theorem box11714_2_gram0_checked : box11714_2_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_2_start = true :=
  Tree.checkToFrom_split_eq box11714_2_gram0_run box11714_2_gram0_left_eq box11714_2_gram0_right_eq box11714_2_gram1_checked box11714_2_gram12_checked

def box11714_2 : CoherenceTree 12 := .box box11714_2_gram0

theorem box11714_2_checked : box11714_2.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11714_2_gram0)
    box11714_2_start_eq box11714_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
