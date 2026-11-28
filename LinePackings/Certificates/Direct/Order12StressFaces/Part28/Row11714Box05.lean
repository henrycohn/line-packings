module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11714_5_start : Option (Grid 12) := box11714_5_startRows.map Grid.ofRows
private theorem box11714_5_start_eq : (some (angleStart row11714Pattern row11714Cuts (205635062673177, 206004498580110))) = box11714_5_start := by decide +kernel

private def box11714_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_start.bind (run row11714Orientation.signs 32 0xa0732130321087ba85b7a3b7ba87b387a387a4b574b5b2a582a5a0837083b17381732130321087ba75ba75a8b3a885b7a3b7ba8787ba75a885b7ba872130321087baba75))).map Grid.toRows)
private def box11714_5_gram0_run0 : Option (Grid 12) := box11714_5_gram0_run0Rows.map Grid.ofRows
private theorem box11714_5_gram0_run0_eq : (box11714_5_start.bind (run row11714Orientation.signs 32 0xa0732130321087ba85b7a3b7ba87b387a387a4b574b5b2a582a5a0837083b17381732130321087ba75ba75a8b3a885b7a3b7ba8787ba75a885b7ba872130321087baba75)) = box11714_5_gram0_run0 := by decide +kernel

private def box11714_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram0_run0.bind (run row11714Orientation.signs 2 0xa0732130))).map Grid.toRows)
private def box11714_5_gram0_run32 : Option (Grid 12) := box11714_5_gram0_run32Rows.map Grid.ofRows
private theorem box11714_5_gram0_run32_eq : (box11714_5_gram0_run0.bind (run row11714Orientation.signs 2 0xa0732130)) = box11714_5_gram0_run32 := by decide +kernel

private theorem box11714_5_gram0_run : box11714_5_start.bind (run row11714Orientation.signs 34 0xa0732130321087ba85b7a3b7ba87b387a387a4b574b5b2a582a5a0837083b17381732130321087ba75ba75a8b3a885b7a3b7ba8787ba75a885b7ba872130321087baba75) = box11714_5_gram0_run32 :=
  run_from_eq row11714Orientation.signs 32 2 0xa0732130321087ba85b7a3b7ba87b387a387a4b574b5b2a582a5a0837083b17381732130321087ba75ba75a8b3a885b7a3b7ba8787ba75a885b7ba872130321087baba75 box11714_5_gram0_run0_eq (box11714_5_gram0_run32_eq)

private def box11714_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram0_run32 0 0 5 6 (111628845175226) false).map Grid.toRows)
private def box11714_5_gram0_left : Option (Grid 12) := box11714_5_gram0_leftRows.map Grid.ofRows
private theorem box11714_5_gram0_left_eq : splitChild? row11714Orientation.signs box11714_5_gram0_run32 0 0 5 6 (111628845175226) false = box11714_5_gram0_left := by decide +kernel

private def box11714_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram0_run32 0 0 5 6 (111628845175226) true).map Grid.toRows)
private def box11714_5_gram0_right : Option (Grid 12) := box11714_5_gram0_rightRows.map Grid.ofRows
private theorem box11714_5_gram0_right_eq : splitChild? row11714Orientation.signs box11714_5_gram0_run32 0 0 5 6 (111628845175226) true = box11714_5_gram0_right := by decide +kernel

private def box11714_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram0_left.bind (run row11714Orientation.signs 1 0xb265))).map Grid.toRows)
private def box11714_5_gram1_run0 : Option (Grid 12) := box11714_5_gram1_run0Rows.map Grid.ofRows
private theorem box11714_5_gram1_run0_eq : (box11714_5_gram0_left.bind (run row11714Orientation.signs 1 0xb265)) = box11714_5_gram1_run0 := by decide +kernel

private theorem box11714_5_gram1_run : box11714_5_gram0_left.bind (run row11714Orientation.signs 1 0xb265) = box11714_5_gram1_run0 :=
  box11714_5_gram1_run0_eq

private def box11714_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram1_run0 0 0 5 9 (110262902241425) false).map Grid.toRows)
private def box11714_5_gram1_left : Option (Grid 12) := box11714_5_gram1_leftRows.map Grid.ofRows
private theorem box11714_5_gram1_left_eq : splitChild? row11714Orientation.signs box11714_5_gram1_run0 0 0 5 9 (110262902241425) false = box11714_5_gram1_left := by decide +kernel

private def box11714_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram1_run0 0 0 5 9 (110262902241425) true).map Grid.toRows)
private def box11714_5_gram1_right : Option (Grid 12) := box11714_5_gram1_rightRows.map Grid.ofRows
private theorem box11714_5_gram1_right_eq : splitChild? row11714Orientation.signs box11714_5_gram1_run0 0 0 5 9 (110262902241425) true = box11714_5_gram1_right := by decide +kernel

private def box11714_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram1_left.bind (run row11714Orientation.signs 6 0x40314320403142ba74a5a495))).map Grid.toRows)
private def box11714_5_gram2_run0 : Option (Grid 12) := box11714_5_gram2_run0Rows.map Grid.ofRows
private theorem box11714_5_gram2_run0_eq : (box11714_5_gram1_left.bind (run row11714Orientation.signs 6 0x40314320403142ba74a5a495)) = box11714_5_gram2_run0 := by decide +kernel

private theorem box11714_5_gram2_run : box11714_5_gram1_left.bind (run row11714Orientation.signs 6 0x40314320403142ba74a5a495) = box11714_5_gram2_run0 :=
  box11714_5_gram2_run0_eq

private def box11714_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram2_run0 0 0 5 6 (65306199706456) false).map Grid.toRows)
private def box11714_5_gram2_left : Option (Grid 12) := box11714_5_gram2_leftRows.map Grid.ofRows
private theorem box11714_5_gram2_left_eq : splitChild? row11714Orientation.signs box11714_5_gram2_run0 0 0 5 6 (65306199706456) false = box11714_5_gram2_left := by decide +kernel

private def box11714_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram2_run0 0 0 5 6 (65306199706456) true).map Grid.toRows)
private def box11714_5_gram2_right : Option (Grid 12) := box11714_5_gram2_rightRows.map Grid.ofRows
private theorem box11714_5_gram2_right_eq : splitChild? row11714Orientation.signs box11714_5_gram2_run0 0 0 5 6 (65306199706456) true = box11714_5_gram2_right := by decide +kernel

private def box11714_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram2_left.bind (run row11714Orientation.signs 32 0xb783b3a2324187b021304320426570b465b2b0626052504232414031402121402130432074bab265426565b23241403121304320b265426565b2324140312130432042b6b265324140314320))).map Grid.toRows)
private def box11714_5_gram3_run0 : Option (Grid 12) := box11714_5_gram3_run0Rows.map Grid.ofRows
private theorem box11714_5_gram3_run0_eq : (box11714_5_gram2_left.bind (run row11714Orientation.signs 32 0xb783b3a2324187b021304320426570b465b2b0626052504232414031402121402130432074bab265426565b23241403121304320b265426565b2324140312130432042b6b265324140314320)) = box11714_5_gram3_run0 := by decide +kernel

private def box11714_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram3_run0.bind (run row11714Orientation.signs 6 0xb783b3a2324187b021304320))).map Grid.toRows)
private def box11714_5_gram3_run32 : Option (Grid 12) := box11714_5_gram3_run32Rows.map Grid.ofRows
private theorem box11714_5_gram3_run32_eq : (box11714_5_gram3_run0.bind (run row11714Orientation.signs 6 0xb783b3a2324187b021304320)) = box11714_5_gram3_run32 := by decide +kernel

private theorem box11714_5_gram3_run : box11714_5_gram2_left.bind (run row11714Orientation.signs 38 0xb783b3a2324187b021304320426570b465b2b0626052504232414031402121402130432074bab265426565b23241403121304320b265426565b2324140312130432042b6b265324140314320) = box11714_5_gram3_run32 :=
  run_from_eq row11714Orientation.signs 32 6 0xb783b3a2324187b021304320426570b465b2b0626052504232414031402121402130432074bab265426565b23241403121304320b265426565b2324140312130432042b6b265324140314320 box11714_5_gram3_run0_eq (box11714_5_gram3_run32_eq)

def box11714_5_gram3 : Tree 12 := .close 38 0xb783b3a2324187b021304320426570b465b2b0626052504232414031402121402130432074bab265426565b23241403121304320b265426565b2324140312130432042b6b265324140314320
private theorem box11714_5_gram3_checked : box11714_5_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_5_gram3_run (by decide +kernel)

private def box11714_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram2_right.bind (run row11714Orientation.signs 1 0xb265))).map Grid.toRows)
private def box11714_5_gram4_run0 : Option (Grid 12) := box11714_5_gram4_run0Rows.map Grid.ofRows
private theorem box11714_5_gram4_run0_eq : (box11714_5_gram2_right.bind (run row11714Orientation.signs 1 0xb265)) = box11714_5_gram4_run0 := by decide +kernel

private theorem box11714_5_gram4_run : box11714_5_gram2_right.bind (run row11714Orientation.signs 1 0xb265) = box11714_5_gram4_run0 :=
  box11714_5_gram4_run0_eq

private def box11714_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram4_run0 0 0 5 9 (64623228239555) false).map Grid.toRows)
private def box11714_5_gram4_left : Option (Grid 12) := box11714_5_gram4_leftRows.map Grid.ofRows
private theorem box11714_5_gram4_left_eq : splitChild? row11714Orientation.signs box11714_5_gram4_run0 0 0 5 9 (64623228239555) false = box11714_5_gram4_left := by decide +kernel

private def box11714_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram4_run0 0 0 5 9 (64623228239555) true).map Grid.toRows)
private def box11714_5_gram4_right : Option (Grid 12) := box11714_5_gram4_rightRows.map Grid.ofRows
private theorem box11714_5_gram4_right_eq : splitChild? row11714Orientation.signs box11714_5_gram4_run0 0 0 5 9 (64623228239555) true = box11714_5_gram4_right := by decide +kernel

private def box11714_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram4_left.bind (run row11714Orientation.signs 5 0xa49595a4a49595a4a495))).map Grid.toRows)
private def box11714_5_gram5_run0 : Option (Grid 12) := box11714_5_gram5_run0Rows.map Grid.ofRows
private theorem box11714_5_gram5_run0_eq : (box11714_5_gram4_left.bind (run row11714Orientation.signs 5 0xa49595a4a49595a4a495)) = box11714_5_gram5_run0 := by decide +kernel

private theorem box11714_5_gram5_run : box11714_5_gram4_left.bind (run row11714Orientation.signs 5 0xa49595a4a49595a4a495) = box11714_5_gram5_run0 :=
  box11714_5_gram5_run0_eq

def box11714_5_gram5 : Tree 12 := .close 5 0xa49595a4a49595a4a495
private theorem box11714_5_gram5_checked : box11714_5_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_5_gram5_run (by decide +kernel)

private def box11714_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram4_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042bab98782b68695a495976540314320))).map Grid.toRows)
private def box11714_5_gram6_run0 : Option (Grid 12) := box11714_5_gram6_run0Rows.map Grid.ofRows
private theorem box11714_5_gram6_run0_eq : (box11714_5_gram4_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042bab98782b68695a495976540314320)) = box11714_5_gram6_run0 := by decide +kernel

private def box11714_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram6_run0.bind (run row11714Orientation.signs 7 0x3241403121304320324140312130))).map Grid.toRows)
private def box11714_5_gram6_run32 : Option (Grid 12) := box11714_5_gram6_run32Rows.map Grid.ofRows
private theorem box11714_5_gram6_run32_eq : (box11714_5_gram6_run0.bind (run row11714Orientation.signs 7 0x3241403121304320324140312130)) = box11714_5_gram6_run32 := by decide +kernel

private theorem box11714_5_gram6_run : box11714_5_gram4_right.bind (run row11714Orientation.signs 39 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042bab98782b68695a495976540314320) = box11714_5_gram6_run32 :=
  run_from_eq row11714Orientation.signs 32 7 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042bab98782b68695a495976540314320 box11714_5_gram6_run0_eq (box11714_5_gram6_run32_eq)

private def box11714_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram6_run32 0 0 5 6 (88467522440841) false).map Grid.toRows)
private def box11714_5_gram6_left : Option (Grid 12) := box11714_5_gram6_leftRows.map Grid.ofRows
private theorem box11714_5_gram6_left_eq : splitChild? row11714Orientation.signs box11714_5_gram6_run32 0 0 5 6 (88467522440841) false = box11714_5_gram6_left := by decide +kernel

private def box11714_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_5_gram6_run32 0 0 5 6 (88467522440841) true).map Grid.toRows)
private def box11714_5_gram6_right : Option (Grid 12) := box11714_5_gram6_rightRows.map Grid.ofRows
private theorem box11714_5_gram6_right_eq : splitChild? row11714Orientation.signs box11714_5_gram6_run32 0 0 5 6 (88467522440841) true = box11714_5_gram6_right := by decide +kernel

private def box11714_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram6_left.bind (run row11714Orientation.signs 32 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394a1949132324121402130432091b793655394b1749364b183b173b3a232414031402121304320324140312130432074a997b8b965b26542653241403121304320))).map Grid.toRows)
private def box11714_5_gram7_run0 : Option (Grid 12) := box11714_5_gram7_run0Rows.map Grid.ofRows
private theorem box11714_5_gram7_run0_eq : (box11714_5_gram6_left.bind (run row11714Orientation.signs 32 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394a1949132324121402130432091b793655394b1749364b183b173b3a232414031402121304320324140312130432074a997b8b965b26542653241403121304320)) = box11714_5_gram7_run0 := by decide +kernel

private def box11714_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram7_run0.bind (run row11714Orientation.signs 22 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394))).map Grid.toRows)
private def box11714_5_gram7_run32 : Option (Grid 12) := box11714_5_gram7_run32Rows.map Grid.ofRows
private theorem box11714_5_gram7_run32_eq : (box11714_5_gram7_run0.bind (run row11714Orientation.signs 22 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394)) = box11714_5_gram7_run32 := by decide +kernel

private theorem box11714_5_gram7_run : box11714_5_gram6_left.bind (run row11714Orientation.signs 54 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394a1949132324121402130432091b793655394b1749364b183b173b3a232414031402121304320324140312130432074a997b8b965b26542653241403121304320) = box11714_5_gram7_run32 :=
  run_from_eq row11714Orientation.signs 32 22 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394a1949132324121402130432091b793655394b1749364b183b173b3a232414031402121304320324140312130432074a997b8b965b26542653241403121304320 box11714_5_gram7_run0_eq (box11714_5_gram7_run32_eq)

def box11714_5_gram7 : Tree 12 := .close 54 0xa8212130321082ba21bab1a8ba87a187a87387a1a3212130321021a8a19481a2a13291323241213093655394a1949132324121402130432091b793655394b1749364b183b173b3a232414031402121304320324140312130432074a997b8b965b26542653241403121304320
private theorem box11714_5_gram7_checked : box11714_5_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_5_gram7_run (by decide +kernel)

private def box11714_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram6_right.bind (run row11714Orientation.signs 32 0xb087b796b0655082b062605282a1b031a12070a860a850a8a1b7b187508785b682b6b0a5b1747564b183a18370838173b3a2a082324174a997b886a7ba87b987b38782b687968695b9659765b2654265a654))).map Grid.toRows)
private def box11714_5_gram8_run0 : Option (Grid 12) := box11714_5_gram8_run0Rows.map Grid.ofRows
private theorem box11714_5_gram8_run0_eq : (box11714_5_gram6_right.bind (run row11714Orientation.signs 32 0xb087b796b0655082b062605282a1b031a12070a860a850a8a1b7b187508785b682b6b0a5b1747564b183a18370838173b3a2a082324174a997b886a7ba87b987b38782b687968695b9659765b2654265a654)) = box11714_5_gram8_run0 := by decide +kernel

private def box11714_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram8_run0.bind (run row11714Orientation.signs 9 0xb087b796b0655082b062605282a1b031a120))).map Grid.toRows)
private def box11714_5_gram8_run32 : Option (Grid 12) := box11714_5_gram8_run32Rows.map Grid.ofRows
private theorem box11714_5_gram8_run32_eq : (box11714_5_gram8_run0.bind (run row11714Orientation.signs 9 0xb087b796b0655082b062605282a1b031a120)) = box11714_5_gram8_run32 := by decide +kernel

private theorem box11714_5_gram8_run : box11714_5_gram6_right.bind (run row11714Orientation.signs 41 0xb087b796b0655082b062605282a1b031a12070a860a850a8a1b7b187508785b682b6b0a5b1747564b183a18370838173b3a2a082324174a997b886a7ba87b987b38782b687968695b9659765b2654265a654) = box11714_5_gram8_run32 :=
  run_from_eq row11714Orientation.signs 32 9 0xb087b796b0655082b062605282a1b031a12070a860a850a8a1b7b187508785b682b6b0a5b1747564b183a18370838173b3a2a082324174a997b886a7ba87b987b38782b687968695b9659765b2654265a654 box11714_5_gram8_run0_eq (box11714_5_gram8_run32_eq)

def box11714_5_gram8 : Tree 12 := .close 41 0xb087b796b0655082b062605282a1b031a12070a860a850a8a1b7b187508785b682b6b0a5b1747564b183a18370838173b3a2a082324174a997b886a7ba87b987b38782b687968695b9659765b2654265a654
private theorem box11714_5_gram8_checked : box11714_5_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_5_gram8_run (by decide +kernel)

def box11714_5_gram6 : Tree 12 := .split 39 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031432042bab98782b68695a495976540314320 5 6 (88467522440841) box11714_5_gram7 box11714_5_gram8
private theorem box11714_5_gram6_checked : box11714_5_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_5_gram6_run box11714_5_gram6_left_eq box11714_5_gram6_right_eq box11714_5_gram7_checked box11714_5_gram8_checked

def box11714_5_gram4 : Tree 12 := .split 1 0xb265 5 9 (64623228239555) box11714_5_gram5 box11714_5_gram6
private theorem box11714_5_gram4_checked : box11714_5_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_5_gram4_run box11714_5_gram4_left_eq box11714_5_gram4_right_eq box11714_5_gram5_checked box11714_5_gram6_checked

def box11714_5_gram2 : Tree 12 := .split 6 0x40314320403142ba74a5a495 5 6 (65306199706456) box11714_5_gram3 box11714_5_gram4
private theorem box11714_5_gram2_checked : box11714_5_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_5_gram2_run box11714_5_gram2_left_eq box11714_5_gram2_right_eq box11714_5_gram3_checked box11714_5_gram4_checked

private def box11714_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram1_right.bind (run row11714Orientation.signs 23 0x9231932121303210219891b7b197b194b174915474a95187a4958592958297b8b98793b682b6869582959765b952))).map Grid.toRows)
private def box11714_5_gram9_run0 : Option (Grid 12) := box11714_5_gram9_run0Rows.map Grid.ofRows
private theorem box11714_5_gram9_run0_eq : (box11714_5_gram1_right.bind (run row11714Orientation.signs 23 0x9231932121303210219891b7b197b194b174915474a95187a4958592958297b8b98793b682b6869582959765b952)) = box11714_5_gram9_run0 := by decide +kernel

private theorem box11714_5_gram9_run : box11714_5_gram1_right.bind (run row11714Orientation.signs 23 0x9231932121303210219891b7b197b194b174915474a95187a4958592958297b8b98793b682b6869582959765b952) = box11714_5_gram9_run0 :=
  box11714_5_gram9_run0_eq

def box11714_5_gram9 : Tree 12 := .close 23 0x9231932121303210219891b7b197b194b174915474a95187a4958592958297b8b98793b682b6869582959765b952
private theorem box11714_5_gram9_checked : box11714_5_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11714_5_gram9_run (by decide +kernel)

def box11714_5_gram1 : Tree 12 := .split 1 0xb265 5 9 (110262902241425) box11714_5_gram2 box11714_5_gram9
private theorem box11714_5_gram1_checked : box11714_5_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_5_gram1_run box11714_5_gram1_left_eq box11714_5_gram1_right_eq box11714_5_gram2_checked box11714_5_gram9_checked

private def box11714_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram0_right.bind (run row11714Orientation.signs 32 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a63060a8508785b6a086817565745174756490a2a082605251b7508785b682b674a5b2656574b174756474a963a960a8a4b786a7b987a68774a5869597657465a654))).map Grid.toRows)
private def box11714_5_gram10_run0 : Option (Grid 12) := box11714_5_gram10_run0Rows.map Grid.ofRows
private theorem box11714_5_gram10_run0_eq : (box11714_5_gram0_right.bind (run row11714Orientation.signs 32 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a63060a8508785b6a086817565745174756490a2a082605251b7508785b682b674a5b2656574b174756474a963a960a8a4b786a7b987a68774a5869597657465a654)) = box11714_5_gram10_run0 := by decide +kernel

private def box11714_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_5_gram10_run0.bind (run row11714Orientation.signs 17 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a630))).map Grid.toRows)
private def box11714_5_gram10_run32 : Option (Grid 12) := box11714_5_gram10_run32Rows.map Grid.ofRows
private theorem box11714_5_gram10_run32_eq : (box11714_5_gram10_run0.bind (run row11714Orientation.signs 17 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a630)) = box11714_5_gram10_run32 := by decide +kernel

private theorem box11714_5_gram10_run : box11714_5_gram0_right.bind (run row11714Orientation.signs 49 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a63060a8508785b6a086817565745174756490a2a082605251b7508785b682b674a5b2656574b174756474a963a960a8a4b786a7b987a68774a5869597657465a654) = box11714_5_gram10_run32 :=
  run_from_eq row11714Orientation.signs 32 17 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a63060a8508785b6a086817565745174756490a2a082605251b7508785b682b674a5b2656574b174756474a963a960a8a4b786a7b987a68774a5869597657465a654 box11714_5_gram10_run0_eq (box11714_5_gram10_run32_eq)

def box11714_5_gram10 : Tree 12 := .close 49 0xb098b0a7ba87a086907686b5b0a5869570858075b062a062506260528571a860a63060a8508785b6a086817565745174756490a2a082605251b7508785b682b674a5b2656574b174756474a963a960a8a4b786a7b987a68774a5869597657465a654
private theorem box11714_5_gram10_checked : box11714_5_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11714_5_gram10_run (by decide +kernel)

def box11714_5_gram0 : Tree 12 := .split 34 0xa0732130321087ba85b7a3b7ba87b387a387a4b574b5b2a582a5a0837083b17381732130321087ba75ba75a8b3a885b7a3b7ba8787ba75a885b7ba872130321087baba75 5 6 (111628845175226) box11714_5_gram1 box11714_5_gram10
private theorem box11714_5_gram0_checked : box11714_5_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_5_start = true :=
  Tree.checkToFrom_split_eq box11714_5_gram0_run box11714_5_gram0_left_eq box11714_5_gram0_right_eq box11714_5_gram1_checked box11714_5_gram10_checked

def box11714_5 : CoherenceTree 12 := .box box11714_5_gram0

theorem box11714_5_checked : box11714_5.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11714_5_gram0)
    box11714_5_start_eq box11714_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
