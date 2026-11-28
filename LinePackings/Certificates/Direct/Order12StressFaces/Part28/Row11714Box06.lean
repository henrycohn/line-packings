module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11714_6_start : Option (Grid 12) := box11714_6_startRows.map Grid.ofRows
private theorem box11714_6_start_eq : (some (angleStart row11714Pattern row11714Cuts (206004498580110, 206373934487043))) = box11714_6_start := by decide +kernel

private def box11714_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_start.bind (run row11714Orientation.signs 31 0x75a885b7ba87a4b574b574a5b2a5b183a083b1738173a073321087ba75ba75a8b3a885b7a3b7ba87b387a387a4b5708387ba75a8b3a8ba8787ba82a5ba75))).map Grid.toRows)
private def box11714_6_gram0_run0 : Option (Grid 12) := box11714_6_gram0_run0Rows.map Grid.ofRows
private theorem box11714_6_gram0_run0_eq : (box11714_6_start.bind (run row11714Orientation.signs 31 0x75a885b7ba87a4b574b574a5b2a5b183a083b1738173a073321087ba75ba75a8b3a885b7a3b7ba87b387a387a4b5708387ba75a8b3a8ba8787ba82a5ba75)) = box11714_6_gram0_run0 := by decide +kernel

private theorem box11714_6_gram0_run : box11714_6_start.bind (run row11714Orientation.signs 31 0x75a885b7ba87a4b574b574a5b2a5b183a083b1738173a073321087ba75ba75a8b3a885b7a3b7ba87b387a387a4b5708387ba75a8b3a8ba8787ba82a5ba75) = box11714_6_gram0_run0 :=
  box11714_6_gram0_run0_eq

private def box11714_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram0_run0 0 0 5 6 (111278089837795) false).map Grid.toRows)
private def box11714_6_gram0_left : Option (Grid 12) := box11714_6_gram0_leftRows.map Grid.ofRows
private theorem box11714_6_gram0_left_eq : splitChild? row11714Orientation.signs box11714_6_gram0_run0 0 0 5 6 (111278089837795) false = box11714_6_gram0_left := by decide +kernel

private def box11714_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram0_run0 0 0 5 6 (111278089837795) true).map Grid.toRows)
private def box11714_6_gram0_right : Option (Grid 12) := box11714_6_gram0_rightRows.map Grid.ofRows
private theorem box11714_6_gram0_right_eq : splitChild? row11714Orientation.signs box11714_6_gram0_run0 0 0 5 6 (111278089837795) true = box11714_6_gram0_right := by decide +kernel

private theorem box11714_6_gram1_run : box11714_6_gram0_left.bind (run row11714Orientation.signs 0 0x0) = box11714_6_gram0_left :=
  run_from_zero row11714Orientation.signs 0 box11714_6_gram0_left

private def box11714_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram0_left 0 0 5 9 (109677779334765) false).map Grid.toRows)
private def box11714_6_gram1_left : Option (Grid 12) := box11714_6_gram1_leftRows.map Grid.ofRows
private theorem box11714_6_gram1_left_eq : splitChild? row11714Orientation.signs box11714_6_gram0_left 0 0 5 9 (109677779334765) false = box11714_6_gram1_left := by decide +kernel

private def box11714_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram0_left 0 0 5 9 (109677779334765) true).map Grid.toRows)
private def box11714_6_gram1_right : Option (Grid 12) := box11714_6_gram1_rightRows.map Grid.ofRows
private theorem box11714_6_gram1_right_eq : splitChild? row11714Orientation.signs box11714_6_gram0_left 0 0 5 9 (109677779334765) true = box11714_6_gram1_right := by decide +kernel

private theorem box11714_6_gram2_run : box11714_6_gram1_left.bind (run row11714Orientation.signs 0 0x0) = box11714_6_gram1_left :=
  run_from_zero row11714Orientation.signs 0 box11714_6_gram1_left

private def box11714_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram1_left 0 0 5 6 (65671098961886) false).map Grid.toRows)
private def box11714_6_gram2_left : Option (Grid 12) := box11714_6_gram2_leftRows.map Grid.ofRows
private theorem box11714_6_gram2_left_eq : splitChild? row11714Orientation.signs box11714_6_gram1_left 0 0 5 6 (65671098961886) false = box11714_6_gram2_left := by decide +kernel

private def box11714_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram1_left 0 0 5 6 (65671098961886) true).map Grid.toRows)
private def box11714_6_gram2_right : Option (Grid 12) := box11714_6_gram2_rightRows.map Grid.ofRows
private theorem box11714_6_gram2_right_eq : splitChild? row11714Orientation.signs box11714_6_gram1_left 0 0 5 6 (65671098961886) true = box11714_6_gram2_right := by decide +kernel

private def box11714_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram2_left.bind (run row11714Orientation.signs 6 0xb652b26565b2b26565b2b265))).map Grid.toRows)
private def box11714_6_gram3_run0 : Option (Grid 12) := box11714_6_gram3_run0Rows.map Grid.ofRows
private theorem box11714_6_gram3_run0_eq : (box11714_6_gram2_left.bind (run row11714Orientation.signs 6 0xb652b26565b2b26565b2b265)) = box11714_6_gram3_run0 := by decide +kernel

private theorem box11714_6_gram3_run : box11714_6_gram2_left.bind (run row11714Orientation.signs 6 0xb652b26565b2b26565b2b265) = box11714_6_gram3_run0 :=
  box11714_6_gram3_run0_eq

def box11714_6_gram3 : Tree 12 := .close 6 0xb652b26565b2b26565b2b265
private theorem box11714_6_gram3_checked : box11714_6_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_6_gram3_run (by decide +kernel)

private def box11714_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram2_right.bind (run row11714Orientation.signs 1 0xb265))).map Grid.toRows)
private def box11714_6_gram4_run0 : Option (Grid 12) := box11714_6_gram4_run0Rows.map Grid.ofRows
private theorem box11714_6_gram4_run0_eq : (box11714_6_gram2_right.bind (run row11714Orientation.signs 1 0xb265)) = box11714_6_gram4_run0 := by decide +kernel

private theorem box11714_6_gram4_run : box11714_6_gram2_right.bind (run row11714Orientation.signs 1 0xb265) = box11714_6_gram4_run0 :=
  box11714_6_gram4_run0_eq

private def box11714_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram4_run0 0 0 5 9 (64870943710371) false).map Grid.toRows)
private def box11714_6_gram4_left : Option (Grid 12) := box11714_6_gram4_leftRows.map Grid.ofRows
private theorem box11714_6_gram4_left_eq : splitChild? row11714Orientation.signs box11714_6_gram4_run0 0 0 5 9 (64870943710371) false = box11714_6_gram4_left := by decide +kernel

private def box11714_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram4_run0 0 0 5 9 (64870943710371) true).map Grid.toRows)
private def box11714_6_gram4_right : Option (Grid 12) := box11714_6_gram4_rightRows.map Grid.ofRows
private theorem box11714_6_gram4_right_eq : splitChild? row11714Orientation.signs box11714_6_gram4_run0 0 0 5 9 (64870943710371) true = box11714_6_gram4_right := by decide +kernel

private def box11714_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram4_left.bind (run row11714Orientation.signs 4 0xa954a49595a4a495))).map Grid.toRows)
private def box11714_6_gram5_run0 : Option (Grid 12) := box11714_6_gram5_run0Rows.map Grid.ofRows
private theorem box11714_6_gram5_run0_eq : (box11714_6_gram4_left.bind (run row11714Orientation.signs 4 0xa954a49595a4a495)) = box11714_6_gram5_run0 := by decide +kernel

private theorem box11714_6_gram5_run : box11714_6_gram4_left.bind (run row11714Orientation.signs 4 0xa954a49595a4a495) = box11714_6_gram5_run0 :=
  box11714_6_gram5_run0_eq

def box11714_6_gram5 : Tree 12 := .close 4 0xa954a49595a4a495
private theorem box11714_6_gram5_checked : box11714_6_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_6_gram5_run (by decide +kernel)

private def box11714_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram4_right.bind (run row11714Orientation.signs 32 0x32414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130324121304320324140312130432074ba42ba638782b68695a49597654031))).map Grid.toRows)
private def box11714_6_gram6_run0 : Option (Grid 12) := box11714_6_gram6_run0Rows.map Grid.ofRows
private theorem box11714_6_gram6_run0_eq : (box11714_6_gram4_right.bind (run row11714Orientation.signs 32 0x32414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130324121304320324140312130432074ba42ba638782b68695a49597654031)) = box11714_6_gram6_run0 := by decide +kernel

private def box11714_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram6_run0.bind (run row11714Orientation.signs 6 0x324140312130432032414031))).map Grid.toRows)
private def box11714_6_gram6_run32 : Option (Grid 12) := box11714_6_gram6_run32Rows.map Grid.ofRows
private theorem box11714_6_gram6_run32_eq : (box11714_6_gram6_run0.bind (run row11714Orientation.signs 6 0x324140312130432032414031)) = box11714_6_gram6_run32 := by decide +kernel

private theorem box11714_6_gram6_run : box11714_6_gram4_right.bind (run row11714Orientation.signs 38 0x32414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130324121304320324140312130432074ba42ba638782b68695a49597654031) = box11714_6_gram6_run32 :=
  run_from_eq row11714Orientation.signs 32 6 0x32414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130324121304320324140312130432074ba42ba638782b68695a49597654031 box11714_6_gram6_run0_eq (box11714_6_gram6_run32_eq)

private def box11714_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram6_run32 0 0 5 6 (88474594399840) false).map Grid.toRows)
private def box11714_6_gram6_left : Option (Grid 12) := box11714_6_gram6_leftRows.map Grid.ofRows
private theorem box11714_6_gram6_left_eq : splitChild? row11714Orientation.signs box11714_6_gram6_run32 0 0 5 6 (88474594399840) false = box11714_6_gram6_left := by decide +kernel

private def box11714_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_6_gram6_run32 0 0 5 6 (88474594399840) true).map Grid.toRows)
private def box11714_6_gram6_right : Option (Grid 12) := box11714_6_gram6_rightRows.map Grid.ofRows
private theorem box11714_6_gram6_right_eq : splitChild? row11714Orientation.signs box11714_6_gram6_run32 0 0 5 6 (88474594399840) true = box11714_6_gram6_right := by decide +kernel

private def box11714_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram6_left.bind (run row11714Orientation.signs 32 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241403140212130432081b7639593655394b183b3a232414031213043209365b1745362324140312130432082ba74a997b8b9657465b26542653241403121304320))).map Grid.toRows)
private def box11714_6_gram7_run0 : Option (Grid 12) := box11714_6_gram7_run0Rows.map Grid.ofRows
private theorem box11714_6_gram7_run0_eq : (box11714_6_gram6_left.bind (run row11714Orientation.signs 32 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241403140212130432081b7639593655394b183b3a232414031213043209365b1745362324140312130432082ba74a997b8b9657465b26542653241403121304320)) = box11714_6_gram7_run0 := by decide +kernel

private def box11714_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram7_run0.bind (run row11714Orientation.signs 32 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241))).map Grid.toRows)
private def box11714_6_gram7_run32 : Option (Grid 12) := box11714_6_gram7_run32Rows.map Grid.ofRows
private theorem box11714_6_gram7_run32_eq : (box11714_6_gram7_run0.bind (run row11714Orientation.signs 32 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241)) = box11714_6_gram7_run32 := by decide +kernel

private def box11714_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram7_run32.bind (run row11714Orientation.signs 26 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8))).map Grid.toRows)
private def box11714_6_gram7_run64 : Option (Grid 12) := box11714_6_gram7_run64Rows.map Grid.ofRows
private theorem box11714_6_gram7_run64_eq : (box11714_6_gram7_run32.bind (run row11714Orientation.signs 26 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8)) = box11714_6_gram7_run64 := by decide +kernel

private theorem box11714_6_gram7_run : box11714_6_gram6_left.bind (run row11714Orientation.signs 90 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241403140212130432081b7639593655394b183b3a232414031213043209365b1745362324140312130432082ba74a997b8b9657465b26542653241403121304320) = box11714_6_gram7_run64 :=
  run_from_eq row11714Orientation.signs 32 58 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241403140212130432081b7639593655394b183b3a232414031213043209365b1745362324140312130432082ba74a997b8b9657465b26542653241403121304320 box11714_6_gram7_run0_eq (run_from_eq row11714Orientation.signs 32 26 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241 box11714_6_gram7_run32_eq (box11714_6_gram7_run64_eq))

def box11714_6_gram7 : Tree 12 := .close 90 0x8720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b783a873b3a287a1a321a1302130321021a8b0a8a0b4a194a07381a2b062a132913282a132414031a321402121304320321021a8a1b781b7b187936570b45394a194b183b0436043b3a2b0626052504291323241403140212130432081b7639593655394b183b3a232414031213043209365b1745362324140312130432082ba74a997b8b9657465b26542653241403121304320
private theorem box11714_6_gram7_checked : box11714_6_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_6_gram7_run (by decide +kernel)

private def box11714_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram6_right.bind (run row11714Orientation.signs 32 0x915491829132813282312130321021a8a1b781b7b187518785b692b682b6b7969365b1747564a154b1838173b3a253623241213074a997b886a7ba87b9876387518785b687968695b9659765b26542657564a65432412130))).map Grid.toRows)
private def box11714_6_gram8_run0 : Option (Grid 12) := box11714_6_gram8_run0Rows.map Grid.ofRows
private theorem box11714_6_gram8_run0_eq : (box11714_6_gram6_right.bind (run row11714Orientation.signs 32 0x915491829132813282312130321021a8a1b781b7b187518785b692b682b6b7969365b1747564a154b1838173b3a253623241213074a997b886a7ba87b9876387518785b687968695b9659765b26542657564a65432412130)) = box11714_6_gram8_run0 := by decide +kernel

private def box11714_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram8_run0.bind (run row11714Orientation.signs 12 0x915491829132813282312130321021a8a1b781b7b1875187))).map Grid.toRows)
private def box11714_6_gram8_run32 : Option (Grid 12) := box11714_6_gram8_run32Rows.map Grid.ofRows
private theorem box11714_6_gram8_run32_eq : (box11714_6_gram8_run0.bind (run row11714Orientation.signs 12 0x915491829132813282312130321021a8a1b781b7b1875187)) = box11714_6_gram8_run32 := by decide +kernel

private theorem box11714_6_gram8_run : box11714_6_gram6_right.bind (run row11714Orientation.signs 44 0x915491829132813282312130321021a8a1b781b7b187518785b692b682b6b7969365b1747564a154b1838173b3a253623241213074a997b886a7ba87b9876387518785b687968695b9659765b26542657564a65432412130) = box11714_6_gram8_run32 :=
  run_from_eq row11714Orientation.signs 32 12 0x915491829132813282312130321021a8a1b781b7b187518785b692b682b6b7969365b1747564a154b1838173b3a253623241213074a997b886a7ba87b9876387518785b687968695b9659765b26542657564a65432412130 box11714_6_gram8_run0_eq (box11714_6_gram8_run32_eq)

def box11714_6_gram8 : Tree 12 := .close 44 0x915491829132813282312130321021a8a1b781b7b187518785b692b682b6b7969365b1747564a154b1838173b3a253623241213074a997b886a7ba87b9876387518785b687968695b9659765b26542657564a65432412130
private theorem box11714_6_gram8_checked : box11714_6_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_6_gram8_run (by decide +kernel)

def box11714_6_gram6 : Tree 12 := .split 38 0x32414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130324121304320324140312130432074ba42ba638782b68695a49597654031 5 6 (88474594399840) box11714_6_gram7 box11714_6_gram8
private theorem box11714_6_gram6_checked : box11714_6_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_6_gram6_run box11714_6_gram6_left_eq box11714_6_gram6_right_eq box11714_6_gram7_checked box11714_6_gram8_checked

def box11714_6_gram4 : Tree 12 := .split 1 0xb265 5 9 (64870943710371) box11714_6_gram5 box11714_6_gram6
private theorem box11714_6_gram4_checked : box11714_6_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_6_gram4_run box11714_6_gram4_left_eq box11714_6_gram4_right_eq box11714_6_gram5_checked box11714_6_gram6_checked

def box11714_6_gram2 : Tree 12 := .split 0 0x0 5 6 (65671098961886) box11714_6_gram3 box11714_6_gram4
private theorem box11714_6_gram2_checked : box11714_6_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_6_gram2_run box11714_6_gram2_left_eq box11714_6_gram2_right_eq box11714_6_gram3_checked box11714_6_gram4_checked

private def box11714_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram1_right.bind (run row11714Orientation.signs 21 0x71b8b198b19771858175519491548592958291b7518782b5b174859274a997b8b98782b686959765b952))).map Grid.toRows)
private def box11714_6_gram9_run0 : Option (Grid 12) := box11714_6_gram9_run0Rows.map Grid.ofRows
private theorem box11714_6_gram9_run0_eq : (box11714_6_gram1_right.bind (run row11714Orientation.signs 21 0x71b8b198b19771858175519491548592958291b7518782b5b174859274a997b8b98782b686959765b952)) = box11714_6_gram9_run0 := by decide +kernel

private theorem box11714_6_gram9_run : box11714_6_gram1_right.bind (run row11714Orientation.signs 21 0x71b8b198b19771858175519491548592958291b7518782b5b174859274a997b8b98782b686959765b952) = box11714_6_gram9_run0 :=
  box11714_6_gram9_run0_eq

def box11714_6_gram9 : Tree 12 := .close 21 0x71b8b198b19771858175519491548592958291b7518782b5b174859274a997b8b98782b686959765b952
private theorem box11714_6_gram9_checked : box11714_6_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11714_6_gram9_run (by decide +kernel)

def box11714_6_gram1 : Tree 12 := .split 0 0x0 5 9 (109677779334765) box11714_6_gram2 box11714_6_gram9
private theorem box11714_6_gram1_checked : box11714_6_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_6_gram1_run box11714_6_gram1_left_eq box11714_6_gram1_right_eq box11714_6_gram2_checked box11714_6_gram9_checked

private def box11714_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_6_gram0_right.bind (run row11714Orientation.signs 20 0xa860a63060a8a086a0826052508785b682b6b2656574756474a963a986a7a687869597657465a654))).map Grid.toRows)
private def box11714_6_gram10_run0 : Option (Grid 12) := box11714_6_gram10_run0Rows.map Grid.ofRows
private theorem box11714_6_gram10_run0_eq : (box11714_6_gram0_right.bind (run row11714Orientation.signs 20 0xa860a63060a8a086a0826052508785b682b6b2656574756474a963a986a7a687869597657465a654)) = box11714_6_gram10_run0 := by decide +kernel

private theorem box11714_6_gram10_run : box11714_6_gram0_right.bind (run row11714Orientation.signs 20 0xa860a63060a8a086a0826052508785b682b6b2656574756474a963a986a7a687869597657465a654) = box11714_6_gram10_run0 :=
  box11714_6_gram10_run0_eq

def box11714_6_gram10 : Tree 12 := .close 20 0xa860a63060a8a086a0826052508785b682b6b2656574756474a963a986a7a687869597657465a654
private theorem box11714_6_gram10_checked : box11714_6_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11714_6_gram10_run (by decide +kernel)

def box11714_6_gram0 : Tree 12 := .split 31 0x75a885b7ba87a4b574b574a5b2a5b183a083b1738173a073321087ba75ba75a8b3a885b7a3b7ba87b387a387a4b5708387ba75a8b3a8ba8787ba82a5ba75 5 6 (111278089837795) box11714_6_gram1 box11714_6_gram10
private theorem box11714_6_gram0_checked : box11714_6_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_6_start = true :=
  Tree.checkToFrom_split_eq box11714_6_gram0_run box11714_6_gram0_left_eq box11714_6_gram0_right_eq box11714_6_gram1_checked box11714_6_gram10_checked

def box11714_6 : CoherenceTree 12 := .box box11714_6_gram0

theorem box11714_6_checked : box11714_6.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11714_6_gram0)
    box11714_6_start_eq box11714_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
