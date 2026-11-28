module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11714_7_start : Option (Grid 12) := box11714_7_startRows.map Grid.ofRows
private theorem box11714_7_start_eq : (some (angleStart row11714Pattern row11714Cuts (206373934487043, 206743370393976))) = box11714_7_start := by decide +kernel

private def box11714_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_start.bind (run row11714Orientation.signs 32 0x85b7ba87b387a38774b582b574a5b2a5b1837083b1738173a07393a287ba85ba75ba75a885b7a3b7ba87b387a387a4b5a0837083321087ba75a8b3a885b7a3b7ba8787baba75))).map Grid.toRows)
private def box11714_7_gram0_run0 : Option (Grid 12) := box11714_7_gram0_run0Rows.map Grid.ofRows
private theorem box11714_7_gram0_run0_eq : (box11714_7_start.bind (run row11714Orientation.signs 32 0x85b7ba87b387a38774b582b574a5b2a5b1837083b1738173a07393a287ba85ba75ba75a885b7a3b7ba87b387a387a4b5a0837083321087ba75a8b3a885b7a3b7ba8787baba75)) = box11714_7_gram0_run0 := by decide +kernel

private def box11714_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram0_run0.bind (run row11714Orientation.signs 3 0x85b7ba87b387))).map Grid.toRows)
private def box11714_7_gram0_run32 : Option (Grid 12) := box11714_7_gram0_run32Rows.map Grid.ofRows
private theorem box11714_7_gram0_run32_eq : (box11714_7_gram0_run0.bind (run row11714Orientation.signs 3 0x85b7ba87b387)) = box11714_7_gram0_run32 := by decide +kernel

private theorem box11714_7_gram0_run : box11714_7_start.bind (run row11714Orientation.signs 35 0x85b7ba87b387a38774b582b574a5b2a5b1837083b1738173a07393a287ba85ba75ba75a885b7a3b7ba87b387a387a4b5a0837083321087ba75a8b3a885b7a3b7ba8787baba75) = box11714_7_gram0_run32 :=
  run_from_eq row11714Orientation.signs 32 3 0x85b7ba87b387a38774b582b574a5b2a5b1837083b1738173a07393a287ba85ba75ba75a885b7a3b7ba87b387a387a4b5a0837083321087ba75a8b3a885b7a3b7ba8787baba75 box11714_7_gram0_run0_eq (box11714_7_gram0_run32_eq)

private def box11714_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram0_run32 0 0 5 9 (109226899768132) false).map Grid.toRows)
private def box11714_7_gram0_left : Option (Grid 12) := box11714_7_gram0_leftRows.map Grid.ofRows
private theorem box11714_7_gram0_left_eq : splitChild? row11714Orientation.signs box11714_7_gram0_run32 0 0 5 9 (109226899768132) false = box11714_7_gram0_left := by decide +kernel

private def box11714_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram0_run32 0 0 5 9 (109226899768132) true).map Grid.toRows)
private def box11714_7_gram0_right : Option (Grid 12) := box11714_7_gram0_rightRows.map Grid.ofRows
private theorem box11714_7_gram0_right_eq : splitChild? row11714Orientation.signs box11714_7_gram0_run32 0 0 5 9 (109226899768132) true = box11714_7_gram0_right := by decide +kernel

private def box11714_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram0_left.bind (run row11714Orientation.signs 2 0x74baa495))).map Grid.toRows)
private def box11714_7_gram1_run0 : Option (Grid 12) := box11714_7_gram1_run0Rows.map Grid.ofRows
private theorem box11714_7_gram1_run0_eq : (box11714_7_gram0_left.bind (run row11714Orientation.signs 2 0x74baa495)) = box11714_7_gram1_run0 := by decide +kernel

private theorem box11714_7_gram1_run : box11714_7_gram0_left.bind (run row11714Orientation.signs 2 0x74baa495) = box11714_7_gram1_run0 :=
  box11714_7_gram1_run0_eq

private def box11714_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram1_run0 0 0 5 6 (92949892627429) false).map Grid.toRows)
private def box11714_7_gram1_left : Option (Grid 12) := box11714_7_gram1_leftRows.map Grid.ofRows
private theorem box11714_7_gram1_left_eq : splitChild? row11714Orientation.signs box11714_7_gram1_run0 0 0 5 6 (92949892627429) false = box11714_7_gram1_left := by decide +kernel

private def box11714_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram1_run0 0 0 5 6 (92949892627429) true).map Grid.toRows)
private def box11714_7_gram1_right : Option (Grid 12) := box11714_7_gram1_rightRows.map Grid.ofRows
private theorem box11714_7_gram1_right_eq : splitChild? row11714Orientation.signs box11714_7_gram1_run0 0 0 5 6 (92949892627429) true = box11714_7_gram1_right := by decide +kernel

private theorem box11714_7_gram2_run : box11714_7_gram1_left.bind (run row11714Orientation.signs 0 0x0) = box11714_7_gram1_left :=
  run_from_zero row11714Orientation.signs 0 box11714_7_gram1_left

private def box11714_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram1_left 0 0 5 9 (65186750620456) false).map Grid.toRows)
private def box11714_7_gram2_left : Option (Grid 12) := box11714_7_gram2_leftRows.map Grid.ofRows
private theorem box11714_7_gram2_left_eq : splitChild? row11714Orientation.signs box11714_7_gram1_left 0 0 5 9 (65186750620456) false = box11714_7_gram2_left := by decide +kernel

private def box11714_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram1_left 0 0 5 9 (65186750620456) true).map Grid.toRows)
private def box11714_7_gram2_right : Option (Grid 12) := box11714_7_gram2_rightRows.map Grid.ofRows
private theorem box11714_7_gram2_right_eq : splitChild? row11714Orientation.signs box11714_7_gram1_left 0 0 5 9 (65186750620456) true = box11714_7_gram2_right := by decide +kernel

private def box11714_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram2_left.bind (run row11714Orientation.signs 3 0xa49595a4a495))).map Grid.toRows)
private def box11714_7_gram3_run0 : Option (Grid 12) := box11714_7_gram3_run0Rows.map Grid.ofRows
private theorem box11714_7_gram3_run0_eq : (box11714_7_gram2_left.bind (run row11714Orientation.signs 3 0xa49595a4a495)) = box11714_7_gram3_run0 := by decide +kernel

private theorem box11714_7_gram3_run : box11714_7_gram2_left.bind (run row11714Orientation.signs 3 0xa49595a4a495) = box11714_7_gram3_run0 :=
  box11714_7_gram3_run0_eq

def box11714_7_gram3 : Tree 12 := .close 3 0xa49595a4a495
private theorem box11714_7_gram3_checked : box11714_7_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_7_gram3_run (by decide +kernel)

private def box11714_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram2_right.bind (run row11714Orientation.signs 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320403142baa495))).map Grid.toRows)
private def box11714_7_gram4_run0 : Option (Grid 12) := box11714_7_gram4_run0Rows.map Grid.ofRows
private theorem box11714_7_gram4_run0_eq : (box11714_7_gram2_right.bind (run row11714Orientation.signs 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320403142baa495)) = box11714_7_gram4_run0 := by decide +kernel

private theorem box11714_7_gram4_run : box11714_7_gram2_right.bind (run row11714Orientation.signs 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320403142baa495) = box11714_7_gram4_run0 :=
  box11714_7_gram4_run0_eq

private def box11714_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram4_run0 0 0 5 6 (57048247050104) false).map Grid.toRows)
private def box11714_7_gram4_left : Option (Grid 12) := box11714_7_gram4_leftRows.map Grid.ofRows
private theorem box11714_7_gram4_left_eq : splitChild? row11714Orientation.signs box11714_7_gram4_run0 0 0 5 6 (57048247050104) false = box11714_7_gram4_left := by decide +kernel

private def box11714_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram4_run0 0 0 5 6 (57048247050104) true).map Grid.toRows)
private def box11714_7_gram4_right : Option (Grid 12) := box11714_7_gram4_rightRows.map Grid.ofRows
private theorem box11714_7_gram4_right_eq : splitChild? row11714Orientation.signs box11714_7_gram4_run0 0 0 5 6 (57048247050104) true = box11714_7_gram4_right := by decide +kernel

private def box11714_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram4_left.bind (run row11714Orientation.signs 1 0xb652))).map Grid.toRows)
private def box11714_7_gram5_run0 : Option (Grid 12) := box11714_7_gram5_run0Rows.map Grid.ofRows
private theorem box11714_7_gram5_run0_eq : (box11714_7_gram4_left.bind (run row11714Orientation.signs 1 0xb652)) = box11714_7_gram5_run0 := by decide +kernel

private theorem box11714_7_gram5_run : box11714_7_gram4_left.bind (run row11714Orientation.signs 1 0xb652) = box11714_7_gram5_run0 :=
  box11714_7_gram5_run0_eq

def box11714_7_gram5 : Tree 12 := .close 1 0xb652
private theorem box11714_7_gram5_checked : box11714_7_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_7_gram5_run (by decide +kernel)

private def box11714_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram4_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432091b4b174324140312130432082ba42bab98797657465b2653241403121304320))).map Grid.toRows)
private def box11714_7_gram6_run0 : Option (Grid 12) := box11714_7_gram6_run0Rows.map Grid.ofRows
private theorem box11714_7_gram6_run0_eq : (box11714_7_gram4_right.bind (run row11714Orientation.signs 32 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432091b4b174324140312130432082ba42bab98797657465b2653241403121304320)) = box11714_7_gram6_run0 := by decide +kernel

private def box11714_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram6_run0.bind (run row11714Orientation.signs 24 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320))).map Grid.toRows)
private def box11714_7_gram6_run32 : Option (Grid 12) := box11714_7_gram6_run32Rows.map Grid.ofRows
private theorem box11714_7_gram6_run32_eq : (box11714_7_gram6_run0.bind (run row11714Orientation.signs 24 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320)) = box11714_7_gram6_run32 := by decide +kernel

private theorem box11714_7_gram6_run : box11714_7_gram4_right.bind (run row11714Orientation.signs 56 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432091b4b174324140312130432082ba42bab98797657465b2653241403121304320) = box11714_7_gram6_run32 :=
  run_from_eq row11714Orientation.signs 32 24 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432091b4b174324140312130432082ba42bab98797657465b2653241403121304320 box11714_7_gram6_run0_eq (box11714_7_gram6_run32_eq)

private def box11714_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram6_run32 0 0 5 9 (87206825194294) false).map Grid.toRows)
private def box11714_7_gram6_left : Option (Grid 12) := box11714_7_gram6_leftRows.map Grid.ofRows
private theorem box11714_7_gram6_left_eq : splitChild? row11714Orientation.signs box11714_7_gram6_run32 0 0 5 9 (87206825194294) false = box11714_7_gram6_left := by decide +kernel

private def box11714_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram6_run32 0 0 5 9 (87206825194294) true).map Grid.toRows)
private def box11714_7_gram6_right : Option (Grid 12) := box11714_7_gram6_rightRows.map Grid.ofRows
private theorem box11714_7_gram6_right_eq : splitChild? row11714Orientation.signs box11714_7_gram6_run32 0 0 5 9 (87206825194294) true = box11714_7_gram6_right := by decide +kernel

private def box11714_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram6_left.bind (run row11714Orientation.signs 32 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a1329132324140312130432021a8a3b763959365a1b45394a194b183b3a291a281a2a13232414031402121402130432093655394a194324140312130432074baa49542953241403121304320))).map Grid.toRows)
private def box11714_7_gram7_run0 : Option (Grid 12) := box11714_7_gram7_run0Rows.map Grid.ofRows
private theorem box11714_7_gram7_run0_eq : (box11714_7_gram6_left.bind (run row11714Orientation.signs 32 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a1329132324140312130432021a8a3b763959365a1b45394a194b183b3a291a281a2a13232414031402121402130432093655394a194324140312130432074baa49542953241403121304320)) = box11714_7_gram7_run0 := by decide +kernel

private def box11714_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram7_run0.bind (run row11714Orientation.signs 32 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a13291323241403121304320))).map Grid.toRows)
private def box11714_7_gram7_run32 : Option (Grid 12) := box11714_7_gram7_run32Rows.map Grid.ofRows
private theorem box11714_7_gram7_run32_eq : (box11714_7_gram7_run0.bind (run row11714Orientation.signs 32 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a13291323241403121304320)) = box11714_7_gram7_run32 := by decide +kernel

private def box11714_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram7_run32.bind (run row11714Orientation.signs 20 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783))).map Grid.toRows)
private def box11714_7_gram7_run64 : Option (Grid 12) := box11714_7_gram7_run64Rows.map Grid.ofRows
private theorem box11714_7_gram7_run64_eq : (box11714_7_gram7_run32.bind (run row11714Orientation.signs 20 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783)) = box11714_7_gram7_run64 := by decide +kernel

private theorem box11714_7_gram7_run : box11714_7_gram6_left.bind (run row11714Orientation.signs 84 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a1329132324140312130432021a8a3b763959365a1b45394a194b183b3a291a281a2a13232414031402121402130432093655394a194324140312130432074baa49542953241403121304320) = box11714_7_gram7_run64 :=
  run_from_eq row11714Orientation.signs 32 52 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a1329132324140312130432021a8a3b763959365a1b45394a194b183b3a291a281a2a13232414031402121402130432093655394a194324140312130432074baa49542953241403121304320 box11714_7_gram7_run0_eq (run_from_eq row11714Orientation.signs 32 20 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a13291323241403121304320 box11714_7_gram7_run32_eq (box11714_7_gram7_run64_eq))

def box11714_7_gram7 : Tree 12 := .close 84 0xb7808720721087ba82ba72ba21ba70b872a8b1a871a880b781a7ba87a187b08770b4b0a4a194b783a873a073b3a2b0629132813287a182314031a321402121304320321021a8b0a8a08770b4a194a073b043604381a2b06260525042a1329132324140312130432021a8a3b763959365a1b45394a194b183b3a291a281a2a13232414031402121402130432093655394a194324140312130432074baa49542953241403121304320
private theorem box11714_7_gram7_checked : box11714_7_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_7_gram7_run (by decide +kernel)

private def box11714_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram6_right.bind (run row11714Orientation.signs 32 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b06250629132324140312130432092b682b693655394604360a28592a08232414031432075a974a964a997b886a7b987a687638782b6a6958695a49582954295b965976593655394))).map Grid.toRows)
private def box11714_7_gram8_run0 : Option (Grid 12) := box11714_7_gram8_run0Rows.map Grid.ofRows
private theorem box11714_7_gram8_run0_eq : (box11714_7_gram6_right.bind (run row11714Orientation.signs 32 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b06250629132324140312130432092b682b693655394604360a28592a08232414031432075a974a964a997b886a7b987a687638782b6a6958695a49582954295b965976593655394)) = box11714_7_gram8_run0 := by decide +kernel

private def box11714_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram8_run0.bind (run row11714Orientation.signs 32 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b062506291323241))).map Grid.toRows)
private def box11714_7_gram8_run32 : Option (Grid 12) := box11714_7_gram8_run32Rows.map Grid.ofRows
private theorem box11714_7_gram8_run32_eq : (box11714_7_gram8_run0.bind (run row11714Orientation.signs 32 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b062506291323241)) = box11714_7_gram8_run32 := by decide +kernel

private def box11714_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram8_run32.bind (run row11714Orientation.signs 1 0x8573))).map Grid.toRows)
private def box11714_7_gram8_run64 : Option (Grid 12) := box11714_7_gram8_run64Rows.map Grid.ofRows
private theorem box11714_7_gram8_run64_eq : (box11714_7_gram8_run32.bind (run row11714Orientation.signs 1 0x8573)) = box11714_7_gram8_run64 := by decide +kernel

private theorem box11714_7_gram8_run : box11714_7_gram6_right.bind (run row11714Orientation.signs 65 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b06250629132324140312130432092b682b693655394604360a28592a08232414031432075a974a964a997b886a7b987a687638782b6a6958695a49582954295b965976593655394) = box11714_7_gram8_run64 :=
  run_from_eq row11714Orientation.signs 32 33 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b06250629132324140312130432092b682b693655394604360a28592a08232414031432075a974a964a997b886a7b987a687638782b6a6958695a49582954295b965976593655394 box11714_7_gram8_run0_eq (run_from_eq row11714Orientation.signs 32 1 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b062506291323241 box11714_7_gram8_run32_eq (box11714_7_gram8_run64_eq))

def box11714_7_gram8 : Tree 12 := .close 65 0x857385b2536287a175a182317580a1302130a310321021a8a1b7b1875187a0878175a0b470b4a19451946374b1834073b043b3a2859253925082b06250629132324140312130432092b682b693655394604360a28592a08232414031432075a974a964a997b886a7b987a687638782b6a6958695a49582954295b965976593655394
private theorem box11714_7_gram8_checked : box11714_7_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_7_gram8_run (by decide +kernel)

def box11714_7_gram6 : Tree 12 := .split 56 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140312130432091b4b174324140312130432082ba42bab98797657465b2653241403121304320 5 9 (87206825194294) box11714_7_gram7 box11714_7_gram8
private theorem box11714_7_gram6_checked : box11714_7_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_7_gram6_run box11714_7_gram6_left_eq box11714_7_gram6_right_eq box11714_7_gram7_checked box11714_7_gram8_checked

def box11714_7_gram4 : Tree 12 := .split 27 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320403142baa495 5 6 (57048247050104) box11714_7_gram5 box11714_7_gram6
private theorem box11714_7_gram4_checked : box11714_7_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_7_gram4_run box11714_7_gram4_left_eq box11714_7_gram4_right_eq box11714_7_gram5_checked box11714_7_gram6_checked

def box11714_7_gram2 : Tree 12 := .split 0 0x0 5 9 (65186750620456) box11714_7_gram3 box11714_7_gram4
private theorem box11714_7_gram2_checked : box11714_7_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_7_gram2_run box11714_7_gram2_left_eq box11714_7_gram2_right_eq box11714_7_gram3_checked box11714_7_gram4_checked

private def box11714_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram1_right.bind (run row11714Orientation.signs 4 0x657486a77564a654))).map Grid.toRows)
private def box11714_7_gram9_run0 : Option (Grid 12) := box11714_7_gram9_run0Rows.map Grid.ofRows
private theorem box11714_7_gram9_run0_eq : (box11714_7_gram1_right.bind (run row11714Orientation.signs 4 0x657486a77564a654)) = box11714_7_gram9_run0 := by decide +kernel

private theorem box11714_7_gram9_run : box11714_7_gram1_right.bind (run row11714Orientation.signs 4 0x657486a77564a654) = box11714_7_gram9_run0 :=
  box11714_7_gram9_run0_eq

private def box11714_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram9_run0 0 0 5 9 (65186750620456) false).map Grid.toRows)
private def box11714_7_gram9_left : Option (Grid 12) := box11714_7_gram9_leftRows.map Grid.ofRows
private theorem box11714_7_gram9_left_eq : splitChild? row11714Orientation.signs box11714_7_gram9_run0 0 0 5 9 (65186750620456) false = box11714_7_gram9_left := by decide +kernel

private def box11714_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_7_gram9_run0 0 0 5 9 (65186750620456) true).map Grid.toRows)
private def box11714_7_gram9_right : Option (Grid 12) := box11714_7_gram9_rightRows.map Grid.ofRows
private theorem box11714_7_gram9_right_eq : splitChild? row11714Orientation.signs box11714_7_gram9_run0 0 0 5 9 (65186750620456) true = box11714_7_gram9_right := by decide +kernel

private def box11714_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram9_left.bind (run row11714Orientation.signs 3 0xa49595a4a495))).map Grid.toRows)
private def box11714_7_gram10_run0 : Option (Grid 12) := box11714_7_gram10_run0Rows.map Grid.ofRows
private theorem box11714_7_gram10_run0_eq : (box11714_7_gram9_left.bind (run row11714Orientation.signs 3 0xa49595a4a495)) = box11714_7_gram10_run0 := by decide +kernel

private theorem box11714_7_gram10_run : box11714_7_gram9_left.bind (run row11714Orientation.signs 3 0xa49595a4a495) = box11714_7_gram10_run0 :=
  box11714_7_gram10_run0_eq

def box11714_7_gram10 : Tree 12 := .close 3 0xa49595a4a495
private theorem box11714_7_gram10_checked : box11714_7_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box11714_7_gram10_run (by decide +kernel)

private def box11714_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram9_right.bind (run row11714Orientation.signs 32 0x50b7b087508785b6b7968796b986869570857564b0a280a285926582a08250828562b0625062605282a074a964a997b860a886a7b987a687a087508785b682b687968695a4959765b952))).map Grid.toRows)
private def box11714_7_gram11_run0 : Option (Grid 12) := box11714_7_gram11_run0Rows.map Grid.ofRows
private theorem box11714_7_gram11_run0_eq : (box11714_7_gram9_right.bind (run row11714Orientation.signs 32 0x50b7b087508785b6b7968796b986869570857564b0a280a285926582a08250828562b0625062605282a074a964a997b860a886a7b987a687a087508785b682b687968695a4959765b952)) = box11714_7_gram11_run0 := by decide +kernel

private def box11714_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram11_run0.bind (run row11714Orientation.signs 5 0x50b7b087508785b6b796))).map Grid.toRows)
private def box11714_7_gram11_run32 : Option (Grid 12) := box11714_7_gram11_run32Rows.map Grid.ofRows
private theorem box11714_7_gram11_run32_eq : (box11714_7_gram11_run0.bind (run row11714Orientation.signs 5 0x50b7b087508785b6b796)) = box11714_7_gram11_run32 := by decide +kernel

private theorem box11714_7_gram11_run : box11714_7_gram9_right.bind (run row11714Orientation.signs 37 0x50b7b087508785b6b7968796b986869570857564b0a280a285926582a08250828562b0625062605282a074a964a997b860a886a7b987a687a087508785b682b687968695a4959765b952) = box11714_7_gram11_run32 :=
  run_from_eq row11714Orientation.signs 32 5 0x50b7b087508785b6b7968796b986869570857564b0a280a285926582a08250828562b0625062605282a074a964a997b860a886a7b987a687a087508785b682b687968695a4959765b952 box11714_7_gram11_run0_eq (box11714_7_gram11_run32_eq)

def box11714_7_gram11 : Tree 12 := .close 37 0x50b7b087508785b6b7968796b986869570857564b0a280a285926582a08250828562b0625062605282a074a964a997b860a886a7b987a687a087508785b682b687968695a4959765b952
private theorem box11714_7_gram11_checked : box11714_7_gram11.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11714_7_gram11_run (by decide +kernel)

def box11714_7_gram9 : Tree 12 := .split 4 0x657486a77564a654 5 9 (65186750620456) box11714_7_gram10 box11714_7_gram11
private theorem box11714_7_gram9_checked : box11714_7_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_7_gram9_run box11714_7_gram9_left_eq box11714_7_gram9_right_eq box11714_7_gram10_checked box11714_7_gram11_checked

def box11714_7_gram1 : Tree 12 := .split 2 0x74baa495 5 6 (92949892627429) box11714_7_gram2 box11714_7_gram9
private theorem box11714_7_gram1_checked : box11714_7_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_7_gram1_run box11714_7_gram1_left_eq box11714_7_gram1_right_eq box11714_7_gram2_checked box11714_7_gram9_checked

private def box11714_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_7_gram0_right.bind (run row11714Orientation.signs 25 0xb1a7b187a187a1b5b1a5a19571858175a194519491548592958291b7518782b5b174859274a997b8b98782b686959765b952))).map Grid.toRows)
private def box11714_7_gram12_run0 : Option (Grid 12) := box11714_7_gram12_run0Rows.map Grid.ofRows
private theorem box11714_7_gram12_run0_eq : (box11714_7_gram0_right.bind (run row11714Orientation.signs 25 0xb1a7b187a187a1b5b1a5a19571858175a194519491548592958291b7518782b5b174859274a997b8b98782b686959765b952)) = box11714_7_gram12_run0 := by decide +kernel

private theorem box11714_7_gram12_run : box11714_7_gram0_right.bind (run row11714Orientation.signs 25 0xb1a7b187a187a1b5b1a5a19571858175a194519491548592958291b7518782b5b174859274a997b8b98782b686959765b952) = box11714_7_gram12_run0 :=
  box11714_7_gram12_run0_eq

def box11714_7_gram12 : Tree 12 := .close 25 0xb1a7b187a187a1b5b1a5a19571858175a194519491548592958291b7518782b5b174859274a997b8b98782b686959765b952
private theorem box11714_7_gram12_checked : box11714_7_gram12.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11714_7_gram12_run (by decide +kernel)

def box11714_7_gram0 : Tree 12 := .split 35 0x85b7ba87b387a38774b582b574a5b2a5b1837083b1738173a07393a287ba85ba75ba75a885b7a3b7ba87b387a387a4b5a0837083321087ba75a8b3a885b7a3b7ba8787baba75 5 9 (109226899768132) box11714_7_gram1 box11714_7_gram12
private theorem box11714_7_gram0_checked : box11714_7_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_7_start = true :=
  Tree.checkToFrom_split_eq box11714_7_gram0_run box11714_7_gram0_left_eq box11714_7_gram0_right_eq box11714_7_gram1_checked box11714_7_gram12_checked

def box11714_7 : CoherenceTree 12 := .box box11714_7_gram0

theorem box11714_7_checked : box11714_7.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11714_7_gram0)
    box11714_7_start_eq box11714_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
