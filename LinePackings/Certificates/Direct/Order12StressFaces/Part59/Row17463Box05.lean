module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17463_5_start : Option (Grid 12) := box17463_5_startRows.map Grid.ofRows
private theorem box17463_5_start_eq : (some (angleStart row17463Pattern row17463Cuts (207482242207841, 207851678114774))) = box17463_5_start := by decide +kernel

private def box17463_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_start.bind (run row17463Orientation.signs 13 0x64bab6a4b67440312130321064bab6a2b6722130321021a8b287))).map Grid.toRows)
private def box17463_5_gram0_run0 : Option (Grid 12) := box17463_5_gram0_run0Rows.map Grid.ofRows
private theorem box17463_5_gram0_run0_eq : (box17463_5_start.bind (run row17463Orientation.signs 13 0x64bab6a4b67440312130321064bab6a2b6722130321021a8b287)) = box17463_5_gram0_run0 := by decide +kernel

private theorem box17463_5_gram0_run : box17463_5_start.bind (run row17463Orientation.signs 13 0x64bab6a4b67440312130321064bab6a2b6722130321021a8b287) = box17463_5_gram0_run0 :=
  box17463_5_gram0_run0_eq

private def box17463_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_5_gram0_run0 0 0 7 10 (-142323859067293) false).map Grid.toRows)
private def box17463_5_gram0_left : Option (Grid 12) := box17463_5_gram0_leftRows.map Grid.ofRows
private theorem box17463_5_gram0_left_eq : splitChild? row17463Orientation.signs box17463_5_gram0_run0 0 0 7 10 (-142323859067293) false = box17463_5_gram0_left := by decide +kernel

private def box17463_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_5_gram0_run0 0 0 7 10 (-142323859067293) true).map Grid.toRows)
private def box17463_5_gram0_right : Option (Grid 12) := box17463_5_gram0_rightRows.map Grid.ofRows
private theorem box17463_5_gram0_right_eq : splitChild? row17463Orientation.signs box17463_5_gram0_run0 0 0 7 10 (-142323859067293) true = box17463_5_gram0_right := by decide +kernel

private def box17463_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram0_left.bind (run row17463Orientation.signs 21 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b674))).map Grid.toRows)
private def box17463_5_gram1_run0 : Option (Grid 12) := box17463_5_gram1_run0Rows.map Grid.ofRows
private theorem box17463_5_gram1_run0_eq : (box17463_5_gram0_left.bind (run row17463Orientation.signs 21 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b674)) = box17463_5_gram1_run0 := by decide +kernel

private theorem box17463_5_gram1_run : box17463_5_gram0_left.bind (run row17463Orientation.signs 21 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b674) = box17463_5_gram1_run0 :=
  box17463_5_gram1_run0_eq

private def box17463_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_5_gram1_run0 0 0 7 10 (-175087768591034) false).map Grid.toRows)
private def box17463_5_gram1_left : Option (Grid 12) := box17463_5_gram1_leftRows.map Grid.ofRows
private theorem box17463_5_gram1_left_eq : splitChild? row17463Orientation.signs box17463_5_gram1_run0 0 0 7 10 (-175087768591034) false = box17463_5_gram1_left := by decide +kernel

private def box17463_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_5_gram1_run0 0 0 7 10 (-175087768591034) true).map Grid.toRows)
private def box17463_5_gram1_right : Option (Grid 12) := box17463_5_gram1_rightRows.map Grid.ofRows
private theorem box17463_5_gram1_right_eq : splitChild? row17463Orientation.signs box17463_5_gram1_run0 0 0 7 10 (-175087768591034) true = box17463_5_gram1_right := by decide +kernel

private def box17463_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram1_left.bind (run row17463Orientation.signs 14 0xa98598a2a964926464bab67474ba64ba42bab6a7b2a7b276a276b9a4))).map Grid.toRows)
private def box17463_5_gram2_run0 : Option (Grid 12) := box17463_5_gram2_run0Rows.map Grid.ofRows
private theorem box17463_5_gram2_run0_eq : (box17463_5_gram1_left.bind (run row17463Orientation.signs 14 0xa98598a2a964926464bab67474ba64ba42bab6a7b2a7b276a276b9a4)) = box17463_5_gram2_run0 := by decide +kernel

private theorem box17463_5_gram2_run : box17463_5_gram1_left.bind (run row17463Orientation.signs 14 0xa98598a2a964926464bab67474ba64ba42bab6a7b2a7b276a276b9a4) = box17463_5_gram2_run0 :=
  box17463_5_gram2_run0_eq

private def box17463_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_5_gram2_run0 0 0 7 10 (-191469723352904) false).map Grid.toRows)
private def box17463_5_gram2_left : Option (Grid 12) := box17463_5_gram2_leftRows.map Grid.ofRows
private theorem box17463_5_gram2_left_eq : splitChild? row17463Orientation.signs box17463_5_gram2_run0 0 0 7 10 (-191469723352904) false = box17463_5_gram2_left := by decide +kernel

private def box17463_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_5_gram2_run0 0 0 7 10 (-191469723352904) true).map Grid.toRows)
private def box17463_5_gram2_right : Option (Grid 12) := box17463_5_gram2_rightRows.map Grid.ofRows
private theorem box17463_5_gram2_right_eq : splitChild? row17463Orientation.signs box17463_5_gram2_run0 0 0 7 10 (-191469723352904) true = box17463_5_gram2_right := by decide +kernel

private def box17463_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram2_left.bind (run row17463Orientation.signs 32 0x1093914391b29042403143212130321042ba21b994b7b297409797a692a692a5b985a985a5b4b574b964a964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276))).map Grid.toRows)
private def box17463_5_gram3_run0 : Option (Grid 12) := box17463_5_gram3_run0Rows.map Grid.ofRows
private theorem box17463_5_gram3_run0_eq : (box17463_5_gram2_left.bind (run row17463Orientation.signs 32 0x1093914391b29042403143212130321042ba21b994b7b297409797a692a692a5b985a985a5b4b574b964a964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276)) = box17463_5_gram3_run0 := by decide +kernel

private def box17463_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram3_run0.bind (run row17463Orientation.signs 2 0x10939143))).map Grid.toRows)
private def box17463_5_gram3_run32 : Option (Grid 12) := box17463_5_gram3_run32Rows.map Grid.ofRows
private theorem box17463_5_gram3_run32_eq : (box17463_5_gram3_run0.bind (run row17463Orientation.signs 2 0x10939143)) = box17463_5_gram3_run32 := by decide +kernel

private theorem box17463_5_gram3_run : box17463_5_gram2_left.bind (run row17463Orientation.signs 34 0x1093914391b29042403143212130321042ba21b994b7b297409797a692a692a5b985a985a5b4b574b964a964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276) = box17463_5_gram3_run32 :=
  run_from_eq row17463Orientation.signs 32 2 0x1093914391b29042403143212130321042ba21b994b7b297409797a692a692a5b985a985a5b4b574b964a964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276 box17463_5_gram3_run0_eq (box17463_5_gram3_run32_eq)

def box17463_5_gram3 : Tree 12 := .close 34 0x1093914391b29042403143212130321042ba21b994b7b297409797a692a692a5b985a985a5b4b574b964a964914398a2b5a2432074ba64ba42bab9a7b6a7b2a792a6a276
private theorem box17463_5_gram3_checked : box17463_5_gram3.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box17463_5_gram3_run (by decide +kernel)

private def box17463_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram2_right.bind (run row17463Orientation.signs 32 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5b985a98598b4a5b4b5746574b964a964b983a8b287b284b2a1b298a2b5a265a2b382a0623241b32121304320321074ba64ba42ba21a8b9a7b6a7b2a792a6a276))).map Grid.toRows)
private def box17463_5_gram4_run0 : Option (Grid 12) := box17463_5_gram4_run0Rows.map Grid.ofRows
private theorem box17463_5_gram4_run0_eq : (box17463_5_gram2_right.bind (run row17463Orientation.signs 32 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5b985a98598b4a5b4b5746574b964a964b983a8b287b284b2a1b298a2b5a265a2b382a0623241b32121304320321074ba64ba42ba21a8b9a7b6a7b2a792a6a276)) = box17463_5_gram4_run0 := by decide +kernel

private def box17463_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram4_run0.bind (run row17463Orientation.signs 32 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5))).map Grid.toRows)
private def box17463_5_gram4_run32 : Option (Grid 12) := box17463_5_gram4_run32Rows.map Grid.ofRows
private theorem box17463_5_gram4_run32_eq : (box17463_5_gram4_run0.bind (run row17463Orientation.signs 32 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5)) = box17463_5_gram4_run32 := by decide +kernel

private def box17463_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram4_run32.bind (run row17463Orientation.signs 2 0x10939183))).map Grid.toRows)
private def box17463_5_gram4_run64 : Option (Grid 12) := box17463_5_gram4_run64Rows.map Grid.ofRows
private theorem box17463_5_gram4_run64_eq : (box17463_5_gram4_run32.bind (run row17463Orientation.signs 2 0x10939183)) = box17463_5_gram4_run64 := by decide +kernel

private theorem box17463_5_gram4_run : box17463_5_gram2_right.bind (run row17463Orientation.signs 66 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5b985a98598b4a5b4b5746574b964a964b983a8b287b284b2a1b298a2b5a265a2b382a0623241b32121304320321074ba64ba42ba21a8b9a7b6a7b2a792a6a276) = box17463_5_gram4_run64 :=
  run_from_eq row17463Orientation.signs 32 34 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5b985a98598b4a5b4b5746574b964a964b983a8b287b284b2a1b298a2b5a265a2b382a0623241b32121304320321074ba64ba42ba21a8b9a7b6a7b2a792a6a276 box17463_5_gram4_run0_eq (run_from_eq row17463Orientation.signs 32 2 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5 box17463_5_gram4_run32_eq (box17463_5_gram4_run64_eq))

def box17463_5_gram4 : Tree 12 := .close 66 0x109391839083914391b281b298a290a280a2b982a041403143212130321021a8a8b782b7409797a692a6a0968795a9859475a5b4b574a8b287b27562803298a797a682a5b985a98598b4a5b4b5746574b964a964b983a8b287b284b2a1b298a2b5a265a2b382a0623241b32121304320321074ba64ba42ba21a8b9a7b6a7b2a792a6a276
private theorem box17463_5_gram4_checked : box17463_5_gram4.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box17463_5_gram4_run (by decide +kernel)

def box17463_5_gram2 : Tree 12 := .split 14 0xa98598a2a964926464bab67474ba64ba42bab6a7b2a7b276a276b9a4 7 10 (-191469723352904) box17463_5_gram3 box17463_5_gram4
private theorem box17463_5_gram2_checked : box17463_5_gram2.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17463_5_gram2_run box17463_5_gram2_left_eq box17463_5_gram2_right_eq box17463_5_gram3_checked box17463_5_gram4_checked

private def box17463_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram1_right.bind (run row17463Orientation.signs 32 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a18298714031b321213043207120321064ba42ba21a8b27682a571b4b6a47094914387b2b6a2a0624031432121304320321074ba64ba42ba21a8b6a7b2a7a276b6a4))).map Grid.toRows)
private def box17463_5_gram5_run0 : Option (Grid 12) := box17463_5_gram5_run0Rows.map Grid.ofRows
private theorem box17463_5_gram5_run0_eq : (box17463_5_gram1_right.bind (run row17463Orientation.signs 32 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a18298714031b321213043207120321064ba42ba21a8b27682a571b4b6a47094914387b2b6a2a0624031432121304320321074ba64ba42ba21a8b6a7b2a7a276b6a4)) = box17463_5_gram5_run0 := by decide +kernel

private def box17463_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram5_run0.bind (run row17463Orientation.signs 32 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a182))).map Grid.toRows)
private def box17463_5_gram5_run32 : Option (Grid 12) := box17463_5_gram5_run32Rows.map Grid.ofRows
private theorem box17463_5_gram5_run32_eq : (box17463_5_gram5_run0.bind (run row17463Orientation.signs 32 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a182)) = box17463_5_gram5_run32 := by decide +kernel

private def box17463_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram5_run32.bind (run row17463Orientation.signs 14 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b983))).map Grid.toRows)
private def box17463_5_gram5_run64 : Option (Grid 12) := box17463_5_gram5_run64Rows.map Grid.ofRows
private theorem box17463_5_gram5_run64_eq : (box17463_5_gram5_run32.bind (run row17463Orientation.signs 14 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b983)) = box17463_5_gram5_run64 := by decide +kernel

private theorem box17463_5_gram5_run : box17463_5_gram1_right.bind (run row17463Orientation.signs 78 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a18298714031b321213043207120321064ba42ba21a8b27682a571b4b6a47094914387b2b6a2a0624031432121304320321074ba64ba42ba21a8b6a7b2a7a276b6a4) = box17463_5_gram5_run64 :=
  run_from_eq row17463Orientation.signs 32 46 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a18298714031b321213043207120321064ba42ba21a8b27682a571b4b6a47094914387b2b6a2a0624031432121304320321074ba64ba42ba21a8b6a7b2a7a276b6a4 box17463_5_gram5_run0_eq (run_from_eq row17463Orientation.signs 32 14 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a182 box17463_5_gram5_run32_eq (box17463_5_gram5_run64_eq))

def box17463_5_gram5 : Tree 12 := .close 78 0xb21021b992b6b9a6b096b276a985a5b4b6a4b964a964906490b3b9839143a8b2b6a2b5a2b0a2b382a0414031b32121304320321064ba42ba21a8b0974097b9a697a6b27682a5a985a5b4b6a4a964b983a8b2b6a2b5a2b0a2b382a18298714031b321213043207120321064ba42ba21a8b27682a571b4b6a47094914387b2b6a2a0624031432121304320321074ba64ba42ba21a8b6a7b2a7a276b6a4
private theorem box17463_5_gram5_checked : box17463_5_gram5.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box17463_5_gram5_run (by decide +kernel)

def box17463_5_gram1 : Tree 12 := .split 21 0x64bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b67464bab6a4b674 7 10 (-175087768591034) box17463_5_gram2 box17463_5_gram5
private theorem box17463_5_gram1_checked : box17463_5_gram1.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17463_5_gram1_run box17463_5_gram1_left_eq box17463_5_gram1_right_eq box17463_5_gram2_checked box17463_5_gram5_checked

private def box17463_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_5_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4))).map Grid.toRows)
private def box17463_5_gram6_run0 : Option (Grid 12) := box17463_5_gram6_run0Rows.map Grid.ofRows
private theorem box17463_5_gram6_run0_eq : (box17463_5_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4)) = box17463_5_gram6_run0 := by decide +kernel

private theorem box17463_5_gram6_run : box17463_5_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4) = box17463_5_gram6_run0 :=
  box17463_5_gram6_run0_eq

def box17463_5_gram6 : Tree 12 := .close 6 0xba76b6a464bab6a7a7b6b6a4
private theorem box17463_5_gram6_checked : box17463_5_gram6.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box17463_5_gram6_run (by decide +kernel)

def box17463_5_gram0 : Tree 12 := .split 13 0x64bab6a4b67440312130321064bab6a2b6722130321021a8b287 7 10 (-142323859067293) box17463_5_gram1 box17463_5_gram6
private theorem box17463_5_gram0_checked : box17463_5_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_5_start = true :=
  Tree.checkToFrom_split_eq box17463_5_gram0_run box17463_5_gram0_left_eq box17463_5_gram0_right_eq box17463_5_gram1_checked box17463_5_gram6_checked

def box17463_5 : CoherenceTree 12 := .box box17463_5_gram0

theorem box17463_5_checked : box17463_5.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17463_5_gram0)
    box17463_5_start_eq box17463_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
