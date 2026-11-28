module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram147_left.bind (run row11663Orientation.signs 5 0xb230213060b332b0b130))).map Grid.toRows)
private def box11663_15_gram148_run0 : Option (Grid 12) := box11663_15_gram148_run0Rows.map Grid.ofRows
private theorem box11663_15_gram148_run0_eq : (box11663_15_gram147_left.bind (run row11663Orientation.signs 5 0xb230213060b332b0b130)) = box11663_15_gram148_run0 := by decide +kernel

private theorem box11663_15_gram148_run : box11663_15_gram147_left.bind (run row11663Orientation.signs 5 0xb230213060b332b0b130) = box11663_15_gram148_run0 :=
  box11663_15_gram148_run0_eq

private def box11663_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram148_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram148_left : Option (Grid 12) := box11663_15_gram148_leftRows.map Grid.ofRows
private theorem box11663_15_gram148_left_eq : splitChild? row11663Orientation.signs box11663_15_gram148_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram148_left := by decide +kernel

private def box11663_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram148_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram148_right : Option (Grid 12) := box11663_15_gram148_rightRows.map Grid.ofRows
private theorem box11663_15_gram148_right_eq : splitChild? row11663Orientation.signs box11663_15_gram148_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram148_right := by decide +kernel

private def box11663_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram148_left.bind (run row11663Orientation.signs 3 0x60b882b681b3))).map Grid.toRows)
private def box11663_15_gram149_run0 : Option (Grid 12) := box11663_15_gram149_run0Rows.map Grid.ofRows
private theorem box11663_15_gram149_run0_eq : (box11663_15_gram148_left.bind (run row11663Orientation.signs 3 0x60b882b681b3)) = box11663_15_gram149_run0 := by decide +kernel

private theorem box11663_15_gram149_run : box11663_15_gram148_left.bind (run row11663Orientation.signs 3 0x60b882b681b3) = box11663_15_gram149_run0 :=
  box11663_15_gram149_run0_eq

private def box11663_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram149_run0 0 0 0 11 (159274720698590) false).map Grid.toRows)
private def box11663_15_gram149_left : Option (Grid 12) := box11663_15_gram149_leftRows.map Grid.ofRows
private theorem box11663_15_gram149_left_eq : splitChild? row11663Orientation.signs box11663_15_gram149_run0 0 0 0 11 (159274720698590) false = box11663_15_gram149_left := by decide +kernel

private def box11663_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram149_run0 0 0 0 11 (159274720698590) true).map Grid.toRows)
private def box11663_15_gram149_right : Option (Grid 12) := box11663_15_gram149_rightRows.map Grid.ofRows
private theorem box11663_15_gram149_right_eq : splitChild? row11663Orientation.signs box11663_15_gram149_run0 0 0 0 11 (159274720698590) true = box11663_15_gram149_right := by decide +kernel

private def box11663_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram149_left.bind (run row11663Orientation.signs 22 0x80212130321082b680b62183608281326032823132b0b280b2302130321060b882b680b62183b263603232b0))).map Grid.toRows)
private def box11663_15_gram150_run0 : Option (Grid 12) := box11663_15_gram150_run0Rows.map Grid.ofRows
private theorem box11663_15_gram150_run0_eq : (box11663_15_gram149_left.bind (run row11663Orientation.signs 22 0x80212130321082b680b62183608281326032823132b0b280b2302130321060b882b680b62183b263603232b0)) = box11663_15_gram150_run0 := by decide +kernel

private theorem box11663_15_gram150_run : box11663_15_gram149_left.bind (run row11663Orientation.signs 22 0x80212130321082b680b62183608281326032823132b0b280b2302130321060b882b680b62183b263603232b0) = box11663_15_gram150_run0 :=
  box11663_15_gram150_run0_eq

def box11663_15_gram150 : Tree 12 := .close 22 0x80212130321082b680b62183608281326032823132b0b280b2302130321060b882b680b62183b263603232b0
private theorem box11663_15_gram150_checked : box11663_15_gram150.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram149_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram150_run (by decide +kernel)

private def box11663_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram149_right.bind (run row11663Orientation.signs 12 0x31828132823132b0b2802130321082b62183b26332b0b230))).map Grid.toRows)
private def box11663_15_gram151_run0 : Option (Grid 12) := box11663_15_gram151_run0Rows.map Grid.ofRows
private theorem box11663_15_gram151_run0_eq : (box11663_15_gram149_right.bind (run row11663Orientation.signs 12 0x31828132823132b0b2802130321082b62183b26332b0b230)) = box11663_15_gram151_run0 := by decide +kernel

private theorem box11663_15_gram151_run : box11663_15_gram149_right.bind (run row11663Orientation.signs 12 0x31828132823132b0b2802130321082b62183b26332b0b230) = box11663_15_gram151_run0 :=
  box11663_15_gram151_run0_eq

def box11663_15_gram151 : Tree 12 := .close 12 0x31828132823132b0b2802130321082b62183b26332b0b230
private theorem box11663_15_gram151_checked : box11663_15_gram151.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram151_run (by decide +kernel)

def box11663_15_gram149 : Tree 12 := .split 3 0x60b882b681b3 0 11 (159274720698590) box11663_15_gram150 box11663_15_gram151
private theorem box11663_15_gram149_checked : box11663_15_gram149.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram149_run box11663_15_gram149_left_eq box11663_15_gram149_right_eq box11663_15_gram150_checked box11663_15_gram151_checked

private def box11663_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram148_right.bind (run row11663Orientation.signs 2 0x96b893b8))).map Grid.toRows)
private def box11663_15_gram152_run0 : Option (Grid 12) := box11663_15_gram152_run0Rows.map Grid.ofRows
private theorem box11663_15_gram152_run0_eq : (box11663_15_gram148_right.bind (run row11663Orientation.signs 2 0x96b893b8)) = box11663_15_gram152_run0 := by decide +kernel

private theorem box11663_15_gram152_run : box11663_15_gram148_right.bind (run row11663Orientation.signs 2 0x96b893b8) = box11663_15_gram152_run0 :=
  box11663_15_gram152_run0_eq

private def box11663_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram152_run0 0 0 0 11 (159274720698590) false).map Grid.toRows)
private def box11663_15_gram152_left : Option (Grid 12) := box11663_15_gram152_leftRows.map Grid.ofRows
private theorem box11663_15_gram152_left_eq : splitChild? row11663Orientation.signs box11663_15_gram152_run0 0 0 0 11 (159274720698590) false = box11663_15_gram152_left := by decide +kernel

private def box11663_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram152_run0 0 0 0 11 (159274720698590) true).map Grid.toRows)
private def box11663_15_gram152_right : Option (Grid 12) := box11663_15_gram152_rightRows.map Grid.ofRows
private theorem box11663_15_gram152_right_eq : splitChild? row11663Orientation.signs box11663_15_gram152_run0 0 0 0 11 (159274720698590) true = box11663_15_gram152_right := by decide +kernel

private def box11663_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram152_left.bind (run row11663Orientation.signs 32 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0ba80b280b230a38782b687329132813287b072b032b0b280b230a073b26382b032b0b260b2307130213060b892b682b680b681b370b360b3b263603232b0b130))).map Grid.toRows)
private def box11663_15_gram153_run0 : Option (Grid 12) := box11663_15_gram153_run0Rows.map Grid.ofRows
private theorem box11663_15_gram153_run0_eq : (box11663_15_gram152_left.bind (run row11663Orientation.signs 32 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0ba80b280b230a38782b687329132813287b072b032b0b280b230a073b26382b032b0b260b2307130213060b892b682b680b681b370b360b3b263603232b0b130)) = box11663_15_gram153_run0 := by decide +kernel

private def box11663_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram153_run0.bind (run row11663Orientation.signs 32 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0))).map Grid.toRows)
private def box11663_15_gram153_run32 : Option (Grid 12) := box11663_15_gram153_run32Rows.map Grid.ofRows
private theorem box11663_15_gram153_run32_eq : (box11663_15_gram153_run0.bind (run row11663Orientation.signs 32 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0)) = box11663_15_gram153_run32 := by decide +kernel

private def box11663_15_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram153_run32.bind (run row11663Orientation.signs 32 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b230))).map Grid.toRows)
private def box11663_15_gram153_run64 : Option (Grid 12) := box11663_15_gram153_run64Rows.map Grid.ofRows
private theorem box11663_15_gram153_run64_eq : (box11663_15_gram153_run32.bind (run row11663Orientation.signs 32 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b230)) = box11663_15_gram153_run64 := by decide +kernel

private def box11663_15_gram153_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram153_run64.bind (run row11663Orientation.signs 20 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183))).map Grid.toRows)
private def box11663_15_gram153_run96 : Option (Grid 12) := box11663_15_gram153_run96Rows.map Grid.ofRows
private theorem box11663_15_gram153_run96_eq : (box11663_15_gram153_run64.bind (run row11663Orientation.signs 20 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183)) = box11663_15_gram153_run96 := by decide +kernel

private theorem box11663_15_gram153_run : box11663_15_gram152_left.bind (run row11663Orientation.signs 116 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0ba80b280b230a38782b687329132813287b072b032b0b280b230a073b26382b032b0b260b2307130213060b892b682b680b681b370b360b3b263603232b0b130) = box11663_15_gram153_run96 :=
  run_from_eq row11663Orientation.signs 32 84 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0ba80b280b230a38782b687329132813287b072b032b0b280b230a073b26382b032b0b260b2307130213060b892b682b680b681b370b360b3b263603232b0b130 box11663_15_gram153_run0_eq (run_from_eq row11663Orientation.signs 32 52 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0 box11663_15_gram153_run32_eq (run_from_eq row11663Orientation.signs 32 20 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b230 box11663_15_gram153_run64_eq (box11663_15_gram153_run96_eq)))

private def box11663_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram153_run96 0 0 3 11 (86070898733550) false).map Grid.toRows)
private def box11663_15_gram153_left : Option (Grid 12) := box11663_15_gram153_leftRows.map Grid.ofRows
private theorem box11663_15_gram153_left_eq : splitChild? row11663Orientation.signs box11663_15_gram153_run96 0 0 3 11 (86070898733550) false = box11663_15_gram153_left := by decide +kernel

private def box11663_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram153_run96 0 0 3 11 (86070898733550) true).map Grid.toRows)
private def box11663_15_gram153_right : Option (Grid 12) := box11663_15_gram153_rightRows.map Grid.ofRows
private theorem box11663_15_gram153_right_eq : splitChild? row11663Orientation.signs box11663_15_gram153_run96 0 0 3 11 (86070898733550) true = box11663_15_gram153_right := by decide +kernel

private def box11663_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram153_left.bind (run row11663Orientation.signs 1 0xb283))).map Grid.toRows)
private def box11663_15_gram154_run0 : Option (Grid 12) := box11663_15_gram154_run0Rows.map Grid.ofRows
private theorem box11663_15_gram154_run0_eq : (box11663_15_gram153_left.bind (run row11663Orientation.signs 1 0xb283)) = box11663_15_gram154_run0 := by decide +kernel

private theorem box11663_15_gram154_run : box11663_15_gram153_left.bind (run row11663Orientation.signs 1 0xb283) = box11663_15_gram154_run0 :=
  box11663_15_gram154_run0_eq

def box11663_15_gram154 : Tree 12 := .close 1 0xb283
private theorem box11663_15_gram154_checked : box11663_15_gram154.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram153_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram154_run (by decide +kernel)

private def box11663_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram153_right.bind (run row11663Orientation.signs 32 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b230723071302130421084b9a2b8a1b8b498a38792b682b672b370b34293b283a1832183924393828732813287b184318231403193214321402132b0b280b430b230b130213042103210))).map Grid.toRows)
private def box11663_15_gram155_run0 : Option (Grid 12) := box11663_15_gram155_run0Rows.map Grid.ofRows
private theorem box11663_15_gram155_run0_eq : (box11663_15_gram153_right.bind (run row11663Orientation.signs 32 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b230723071302130421084b9a2b8a1b8b498a38792b682b672b370b34293b283a1832183924393828732813287b184318231403193214321402132b0b280b430b230b130213042103210)) = box11663_15_gram155_run0 := by decide +kernel

private def box11663_15_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram155_run0.bind (run row11663Orientation.signs 32 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b2307230713021304210))).map Grid.toRows)
private def box11663_15_gram155_run32 : Option (Grid 12) := box11663_15_gram155_run32Rows.map Grid.ofRows
private theorem box11663_15_gram155_run32_eq : (box11663_15_gram155_run0.bind (run row11663Orientation.signs 32 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b2307230713021304210)) = box11663_15_gram155_run32 := by decide +kernel

private def box11663_15_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram155_run32.bind (run row11663Orientation.signs 24 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a45253428132823193214321))).map Grid.toRows)
private def box11663_15_gram155_run64 : Option (Grid 12) := box11663_15_gram155_run64Rows.map Grid.ofRows
private theorem box11663_15_gram155_run64_eq : (box11663_15_gram155_run32.bind (run row11663Orientation.signs 24 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a45253428132823193214321)) = box11663_15_gram155_run64 := by decide +kernel

private theorem box11663_15_gram155_run : box11663_15_gram153_right.bind (run row11663Orientation.signs 88 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b230723071302130421084b9a2b8a1b8b498a38792b682b672b370b34293b283a1832183924393828732813287b184318231403193214321402132b0b280b430b230b130213042103210) = box11663_15_gram155_run64 :=
  run_from_eq row11663Orientation.signs 32 56 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b230723071302130421084b9a2b8a1b8b498a38792b682b672b370b34293b283a1832183924393828732813287b184318231403193214321402132b0b280b430b230b130213042103210 box11663_15_gram155_run0_eq (run_from_eq row11663Orientation.signs 32 24 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b2307230713021304210 box11663_15_gram155_run32_eq (box11663_15_gram155_run64_eq))

def box11663_15_gram155 : Tree 12 := .close 88 0x4192914292412130321091b892b642a5a295a2544293a483b2832183a2739543924393b2a4525342813282319321432132b0b230213053ba84b9a38792b682b642a572b34293a483b2832183a273924393b2b582873287b1ba7182319321432132b08540b430b230723071302130421084b9a2b8a1b8b498a38792b682b672b370b34293b283a1832183924393828732813287b184318231403193214321402132b0b280b430b230b130213042103210
private theorem box11663_15_gram155_checked : box11663_15_gram155.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram153_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram155_run (by decide +kernel)

def box11663_15_gram153 : Tree 12 := .split 116 0x4031432121304210321082b672b342932183403193214321b23021304210321092b682b642932183403193214321b280b23021304210321084b992b682b64293218393828231403193214321b280b430b23021304210321082b6429321838132823140314321b23021304210321092b682b6429321834031932153214321b2302130321082b6218332b0b280b230213092b682b642a5a28382b032b0b280b23082b64381843132b0ba80b280b230a38782b687329132813287b072b032b0b280b230a073b26382b032b0b260b2307130213060b892b682b680b681b370b360b3b263603232b0b130 3 11 (86070898733550) box11663_15_gram154 box11663_15_gram155
private theorem box11663_15_gram153_checked : box11663_15_gram153.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram152_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram153_run box11663_15_gram153_left_eq box11663_15_gram153_right_eq box11663_15_gram154_checked box11663_15_gram155_checked

private def box11663_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram152_right.bind (run row11663Orientation.signs 8 0xb28382b032b0b28082b6b26332b0b230))).map Grid.toRows)
private def box11663_15_gram156_run0 : Option (Grid 12) := box11663_15_gram156_run0Rows.map Grid.ofRows
private theorem box11663_15_gram156_run0_eq : (box11663_15_gram152_right.bind (run row11663Orientation.signs 8 0xb28382b032b0b28082b6b26332b0b230)) = box11663_15_gram156_run0 := by decide +kernel

private theorem box11663_15_gram156_run : box11663_15_gram152_right.bind (run row11663Orientation.signs 8 0xb28382b032b0b28082b6b26332b0b230) = box11663_15_gram156_run0 :=
  box11663_15_gram156_run0_eq

def box11663_15_gram156 : Tree 12 := .close 8 0xb28382b032b0b28082b6b26332b0b230
private theorem box11663_15_gram156_checked : box11663_15_gram156.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram152_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram156_run (by decide +kernel)

def box11663_15_gram152 : Tree 12 := .split 2 0x96b893b8 0 11 (159274720698590) box11663_15_gram153 box11663_15_gram156
private theorem box11663_15_gram152_checked : box11663_15_gram152.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram152_run box11663_15_gram152_left_eq box11663_15_gram152_right_eq box11663_15_gram153_checked box11663_15_gram156_checked

def box11663_15_gram148 : Tree 12 := .split 5 0xb230213060b332b0b130 8 11 (-93977199178330) box11663_15_gram149 box11663_15_gram152
theorem box11663_15_gram148_checked : box11663_15_gram148.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram148_run box11663_15_gram148_left_eq box11663_15_gram148_right_eq box11663_15_gram149_checked box11663_15_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
