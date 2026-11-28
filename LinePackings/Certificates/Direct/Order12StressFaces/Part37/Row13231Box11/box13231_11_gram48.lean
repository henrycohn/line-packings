module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds

/-! # Gram checks for row 13231 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_11_gram48_run : box13231_11_gram22_right.bind (run row13231Orientation.signs 0 0x0) = box13231_11_gram22_right :=
  run_from_zero row13231Orientation.signs 0 box13231_11_gram22_right

private def box13231_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram22_right 0 0 4 7 (-93393977152715) false).map Grid.toRows)
private def box13231_11_gram48_left : Option (Grid 12) := box13231_11_gram48_leftRows.map Grid.ofRows
private theorem box13231_11_gram48_left_eq : splitChild? row13231Orientation.signs box13231_11_gram22_right 0 0 4 7 (-93393977152715) false = box13231_11_gram48_left := by decide +kernel

private def box13231_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram22_right 0 0 4 7 (-93393977152715) true).map Grid.toRows)
private def box13231_11_gram48_right : Option (Grid 12) := box13231_11_gram48_rightRows.map Grid.ofRows
private theorem box13231_11_gram48_right_eq : splitChild? row13231Orientation.signs box13231_11_gram22_right 0 0 4 7 (-93393977152715) true = box13231_11_gram48_right := by decide +kernel

private def box13231_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram48_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74))).map Grid.toRows)
private def box13231_11_gram49_run0 : Option (Grid 12) := box13231_11_gram49_run0Rows.map Grid.ofRows
private theorem box13231_11_gram49_run0_eq : (box13231_11_gram48_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74)) = box13231_11_gram49_run0 := by decide +kernel

private theorem box13231_11_gram49_run : box13231_11_gram48_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74) = box13231_11_gram49_run0 :=
  box13231_11_gram49_run0_eq

private def box13231_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram49_run0 0 0 3 4 (91592069920696) false).map Grid.toRows)
private def box13231_11_gram49_left : Option (Grid 12) := box13231_11_gram49_leftRows.map Grid.ofRows
private theorem box13231_11_gram49_left_eq : splitChild? row13231Orientation.signs box13231_11_gram49_run0 0 0 3 4 (91592069920696) false = box13231_11_gram49_left := by decide +kernel

private def box13231_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram49_run0 0 0 3 4 (91592069920696) true).map Grid.toRows)
private def box13231_11_gram49_right : Option (Grid 12) := box13231_11_gram49_rightRows.map Grid.ofRows
private theorem box13231_11_gram49_right_eq : splitChild? row13231Orientation.signs box13231_11_gram49_run0 0 0 3 4 (91592069920696) true = box13231_11_gram49_right := by decide +kernel

private def box13231_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram49_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031))).map Grid.toRows)
private def box13231_11_gram50_run0 : Option (Grid 12) := box13231_11_gram50_run0Rows.map Grid.ofRows
private theorem box13231_11_gram50_run0_eq : (box13231_11_gram49_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031)) = box13231_11_gram50_run0 := by decide +kernel

private theorem box13231_11_gram50_run : box13231_11_gram49_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031) = box13231_11_gram50_run0 :=
  box13231_11_gram50_run0_eq

private def box13231_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram50_run0 0 0 4 7 (-104710311610651) false).map Grid.toRows)
private def box13231_11_gram50_left : Option (Grid 12) := box13231_11_gram50_leftRows.map Grid.ofRows
private theorem box13231_11_gram50_left_eq : splitChild? row13231Orientation.signs box13231_11_gram50_run0 0 0 4 7 (-104710311610651) false = box13231_11_gram50_left := by decide +kernel

private def box13231_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram50_run0 0 0 4 7 (-104710311610651) true).map Grid.toRows)
private def box13231_11_gram50_right : Option (Grid 12) := box13231_11_gram50_rightRows.map Grid.ofRows
private theorem box13231_11_gram50_right_eq : splitChild? row13231Orientation.signs box13231_11_gram50_run0 0 0 4 7 (-104710311610651) true = box13231_11_gram50_right := by decide +kernel

private def box13231_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram50_left.bind (run row13231Orientation.signs 9 0xa8b7b9a4a974b840a9b7ba74b97493748473))).map Grid.toRows)
private def box13231_11_gram51_run0 : Option (Grid 12) := box13231_11_gram51_run0Rows.map Grid.ofRows
private theorem box13231_11_gram51_run0_eq : (box13231_11_gram50_left.bind (run row13231Orientation.signs 9 0xa8b7b9a4a974b840a9b7ba74b97493748473)) = box13231_11_gram51_run0 := by decide +kernel

private theorem box13231_11_gram51_run : box13231_11_gram50_left.bind (run row13231Orientation.signs 9 0xa8b7b9a4a974b840a9b7ba74b97493748473) = box13231_11_gram51_run0 :=
  box13231_11_gram51_run0_eq

private def box13231_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram51_run0 0 0 3 4 (80576053334763) false).map Grid.toRows)
private def box13231_11_gram51_left : Option (Grid 12) := box13231_11_gram51_leftRows.map Grid.ofRows
private theorem box13231_11_gram51_left_eq : splitChild? row13231Orientation.signs box13231_11_gram51_run0 0 0 3 4 (80576053334763) false = box13231_11_gram51_left := by decide +kernel

private def box13231_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram51_run0 0 0 3 4 (80576053334763) true).map Grid.toRows)
private def box13231_11_gram51_right : Option (Grid 12) := box13231_11_gram51_rightRows.map Grid.ofRows
private theorem box13231_11_gram51_right_eq : splitChild? row13231Orientation.signs box13231_11_gram51_run0 0 0 3 4 (80576053334763) true = box13231_11_gram51_right := by decide +kernel

private def box13231_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram51_left.bind (run row13231Orientation.signs 32 0x542042a8a8b742a6a29682b5b8a4508492b08490b290b84054b3b253b04390b232a0a8b7b3a792a6b285a374804382a0b840a2304210a3b4a0b4b374b07490748473b043804370434031))).map Grid.toRows)
private def box13231_11_gram52_run0 : Option (Grid 12) := box13231_11_gram52_run0Rows.map Grid.ofRows
private theorem box13231_11_gram52_run0_eq : (box13231_11_gram51_left.bind (run row13231Orientation.signs 32 0x542042a8a8b742a6a29682b5b8a4508492b08490b290b84054b3b253b04390b232a0a8b7b3a792a6b285a374804382a0b840a2304210a3b4a0b4b374b07490748473b043804370434031)) = box13231_11_gram52_run0 := by decide +kernel

private def box13231_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram52_run0.bind (run row13231Orientation.signs 5 0x542042a8a8b742a6a296))).map Grid.toRows)
private def box13231_11_gram52_run32 : Option (Grid 12) := box13231_11_gram52_run32Rows.map Grid.ofRows
private theorem box13231_11_gram52_run32_eq : (box13231_11_gram52_run0.bind (run row13231Orientation.signs 5 0x542042a8a8b742a6a296)) = box13231_11_gram52_run32 := by decide +kernel

private theorem box13231_11_gram52_run : box13231_11_gram51_left.bind (run row13231Orientation.signs 37 0x542042a8a8b742a6a29682b5b8a4508492b08490b290b84054b3b253b04390b232a0a8b7b3a792a6b285a374804382a0b840a2304210a3b4a0b4b374b07490748473b043804370434031) = box13231_11_gram52_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x542042a8a8b742a6a29682b5b8a4508492b08490b290b84054b3b253b04390b232a0a8b7b3a792a6b285a374804382a0b840a2304210a3b4a0b4b374b07490748473b043804370434031 box13231_11_gram52_run0_eq (box13231_11_gram52_run32_eq)

def box13231_11_gram52 : Tree 12 := .close 37 0x542042a8a8b742a6a29682b5b8a4508492b08490b290b84054b3b253b04390b232a0a8b7b3a792a6b285a374804382a0b840a2304210a3b4a0b4b374b07490748473b043804370434031
private theorem box13231_11_gram52_checked : box13231_11_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram52_run (by decide +kernel)

private def box13231_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram51_right.bind (run row13231Orientation.signs 32 0x9721729072407230213032b94298b38792a6b28591848243814382a072a032a0b840a2304210a8b7a0b4b8a4a384a374b074907470838473b04390438043704390414031))).map Grid.toRows)
private def box13231_11_gram53_run0 : Option (Grid 12) := box13231_11_gram53_run0Rows.map Grid.ofRows
private theorem box13231_11_gram53_run0_eq : (box13231_11_gram51_right.bind (run row13231Orientation.signs 32 0x9721729072407230213032b94298b38792a6b28591848243814382a072a032a0b840a2304210a8b7a0b4b8a4a384a374b074907470838473b04390438043704390414031)) = box13231_11_gram53_run0 := by decide +kernel

private def box13231_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram53_run0.bind (run row13231Orientation.signs 2 0x97217290))).map Grid.toRows)
private def box13231_11_gram53_run32 : Option (Grid 12) := box13231_11_gram53_run32Rows.map Grid.ofRows
private theorem box13231_11_gram53_run32_eq : (box13231_11_gram53_run0.bind (run row13231Orientation.signs 2 0x97217290)) = box13231_11_gram53_run32 := by decide +kernel

private theorem box13231_11_gram53_run : box13231_11_gram51_right.bind (run row13231Orientation.signs 34 0x9721729072407230213032b94298b38792a6b28591848243814382a072a032a0b840a2304210a8b7a0b4b8a4a384a374b074907470838473b04390438043704390414031) = box13231_11_gram53_run32 :=
  run_from_eq row13231Orientation.signs 32 2 0x9721729072407230213032b94298b38792a6b28591848243814382a072a032a0b840a2304210a8b7a0b4b8a4a384a374b074907470838473b04390438043704390414031 box13231_11_gram53_run0_eq (box13231_11_gram53_run32_eq)

def box13231_11_gram53 : Tree 12 := .close 34 0x9721729072407230213032b94298b38792a6b28591848243814382a072a032a0b840a2304210a8b7a0b4b8a4a384a374b074907470838473b04390438043704390414031
private theorem box13231_11_gram53_checked : box13231_11_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram53_run (by decide +kernel)

def box13231_11_gram51 : Tree 12 := .split 9 0xa8b7b9a4a974b840a9b7ba74b97493748473 3 4 (80576053334763) box13231_11_gram52 box13231_11_gram53
private theorem box13231_11_gram51_checked : box13231_11_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram51_run box13231_11_gram51_left_eq box13231_11_gram51_right_eq box13231_11_gram52_checked box13231_11_gram53_checked

private def box13231_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram50_right.bind (run row13231Orientation.signs 13 0xa296b9a4a97442b332a0a9b7a3b4a0b4b6a4ba74b374b0747043))).map Grid.toRows)
private def box13231_11_gram54_run0 : Option (Grid 12) := box13231_11_gram54_run0Rows.map Grid.ofRows
private theorem box13231_11_gram54_run0_eq : (box13231_11_gram50_right.bind (run row13231Orientation.signs 13 0xa296b9a4a97442b332a0a9b7a3b4a0b4b6a4ba74b374b0747043)) = box13231_11_gram54_run0 := by decide +kernel

private theorem box13231_11_gram54_run : box13231_11_gram50_right.bind (run row13231Orientation.signs 13 0xa296b9a4a97442b332a0a9b7a3b4a0b4b6a4ba74b374b0747043) = box13231_11_gram54_run0 :=
  box13231_11_gram54_run0_eq

private def box13231_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram54_run0 0 0 3 4 (80576053334763) false).map Grid.toRows)
private def box13231_11_gram54_left : Option (Grid 12) := box13231_11_gram54_leftRows.map Grid.ofRows
private theorem box13231_11_gram54_left_eq : splitChild? row13231Orientation.signs box13231_11_gram54_run0 0 0 3 4 (80576053334763) false = box13231_11_gram54_left := by decide +kernel

private def box13231_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram54_run0 0 0 3 4 (80576053334763) true).map Grid.toRows)
private def box13231_11_gram54_right : Option (Grid 12) := box13231_11_gram54_rightRows.map Grid.ofRows
private theorem box13231_11_gram54_right_eq : splitChild? row13231Orientation.signs box13231_11_gram54_run0 0 0 3 4 (80576053334763) true = box13231_11_gram54_right := by decide +kernel

private def box13231_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram54_left.bind (run row13231Orientation.signs 32 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b28595a49084a374a5b395b354b3927182a072a0b840a2307230213060b9a5b7a3b4a0b49384b374a3749174b074907484737143b043804370435043403132404210))).map Grid.toRows)
private def box13231_11_gram55_run0 : Option (Grid 12) := box13231_11_gram55_run0Rows.map Grid.ofRows
private theorem box13231_11_gram55_run0_eq : (box13231_11_gram54_left.bind (run row13231Orientation.signs 32 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b28595a49084a374a5b395b354b3927182a072a0b840a2307230213060b9a5b7a3b4a0b49384b374a3749174b074907484737143b043804370435043403132404210)) = box13231_11_gram55_run0 := by decide +kernel

private def box13231_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram55_run0.bind (run row13231Orientation.signs 13 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b285))).map Grid.toRows)
private def box13231_11_gram55_run32 : Option (Grid 12) := box13231_11_gram55_run32Rows.map Grid.ofRows
private theorem box13231_11_gram55_run32_eq : (box13231_11_gram55_run0.bind (run row13231Orientation.signs 13 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b285)) = box13231_11_gram55_run32 := by decide +kernel

private theorem box13231_11_gram55_run : box13231_11_gram54_left.bind (run row13231Orientation.signs 45 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b28595a49084a374a5b395b354b3927182a072a0b840a2307230213060b9a5b7a3b4a0b49384b374a3749174b074907484737143b043804370435043403132404210) = box13231_11_gram55_run32 :=
  run_from_eq row13231Orientation.signs 32 13 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b28595a49084a374a5b395b354b3927182a072a0b840a2307230213060b9a5b7a3b4a0b49384b374a3749174b074907484737143b043804370435043403132404210 box13231_11_gram55_run0_eq (box13231_11_gram55_run32_eq)

def box13231_11_gram55 : Tree 12 := .close 45 0x20b992a6a2b392b3b253b052905232a0b29092a690a6a296b28595a49084a374a5b395b354b3927182a072a0b840a2307230213060b9a5b7a3b4a0b49384b374a3749174b074907484737143b043804370435043403132404210
private theorem box13231_11_gram55_checked : box13231_11_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram55_run (by decide +kernel)

private def box13231_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram54_right.bind (run row13231Orientation.signs 25 0x20b550b350b2b092b052b29092a690a6b285504382a0b840a23060b9a0b4b374a374b074907454b38473b043804370434031))).map Grid.toRows)
private def box13231_11_gram56_run0 : Option (Grid 12) := box13231_11_gram56_run0Rows.map Grid.ofRows
private theorem box13231_11_gram56_run0_eq : (box13231_11_gram54_right.bind (run row13231Orientation.signs 25 0x20b550b350b2b092b052b29092a690a6b285504382a0b840a23060b9a0b4b374a374b074907454b38473b043804370434031)) = box13231_11_gram56_run0 := by decide +kernel

private theorem box13231_11_gram56_run : box13231_11_gram54_right.bind (run row13231Orientation.signs 25 0x20b550b350b2b092b052b29092a690a6b285504382a0b840a23060b9a0b4b374a374b074907454b38473b043804370434031) = box13231_11_gram56_run0 :=
  box13231_11_gram56_run0_eq

def box13231_11_gram56 : Tree 12 := .close 25 0x20b550b350b2b092b052b29092a690a6b285504382a0b840a23060b9a0b4b374a374b074907454b38473b043804370434031
private theorem box13231_11_gram56_checked : box13231_11_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram56_run (by decide +kernel)

def box13231_11_gram54 : Tree 12 := .split 13 0xa296b9a4a97442b332a0a9b7a3b4a0b4b6a4ba74b374b0747043 3 4 (80576053334763) box13231_11_gram55 box13231_11_gram56
private theorem box13231_11_gram54_checked : box13231_11_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram54_run box13231_11_gram54_left_eq box13231_11_gram54_right_eq box13231_11_gram55_checked box13231_11_gram56_checked

def box13231_11_gram50 : Tree 12 := .split 9 0xb043b05470838043504354b3847390414031 4 7 (-104710311610651) box13231_11_gram51 box13231_11_gram54
private theorem box13231_11_gram50_checked : box13231_11_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram50_run box13231_11_gram50_left_eq box13231_11_gram50_right_eq box13231_11_gram51_checked box13231_11_gram54_checked

private def box13231_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram49_right.bind (run row13231Orientation.signs 32 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310b074b243b043804342314031324021304310b0a77083847380437043a08142314031324021304310814380434031324043104210937442b38473a04190414031))).map Grid.toRows)
private def box13231_11_gram57_run0 : Option (Grid 12) := box13231_11_gram57_run0Rows.map Grid.ofRows
private theorem box13231_11_gram57_run0_eq : (box13231_11_gram49_right.bind (run row13231Orientation.signs 32 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310b074b243b043804342314031324021304310b0a77083847380437043a08142314031324021304310814380434031324043104210937442b38473a04190414031)) = box13231_11_gram57_run0 := by decide +kernel

private def box13231_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram57_run0.bind (run row13231Orientation.signs 32 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310))).map Grid.toRows)
private def box13231_11_gram57_run32 : Option (Grid 12) := box13231_11_gram57_run32Rows.map Grid.ofRows
private theorem box13231_11_gram57_run32_eq : (box13231_11_gram57_run0.bind (run row13231Orientation.signs 32 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310)) = box13231_11_gram57_run32 := by decide +kernel

private def box13231_11_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram57_run32.bind (run row13231Orientation.signs 32 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031))).map Grid.toRows)
private def box13231_11_gram57_run64 : Option (Grid 12) := box13231_11_gram57_run64Rows.map Grid.ofRows
private theorem box13231_11_gram57_run64_eq : (box13231_11_gram57_run32.bind (run row13231Orientation.signs 32 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031)) = box13231_11_gram57_run64 := by decide +kernel

private def box13231_11_gram57_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram57_run64.bind (run row13231Orientation.signs 22 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b03240))).map Grid.toRows)
private def box13231_11_gram57_run96 : Option (Grid 12) := box13231_11_gram57_run96Rows.map Grid.ofRows
private theorem box13231_11_gram57_run96_eq : (box13231_11_gram57_run64.bind (run row13231Orientation.signs 22 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b03240)) = box13231_11_gram57_run96 := by decide +kernel

private theorem box13231_11_gram57_run : box13231_11_gram49_right.bind (run row13231Orientation.signs 118 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310b074b243b043804342314031324021304310b0a77083847380437043a08142314031324021304310814380434031324043104210937442b38473a04190414031) = box13231_11_gram57_run96 :=
  run_from_eq row13231Orientation.signs 32 86 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310b074b243b043804342314031324021304310b0a77083847380437043a08142314031324021304310814380434031324043104210937442b38473a04190414031 box13231_11_gram57_run0_eq (run_from_eq row13231Orientation.signs 32 54 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310 box13231_11_gram57_run32_eq (run_from_eq row13231Orientation.signs 32 22 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031 box13231_11_gram57_run64_eq (box13231_11_gram57_run96_eq)))

private def box13231_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram57_run96 0 0 4 7 (-104710311610651) false).map Grid.toRows)
private def box13231_11_gram57_left : Option (Grid 12) := box13231_11_gram57_leftRows.map Grid.ofRows
private theorem box13231_11_gram57_left_eq : splitChild? row13231Orientation.signs box13231_11_gram57_run96 0 0 4 7 (-104710311610651) false = box13231_11_gram57_left := by decide +kernel

private def box13231_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram57_run96 0 0 4 7 (-104710311610651) true).map Grid.toRows)
private def box13231_11_gram57_right : Option (Grid 12) := box13231_11_gram57_rightRows.map Grid.ofRows
private theorem box13231_11_gram57_right_eq : splitChild? row13231Orientation.signs box13231_11_gram57_run96 0 0 4 7 (-104710311610651) true = box13231_11_gram57_right := by decide +kernel

private def box13231_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram57_left.bind (run row13231Orientation.signs 12 0x32baa3b7b387a296b285ba74b874a3748473924082403240))).map Grid.toRows)
private def box13231_11_gram58_run0 : Option (Grid 12) := box13231_11_gram58_run0Rows.map Grid.ofRows
private theorem box13231_11_gram58_run0_eq : (box13231_11_gram57_left.bind (run row13231Orientation.signs 12 0x32baa3b7b387a296b285ba74b874a3748473924082403240)) = box13231_11_gram58_run0 := by decide +kernel

private theorem box13231_11_gram58_run : box13231_11_gram57_left.bind (run row13231Orientation.signs 12 0x32baa3b7b387a296b285ba74b874a3748473924082403240) = box13231_11_gram58_run0 :=
  box13231_11_gram58_run0_eq

def box13231_11_gram58 : Tree 12 := .close 12 0x32baa3b7b387a296b285ba74b874a3748473924082403240
private theorem box13231_11_gram58_checked : box13231_11_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram58_run (by decide +kernel)

private def box13231_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram57_right.bind (run row13231Orientation.signs 11 0xa29692a4a294a97442312130a9b7a296ba7492403240))).map Grid.toRows)
private def box13231_11_gram59_run0 : Option (Grid 12) := box13231_11_gram59_run0Rows.map Grid.ofRows
private theorem box13231_11_gram59_run0_eq : (box13231_11_gram57_right.bind (run row13231Orientation.signs 11 0xa29692a4a294a97442312130a9b7a296ba7492403240)) = box13231_11_gram59_run0 := by decide +kernel

private theorem box13231_11_gram59_run : box13231_11_gram57_right.bind (run row13231Orientation.signs 11 0xa29692a4a294a97442312130a9b7a296ba7492403240) = box13231_11_gram59_run0 :=
  box13231_11_gram59_run0_eq

def box13231_11_gram59 : Tree 12 := .close 11 0xa29692a4a294a97442312130a9b7a296ba7492403240
private theorem box13231_11_gram59_checked : box13231_11_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram59_run (by decide +kernel)

def box13231_11_gram57 : Tree 12 := .split 118 0x4296924390b242313240213092a64296a2b3b253423192b03240213092a64296a2b3b25390b2423192b032402130b38792a64296b25390b2423192b0b8403240a230213092a64296a0b4a374b07470838473b25390b292b03240a23042b3b253b0439043804390b242314031324021304310b38792a6a0b4a374b074907442b3b25342314031b8403240a23021304310b387a0b4a374b07470838473b043804342314031b840324021304310b074b243b043804342314031324021304310b0a77083847380437043a08142314031324021304310814380434031324043104210937442b38473a04190414031 4 7 (-104710311610651) box13231_11_gram58 box13231_11_gram59
private theorem box13231_11_gram57_checked : box13231_11_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram57_run box13231_11_gram57_left_eq box13231_11_gram57_right_eq box13231_11_gram58_checked box13231_11_gram59_checked

def box13231_11_gram49 : Tree 12 := .split 5 0xa9b754b764977584ba74 3 4 (91592069920696) box13231_11_gram50 box13231_11_gram57
private theorem box13231_11_gram49_checked : box13231_11_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram49_run box13231_11_gram49_left_eq box13231_11_gram49_right_eq box13231_11_gram50_checked box13231_11_gram57_checked

private def box13231_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram48_right.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_11_gram60_run0 : Option (Grid 12) := box13231_11_gram60_run0Rows.map Grid.ofRows
private theorem box13231_11_gram60_run0_eq : (box13231_11_gram48_right.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_11_gram60_run0 := by decide +kernel

private theorem box13231_11_gram60_run : box13231_11_gram48_right.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_11_gram60_run0 :=
  box13231_11_gram60_run0_eq

private def box13231_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram60_run0 0 0 3 4 (91592069920696) false).map Grid.toRows)
private def box13231_11_gram60_left : Option (Grid 12) := box13231_11_gram60_leftRows.map Grid.ofRows
private theorem box13231_11_gram60_left_eq : splitChild? row13231Orientation.signs box13231_11_gram60_run0 0 0 3 4 (91592069920696) false = box13231_11_gram60_left := by decide +kernel

private def box13231_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram60_run0 0 0 3 4 (91592069920696) true).map Grid.toRows)
private def box13231_11_gram60_right : Option (Grid 12) := box13231_11_gram60_rightRows.map Grid.ofRows
private theorem box13231_11_gram60_right_eq : splitChild? row13231Orientation.signs box13231_11_gram60_run0 0 0 3 4 (91592069920696) true = box13231_11_gram60_right := by decide +kernel

private def box13231_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram60_left.bind (run row13231Orientation.signs 8 0x72304210b087b8748473b04370434031))).map Grid.toRows)
private def box13231_11_gram61_run0 : Option (Grid 12) := box13231_11_gram61_run0Rows.map Grid.ofRows
private theorem box13231_11_gram61_run0_eq : (box13231_11_gram60_left.bind (run row13231Orientation.signs 8 0x72304210b087b8748473b04370434031)) = box13231_11_gram61_run0 := by decide +kernel

private theorem box13231_11_gram61_run : box13231_11_gram60_left.bind (run row13231Orientation.signs 8 0x72304210b087b8748473b04370434031) = box13231_11_gram61_run0 :=
  box13231_11_gram61_run0_eq

private def box13231_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram61_run0 0 0 4 7 (-82077642694779) false).map Grid.toRows)
private def box13231_11_gram61_left : Option (Grid 12) := box13231_11_gram61_leftRows.map Grid.ofRows
private theorem box13231_11_gram61_left_eq : splitChild? row13231Orientation.signs box13231_11_gram61_run0 0 0 4 7 (-82077642694779) false = box13231_11_gram61_left := by decide +kernel

private def box13231_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram61_run0 0 0 4 7 (-82077642694779) true).map Grid.toRows)
private def box13231_11_gram61_right : Option (Grid 12) := box13231_11_gram61_rightRows.map Grid.ofRows
private theorem box13231_11_gram61_right_eq : splitChild? row13231Orientation.signs box13231_11_gram61_run0 0 0 4 7 (-82077642694779) true = box13231_11_gram61_right := by decide +kernel

private def box13231_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram61_left.bind (run row13231Orientation.signs 15 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b074))).map Grid.toRows)
private def box13231_11_gram62_run0 : Option (Grid 12) := box13231_11_gram62_run0Rows.map Grid.ofRows
private theorem box13231_11_gram62_run0_eq : (box13231_11_gram61_left.bind (run row13231Orientation.signs 15 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b074)) = box13231_11_gram62_run0 := by decide +kernel

private theorem box13231_11_gram62_run : box13231_11_gram61_left.bind (run row13231Orientation.signs 15 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b074) = box13231_11_gram62_run0 :=
  box13231_11_gram62_run0_eq

private def box13231_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram62_run0 0 0 3 4 (80576053334763) false).map Grid.toRows)
private def box13231_11_gram62_left : Option (Grid 12) := box13231_11_gram62_leftRows.map Grid.ofRows
private theorem box13231_11_gram62_left_eq : splitChild? row13231Orientation.signs box13231_11_gram62_run0 0 0 3 4 (80576053334763) false = box13231_11_gram62_left := by decide +kernel

private def box13231_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram62_run0 0 0 3 4 (80576053334763) true).map Grid.toRows)
private def box13231_11_gram62_right : Option (Grid 12) := box13231_11_gram62_rightRows.map Grid.ofRows
private theorem box13231_11_gram62_right_eq : splitChild? row13231Orientation.signs box13231_11_gram62_run0 0 0 3 4 (80576053334763) true = box13231_11_gram62_right := by decide +kernel

private def box13231_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram62_left.bind (run row13231Orientation.signs 24 0xa743a352a532324042a6a296a5b392b3b25332b0b25042504210b3a79384a374b07454b38473b0437043504340312130))).map Grid.toRows)
private def box13231_11_gram63_run0 : Option (Grid 12) := box13231_11_gram63_run0Rows.map Grid.ofRows
private theorem box13231_11_gram63_run0_eq : (box13231_11_gram62_left.bind (run row13231Orientation.signs 24 0xa743a352a532324042a6a296a5b392b3b25332b0b25042504210b3a79384a374b07454b38473b0437043504340312130)) = box13231_11_gram63_run0 := by decide +kernel

private theorem box13231_11_gram63_run : box13231_11_gram62_left.bind (run row13231Orientation.signs 24 0xa743a352a532324042a6a296a5b392b3b25332b0b25042504210b3a79384a374b07454b38473b0437043504340312130) = box13231_11_gram63_run0 :=
  box13231_11_gram63_run0_eq

def box13231_11_gram63 : Tree 12 := .close 24 0xa743a352a532324042a6a296a5b392b3b25332b0b25042504210b3a79384a374b07454b38473b0437043504340312130
private theorem box13231_11_gram63_checked : box13231_11_gram63.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram63_run (by decide +kernel)

private def box13231_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram62_right.bind (run row13231Orientation.signs 24 0x312032b9219792a6b25372a0b2503240a23072304210a0b49384b374a374917442b384737143b0437043504340312130))).map Grid.toRows)
private def box13231_11_gram64_run0 : Option (Grid 12) := box13231_11_gram64_run0Rows.map Grid.ofRows
private theorem box13231_11_gram64_run0_eq : (box13231_11_gram62_right.bind (run row13231Orientation.signs 24 0x312032b9219792a6b25372a0b2503240a23072304210a0b49384b374a374917442b384737143b0437043504340312130)) = box13231_11_gram64_run0 := by decide +kernel

private theorem box13231_11_gram64_run : box13231_11_gram62_right.bind (run row13231Orientation.signs 24 0x312032b9219792a6b25372a0b2503240a23072304210a0b49384b374a374917442b384737143b0437043504340312130) = box13231_11_gram64_run0 :=
  box13231_11_gram64_run0_eq

def box13231_11_gram64 : Tree 12 := .close 24 0x312032b9219792a6b25372a0b2503240a23072304210a0b49384b374a374917442b384737143b0437043504340312130
private theorem box13231_11_gram64_checked : box13231_11_gram64.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram64_run (by decide +kernel)

def box13231_11_gram62 : Tree 12 := .split 15 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b074 3 4 (80576053334763) box13231_11_gram63 box13231_11_gram64
private theorem box13231_11_gram62_checked : box13231_11_gram62.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram62_run box13231_11_gram62_left_eq box13231_11_gram62_right_eq box13231_11_gram63_checked box13231_11_gram64_checked

private def box13231_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram61_right.bind (run row13231Orientation.signs 32 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543927132402130421054b342b332402130b3a7a374937442b3804372a032a064a9a296a3b4a1b4a0b4b9a49384ba74a974b374a374b1749174b074847371437043))).map Grid.toRows)
private def box13231_11_gram65_run0 : Option (Grid 12) := box13231_11_gram65_run0Rows.map Grid.ofRows
private theorem box13231_11_gram65_run0_eq : (box13231_11_gram61_right.bind (run row13231Orientation.signs 32 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543927132402130421054b342b332402130b3a7a374937442b3804372a032a064a9a296a3b4a1b4a0b4b9a49384ba74a974b374a374b1749174b074847371437043)) = box13231_11_gram65_run0 := by decide +kernel

private def box13231_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram65_run0.bind (run row13231Orientation.signs 32 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543))).map Grid.toRows)
private def box13231_11_gram65_run32 : Option (Grid 12) := box13231_11_gram65_run32Rows.map Grid.ofRows
private theorem box13231_11_gram65_run32_eq : (box13231_11_gram65_run0.bind (run row13231Orientation.signs 32 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543)) = box13231_11_gram65_run32 := by decide +kernel

private theorem box13231_11_gram65_run : box13231_11_gram61_right.bind (run row13231Orientation.signs 64 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543927132402130421054b342b332402130b3a7a374937442b3804372a032a064a9a296a3b4a1b4a0b4b9a49384ba74a974b374a374b1749174b074847371437043) = box13231_11_gram65_run32 :=
  run_from_eq row13231Orientation.signs 32 32 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543927132402130421054b342b332402130b3a7a374937442b3804372a032a064a9a296a3b4a1b4a0b4b9a49384ba74a974b374a374b1749174b074847371437043 box13231_11_gram65_run0_eq (box13231_11_gram65_run32_eq)

def box13231_11_gram65 : Tree 12 := .close 64 0xa532a321213032baa29692b3b253324042a6a296b2854253927182a03240213042a6a296425372a1927172a032a02130a296927172a032a02130a5b7a2967543927132402130421054b342b332402130b3a7a374937442b3804372a032a064a9a296a3b4a1b4a0b4b9a49384ba74a974b374a374b1749174b074847371437043
private theorem box13231_11_gram65_checked : box13231_11_gram65.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram65_run (by decide +kernel)

def box13231_11_gram61 : Tree 12 := .split 8 0x72304210b087b8748473b04370434031 4 7 (-82077642694779) box13231_11_gram62 box13231_11_gram65
private theorem box13231_11_gram61_checked : box13231_11_gram61.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram61_run box13231_11_gram61_left_eq box13231_11_gram61_right_eq box13231_11_gram62_checked box13231_11_gram65_checked

private def box13231_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram60_right.bind (run row13231Orientation.signs 32 0xa0b4a374b0749074b253b0437043324042314031324021304310423140313240423132402130431042314031b240324021304310708380434231403132402130431042109041403132404310421042b38473b0434031))).map Grid.toRows)
private def box13231_11_gram66_run0 : Option (Grid 12) := box13231_11_gram66_run0Rows.map Grid.ofRows
private theorem box13231_11_gram66_run0_eq : (box13231_11_gram60_right.bind (run row13231Orientation.signs 32 0xa0b4a374b0749074b253b0437043324042314031324021304310423140313240423132402130431042314031b240324021304310708380434231403132402130431042109041403132404310421042b38473b0434031)) = box13231_11_gram66_run0 := by decide +kernel

private def box13231_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram66_run0.bind (run row13231Orientation.signs 11 0xa0b4a374b0749074b253b04370433240423140313240))).map Grid.toRows)
private def box13231_11_gram66_run32 : Option (Grid 12) := box13231_11_gram66_run32Rows.map Grid.ofRows
private theorem box13231_11_gram66_run32_eq : (box13231_11_gram66_run0.bind (run row13231Orientation.signs 11 0xa0b4a374b0749074b253b04370433240423140313240)) = box13231_11_gram66_run32 := by decide +kernel

private theorem box13231_11_gram66_run : box13231_11_gram60_right.bind (run row13231Orientation.signs 43 0xa0b4a374b0749074b253b0437043324042314031324021304310423140313240423132402130431042314031b240324021304310708380434231403132402130431042109041403132404310421042b38473b0434031) = box13231_11_gram66_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0xa0b4a374b0749074b253b0437043324042314031324021304310423140313240423132402130431042314031b240324021304310708380434231403132402130431042109041403132404310421042b38473b0434031 box13231_11_gram66_run0_eq (box13231_11_gram66_run32_eq)

private def box13231_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram66_run32 0 0 4 7 (-82077642694779) false).map Grid.toRows)
private def box13231_11_gram66_left : Option (Grid 12) := box13231_11_gram66_leftRows.map Grid.ofRows
private theorem box13231_11_gram66_left_eq : splitChild? row13231Orientation.signs box13231_11_gram66_run32 0 0 4 7 (-82077642694779) false = box13231_11_gram66_left := by decide +kernel

private def box13231_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram66_run32 0 0 4 7 (-82077642694779) true).map Grid.toRows)
private def box13231_11_gram66_right : Option (Grid 12) := box13231_11_gram66_rightRows.map Grid.ofRows
private theorem box13231_11_gram66_right_eq : splitChild? row13231Orientation.signs box13231_11_gram66_run32 0 0 4 7 (-82077642694779) true = box13231_11_gram66_right := by decide +kernel

private def box13231_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram66_left.bind (run row13231Orientation.signs 22 0x32baa29692a4a294b2533240a320431092a642a6a296a0b4ba74a974a374b0744231403192b0a23021304310))).map Grid.toRows)
private def box13231_11_gram67_run0 : Option (Grid 12) := box13231_11_gram67_run0Rows.map Grid.ofRows
private theorem box13231_11_gram67_run0_eq : (box13231_11_gram66_left.bind (run row13231Orientation.signs 22 0x32baa29692a4a294b2533240a320431092a642a6a296a0b4ba74a974a374b0744231403192b0a23021304310)) = box13231_11_gram67_run0 := by decide +kernel

private theorem box13231_11_gram67_run : box13231_11_gram66_left.bind (run row13231Orientation.signs 22 0x32baa29692a4a294b2533240a320431092a642a6a296a0b4ba74a974a374b0744231403192b0a23021304310) = box13231_11_gram67_run0 :=
  box13231_11_gram67_run0_eq

def box13231_11_gram67 : Tree 12 := .close 22 0x32baa29692a4a294b2533240a320431092a642a6a296a0b4ba74a974a374b0744231403192b0a23021304310
private theorem box13231_11_gram67_checked : box13231_11_gram67.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram66_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram67_run (by decide +kernel)

private def box13231_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram66_right.bind (run row13231Orientation.signs 13 0x8094804390b292a690a6b974a974b074a0748473704392b0a230))).map Grid.toRows)
private def box13231_11_gram68_run0 : Option (Grid 12) := box13231_11_gram68_run0Rows.map Grid.ofRows
private theorem box13231_11_gram68_run0_eq : (box13231_11_gram66_right.bind (run row13231Orientation.signs 13 0x8094804390b292a690a6b974a974b074a0748473704392b0a230)) = box13231_11_gram68_run0 := by decide +kernel

private theorem box13231_11_gram68_run : box13231_11_gram66_right.bind (run row13231Orientation.signs 13 0x8094804390b292a690a6b974a974b074a0748473704392b0a230) = box13231_11_gram68_run0 :=
  box13231_11_gram68_run0_eq

def box13231_11_gram68 : Tree 12 := .close 13 0x8094804390b292a690a6b974a974b074a0748473704392b0a230
private theorem box13231_11_gram68_checked : box13231_11_gram68.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram68_run (by decide +kernel)

def box13231_11_gram66 : Tree 12 := .split 43 0xa0b4a374b0749074b253b0437043324042314031324021304310423140313240423132402130431042314031b240324021304310708380434231403132402130431042109041403132404310421042b38473b0434031 4 7 (-82077642694779) box13231_11_gram67 box13231_11_gram68
private theorem box13231_11_gram66_checked : box13231_11_gram66.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram66_run box13231_11_gram66_left_eq box13231_11_gram66_right_eq box13231_11_gram67_checked box13231_11_gram68_checked

def box13231_11_gram60 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (91592069920696) box13231_11_gram61 box13231_11_gram66
private theorem box13231_11_gram60_checked : box13231_11_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram60_run box13231_11_gram60_left_eq box13231_11_gram60_right_eq box13231_11_gram61_checked box13231_11_gram66_checked

def box13231_11_gram48 : Tree 12 := .split 0 0x0 4 7 (-93393977152715) box13231_11_gram49 box13231_11_gram60
theorem box13231_11_gram48_checked : box13231_11_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram48_run box13231_11_gram48_left_eq box13231_11_gram48_right_eq box13231_11_gram49_checked box13231_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
