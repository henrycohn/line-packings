module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12.Bounds

/-! # Gram checks for row 13231 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram22_right.bind (run row13231Orientation.signs 1 0x42b3))).map Grid.toRows)
private def box13231_12_gram48_run0 : Option (Grid 12) := box13231_12_gram48_run0Rows.map Grid.ofRows
private theorem box13231_12_gram48_run0_eq : (box13231_12_gram22_right.bind (run row13231Orientation.signs 1 0x42b3)) = box13231_12_gram48_run0 := by decide +kernel

private theorem box13231_12_gram48_run : box13231_12_gram22_right.bind (run row13231Orientation.signs 1 0x42b3) = box13231_12_gram48_run0 :=
  box13231_12_gram48_run0_eq

private def box13231_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram48_run0 0 0 4 7 (-93368128789781) false).map Grid.toRows)
private def box13231_12_gram48_left : Option (Grid 12) := box13231_12_gram48_leftRows.map Grid.ofRows
private theorem box13231_12_gram48_left_eq : splitChild? row13231Orientation.signs box13231_12_gram48_run0 0 0 4 7 (-93368128789781) false = box13231_12_gram48_left := by decide +kernel

private def box13231_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram48_run0 0 0 4 7 (-93368128789781) true).map Grid.toRows)
private def box13231_12_gram48_right : Option (Grid 12) := box13231_12_gram48_rightRows.map Grid.ofRows
private theorem box13231_12_gram48_right_eq : splitChild? row13231Orientation.signs box13231_12_gram48_run0 0 0 4 7 (-93368128789781) true = box13231_12_gram48_right := by decide +kernel

private def box13231_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram48_left.bind (run row13231Orientation.signs 4 0x54b764977584ba74))).map Grid.toRows)
private def box13231_12_gram49_run0 : Option (Grid 12) := box13231_12_gram49_run0Rows.map Grid.ofRows
private theorem box13231_12_gram49_run0_eq : (box13231_12_gram48_left.bind (run row13231Orientation.signs 4 0x54b764977584ba74)) = box13231_12_gram49_run0 := by decide +kernel

private theorem box13231_12_gram49_run : box13231_12_gram48_left.bind (run row13231Orientation.signs 4 0x54b764977584ba74) = box13231_12_gram49_run0 :=
  box13231_12_gram49_run0_eq

private def box13231_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram49_run0 0 0 3 4 (91936278800453) false).map Grid.toRows)
private def box13231_12_gram49_left : Option (Grid 12) := box13231_12_gram49_leftRows.map Grid.ofRows
private theorem box13231_12_gram49_left_eq : splitChild? row13231Orientation.signs box13231_12_gram49_run0 0 0 3 4 (91936278800453) false = box13231_12_gram49_left := by decide +kernel

private def box13231_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram49_run0 0 0 3 4 (91936278800453) true).map Grid.toRows)
private def box13231_12_gram49_right : Option (Grid 12) := box13231_12_gram49_rightRows.map Grid.ofRows
private theorem box13231_12_gram49_right_eq : splitChild? row13231Orientation.signs box13231_12_gram49_run0 0 0 3 4 (91936278800453) true = box13231_12_gram49_right := by decide +kernel

private def box13231_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram49_left.bind (run row13231Orientation.signs 7 0x7083804354b38473a04190414031))).map Grid.toRows)
private def box13231_12_gram50_run0 : Option (Grid 12) := box13231_12_gram50_run0Rows.map Grid.ofRows
private theorem box13231_12_gram50_run0_eq : (box13231_12_gram49_left.bind (run row13231Orientation.signs 7 0x7083804354b38473a04190414031)) = box13231_12_gram50_run0 := by decide +kernel

private theorem box13231_12_gram50_run : box13231_12_gram49_left.bind (run row13231Orientation.signs 7 0x7083804354b38473a04190414031) = box13231_12_gram50_run0 :=
  box13231_12_gram50_run0_eq

private def box13231_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram50_run0 0 0 4 7 (-104498123340668) false).map Grid.toRows)
private def box13231_12_gram50_left : Option (Grid 12) := box13231_12_gram50_leftRows.map Grid.ofRows
private theorem box13231_12_gram50_left_eq : splitChild? row13231Orientation.signs box13231_12_gram50_run0 0 0 4 7 (-104498123340668) false = box13231_12_gram50_left := by decide +kernel

private def box13231_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram50_run0 0 0 4 7 (-104498123340668) true).map Grid.toRows)
private def box13231_12_gram50_right : Option (Grid 12) := box13231_12_gram50_rightRows.map Grid.ofRows
private theorem box13231_12_gram50_right_eq : splitChild? row13231Orientation.signs box13231_12_gram50_run0 0 0 4 7 (-104498123340668) true = box13231_12_gram50_right := by decide +kernel

private def box13231_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram50_left.bind (run row13231Orientation.signs 15 0xb9a4a974b840a9b7b9a4b043a9b7a5b7b0a76497ba749174a07484737043))).map Grid.toRows)
private def box13231_12_gram51_run0 : Option (Grid 12) := box13231_12_gram51_run0Rows.map Grid.ofRows
private theorem box13231_12_gram51_run0_eq : (box13231_12_gram50_left.bind (run row13231Orientation.signs 15 0xb9a4a974b840a9b7b9a4b043a9b7a5b7b0a76497ba749174a07484737043)) = box13231_12_gram51_run0 := by decide +kernel

private theorem box13231_12_gram51_run : box13231_12_gram50_left.bind (run row13231Orientation.signs 15 0xb9a4a974b840a9b7b9a4b043a9b7a5b7b0a76497ba749174a07484737043) = box13231_12_gram51_run0 :=
  box13231_12_gram51_run0_eq

private def box13231_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram51_run0 0 0 3 4 (81044925914454) false).map Grid.toRows)
private def box13231_12_gram51_left : Option (Grid 12) := box13231_12_gram51_leftRows.map Grid.ofRows
private theorem box13231_12_gram51_left_eq : splitChild? row13231Orientation.signs box13231_12_gram51_run0 0 0 3 4 (81044925914454) false = box13231_12_gram51_left := by decide +kernel

private def box13231_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram51_run0 0 0 3 4 (81044925914454) true).map Grid.toRows)
private def box13231_12_gram51_right : Option (Grid 12) := box13231_12_gram51_rightRows.map Grid.ofRows
private theorem box13231_12_gram51_right_eq : splitChild? row13231Orientation.signs box13231_12_gram51_run0 0 0 3 4 (81044925914454) true = box13231_12_gram51_right := by decide +kernel

private def box13231_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram51_left.bind (run row13231Orientation.signs 32 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3b253b0435043905232a0a8b7b3a792a6b28595a4a374a5b395b354b39043504382a0b840a2304210a3b4a0b49384b374b074907454b38473b043804370434031))).map Grid.toRows)
private def box13231_12_gram52_run0 : Option (Grid 12) := box13231_12_gram52_run0Rows.map Grid.ofRows
private theorem box13231_12_gram52_run0_eq : (box13231_12_gram51_left.bind (run row13231Orientation.signs 32 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3b253b0435043905232a0a8b7b3a792a6b28595a4a374a5b395b354b39043504382a0b840a2304210a3b4a0b49384b374b074907454b38473b043804370434031)) = box13231_12_gram52_run0 := by decide +kernel

private def box13231_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram52_run0.bind (run row13231Orientation.signs 18 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3))).map Grid.toRows)
private def box13231_12_gram52_run32 : Option (Grid 12) := box13231_12_gram52_run32Rows.map Grid.ofRows
private theorem box13231_12_gram52_run32_eq : (box13231_12_gram52_run0.bind (run row13231Orientation.signs 18 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3)) = box13231_12_gram52_run32 := by decide +kernel

private theorem box13231_12_gram52_run : box13231_12_gram51_left.bind (run row13231Orientation.signs 50 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3b253b0435043905232a0a8b7b3a792a6b28595a4a374a5b395b354b39043504382a0b840a2304210a3b4a0b49384b374b074907454b38473b043804370434031) = box13231_12_gram52_run32 :=
  run_from_eq row13231Orientation.signs 32 18 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3b253b0435043905232a0a8b7b3a792a6b28595a4a374a5b395b354b39043504382a0b840a2304210a3b4a0b49384b374b074907454b38473b043804370434031 box13231_12_gram52_run0_eq (box13231_12_gram52_run32_eq)

def box13231_12_gram52 : Tree 12 := .close 50 0xa296a285a584825492b342b3b253a53284908240324042a6a29690b292b0425054b342b3b253b0435043905232a0a8b7b3a792a6b28595a4a374a5b395b354b39043504382a0b840a2304210a3b4a0b49384b374b074907454b38473b043804370434031
private theorem box13231_12_gram52_checked : box13231_12_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram52_run (by decide +kernel)

private def box13231_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram51_right.bind (run row13231Orientation.signs 25 0xb092b052b29092a6b285508454b382a0b840a230a8b7b387a0b4b874a374b074907470838473b04390438043704393414031))).map Grid.toRows)
private def box13231_12_gram53_run0 : Option (Grid 12) := box13231_12_gram53_run0Rows.map Grid.ofRows
private theorem box13231_12_gram53_run0_eq : (box13231_12_gram51_right.bind (run row13231Orientation.signs 25 0xb092b052b29092a6b285508454b382a0b840a230a8b7b387a0b4b874a374b074907470838473b04390438043704393414031)) = box13231_12_gram53_run0 := by decide +kernel

private theorem box13231_12_gram53_run : box13231_12_gram51_right.bind (run row13231Orientation.signs 25 0xb092b052b29092a6b285508454b382a0b840a230a8b7b387a0b4b874a374b074907470838473b04390438043704393414031) = box13231_12_gram53_run0 :=
  box13231_12_gram53_run0_eq

def box13231_12_gram53 : Tree 12 := .close 25 0xb092b052b29092a6b285508454b382a0b840a230a8b7b387a0b4b874a374b074907470838473b04390438043704393414031
private theorem box13231_12_gram53_checked : box13231_12_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram53_run (by decide +kernel)

def box13231_12_gram51 : Tree 12 := .split 15 0xb9a4a974b840a9b7b9a4b043a9b7a5b7b0a76497ba749174a07484737043 3 4 (81044925914454) box13231_12_gram52 box13231_12_gram53
private theorem box13231_12_gram51_checked : box13231_12_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram51_run box13231_12_gram51_left_eq box13231_12_gram51_right_eq box13231_12_gram52_checked box13231_12_gram53_checked

private def box13231_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram50_right.bind (run row13231Orientation.signs 16 0x4210213032a0a296a0b4b9a4a974b074b043a9b7b0a7a3b4b6a4ba74a0747043))).map Grid.toRows)
private def box13231_12_gram54_run0 : Option (Grid 12) := box13231_12_gram54_run0Rows.map Grid.ofRows
private theorem box13231_12_gram54_run0_eq : (box13231_12_gram50_right.bind (run row13231Orientation.signs 16 0x4210213032a0a296a0b4b9a4a974b074b043a9b7b0a7a3b4b6a4ba74a0747043)) = box13231_12_gram54_run0 := by decide +kernel

private theorem box13231_12_gram54_run : box13231_12_gram50_right.bind (run row13231Orientation.signs 16 0x4210213032a0a296a0b4b9a4a974b074b043a9b7b0a7a3b4b6a4ba74a0747043) = box13231_12_gram54_run0 :=
  box13231_12_gram54_run0_eq

private def box13231_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram54_run0 0 0 3 4 (81044925914454) false).map Grid.toRows)
private def box13231_12_gram54_left : Option (Grid 12) := box13231_12_gram54_leftRows.map Grid.ofRows
private theorem box13231_12_gram54_left_eq : splitChild? row13231Orientation.signs box13231_12_gram54_run0 0 0 3 4 (81044925914454) false = box13231_12_gram54_left := by decide +kernel

private def box13231_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram54_run0 0 0 3 4 (81044925914454) true).map Grid.toRows)
private def box13231_12_gram54_right : Option (Grid 12) := box13231_12_gram54_rightRows.map Grid.ofRows
private theorem box13231_12_gram54_right_eq : splitChild? row13231Orientation.signs box13231_12_gram54_run0 0 0 3 4 (81044925914454) true = box13231_12_gram54_right := by decide +kernel

private def box13231_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram54_left.bind (run row13231Orientation.signs 32 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084a374a5b395b354b342b38043504372a032a0a2307230213060b9a5b7a3b4a0b493849084b374a3749174b074907454b3847375437143b0438043704340313240))).map Grid.toRows)
private def box13231_12_gram55_run0 : Option (Grid 12) := box13231_12_gram55_run0Rows.map Grid.ofRows
private theorem box13231_12_gram55_run0_eq : (box13231_12_gram54_left.bind (run row13231Orientation.signs 32 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084a374a5b395b354b342b38043504372a032a0a2307230213060b9a5b7a3b4a0b493849084b374a3749174b074907454b3847375437143b0438043704340313240)) = box13231_12_gram55_run0 := by decide +kernel

private def box13231_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram55_run0.bind (run row13231Orientation.signs 28 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084))).map Grid.toRows)
private def box13231_12_gram55_run32 : Option (Grid 12) := box13231_12_gram55_run32Rows.map Grid.ofRows
private theorem box13231_12_gram55_run32_eq : (box13231_12_gram55_run0.bind (run row13231Orientation.signs 28 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084)) = box13231_12_gram55_run32 := by decide +kernel

private theorem box13231_12_gram55_run : box13231_12_gram54_left.bind (run row13231Orientation.signs 60 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084a374a5b395b354b342b38043504372a032a0a2307230213060b9a5b7a3b4a0b493849084b374a3749174b074907454b3847375437143b0438043704340313240) = box13231_12_gram55_run32 :=
  run_from_eq row13231Orientation.signs 32 28 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084a374a5b395b354b342b38043504372a032a0a2307230213060b9a5b7a3b4a0b493849084b374a3749174b074907454b3847375437143b0438043704340313240 box13231_12_gram55_run0_eq (box13231_12_gram55_run32_eq)

def box13231_12_gram55 : Tree 12 := .close 60 0x429792a672b57584a974a2b392b342b3b253849072909780b2507240324042b3425390529271b290324021304210b3a792a690a695a49084a374a5b395b354b342b38043504372a032a0a2307230213060b9a5b7a3b4a0b493849084b374a3749174b074907454b3847375437143b0438043704340313240
private theorem box13231_12_gram55_checked : box13231_12_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram55_run (by decide +kernel)

private def box13231_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram54_right.bind (run row13231Orientation.signs 25 0x3120219732b5b290724092a6917442b37143423172a03240a230723071304210a0b4b374a374b074907442b3b04370434031))).map Grid.toRows)
private def box13231_12_gram56_run0 : Option (Grid 12) := box13231_12_gram56_run0Rows.map Grid.ofRows
private theorem box13231_12_gram56_run0_eq : (box13231_12_gram54_right.bind (run row13231Orientation.signs 25 0x3120219732b5b290724092a6917442b37143423172a03240a230723071304210a0b4b374a374b074907442b3b04370434031)) = box13231_12_gram56_run0 := by decide +kernel

private theorem box13231_12_gram56_run : box13231_12_gram54_right.bind (run row13231Orientation.signs 25 0x3120219732b5b290724092a6917442b37143423172a03240a230723071304210a0b4b374a374b074907442b3b04370434031) = box13231_12_gram56_run0 :=
  box13231_12_gram56_run0_eq

def box13231_12_gram56 : Tree 12 := .close 25 0x3120219732b5b290724092a6917442b37143423172a03240a230723071304210a0b4b374a374b074907442b3b04370434031
private theorem box13231_12_gram56_checked : box13231_12_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram56_run (by decide +kernel)

def box13231_12_gram54 : Tree 12 := .split 16 0x4210213032a0a296a0b4b9a4a974b074b043a9b7b0a7a3b4b6a4ba74a0747043 3 4 (81044925914454) box13231_12_gram55 box13231_12_gram56
private theorem box13231_12_gram54_checked : box13231_12_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram54_run box13231_12_gram54_left_eq box13231_12_gram54_right_eq box13231_12_gram55_checked box13231_12_gram56_checked

def box13231_12_gram50 : Tree 12 := .split 7 0x7083804354b38473a04190414031 4 7 (-104498123340668) box13231_12_gram51 box13231_12_gram54
private theorem box13231_12_gram50_checked : box13231_12_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram50_run box13231_12_gram50_left_eq box13231_12_gram50_right_eq box13231_12_gram51_checked box13231_12_gram54_checked

private def box13231_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram49_right.bind (run row13231Orientation.signs 31 0x423140312130b387b8403240b074b0434310b0a770838473b2437043a0814231403181438043213043104031324043104210937442b38473a04190414031))).map Grid.toRows)
private def box13231_12_gram57_run0 : Option (Grid 12) := box13231_12_gram57_run0Rows.map Grid.ofRows
private theorem box13231_12_gram57_run0_eq : (box13231_12_gram49_right.bind (run row13231Orientation.signs 31 0x423140312130b387b8403240b074b0434310b0a770838473b2437043a0814231403181438043213043104031324043104210937442b38473a04190414031)) = box13231_12_gram57_run0 := by decide +kernel

private theorem box13231_12_gram57_run : box13231_12_gram49_right.bind (run row13231Orientation.signs 31 0x423140312130b387b8403240b074b0434310b0a770838473b2437043a0814231403181438043213043104031324043104210937442b38473a04190414031) = box13231_12_gram57_run0 :=
  box13231_12_gram57_run0_eq

private def box13231_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram57_run0 0 0 4 7 (-104498123340668) false).map Grid.toRows)
private def box13231_12_gram57_left : Option (Grid 12) := box13231_12_gram57_leftRows.map Grid.ofRows
private theorem box13231_12_gram57_left_eq : splitChild? row13231Orientation.signs box13231_12_gram57_run0 0 0 4 7 (-104498123340668) false = box13231_12_gram57_left := by decide +kernel

private def box13231_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram57_run0 0 0 4 7 (-104498123340668) true).map Grid.toRows)
private def box13231_12_gram57_right : Option (Grid 12) := box13231_12_gram57_rightRows.map Grid.ofRows
private theorem box13231_12_gram57_right_eq : splitChild? row13231Orientation.signs box13231_12_gram57_run0 0 0 4 7 (-104498123340668) true = box13231_12_gram57_right := by decide +kernel

private def box13231_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram57_left.bind (run row13231Orientation.signs 32 0x20b9b0a792a6a296b285a0b4b9a4a974b074a98392b0b8408240a230a8b7a3b7b0a7b387a0b47084ba74b874a374b074907442b3708384738073b253904380437043423132404310))).map Grid.toRows)
private def box13231_12_gram58_run0 : Option (Grid 12) := box13231_12_gram58_run0Rows.map Grid.ofRows
private theorem box13231_12_gram58_run0_eq : (box13231_12_gram57_left.bind (run row13231Orientation.signs 32 0x20b9b0a792a6a296b285a0b4b9a4a974b074a98392b0b8408240a230a8b7a3b7b0a7b387a0b47084ba74b874a374b074907442b3708384738073b253904380437043423132404310)) = box13231_12_gram58_run0 := by decide +kernel

private def box13231_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram58_run0.bind (run row13231Orientation.signs 4 0x20b9b0a792a6a296))).map Grid.toRows)
private def box13231_12_gram58_run32 : Option (Grid 12) := box13231_12_gram58_run32Rows.map Grid.ofRows
private theorem box13231_12_gram58_run32_eq : (box13231_12_gram58_run0.bind (run row13231Orientation.signs 4 0x20b9b0a792a6a296)) = box13231_12_gram58_run32 := by decide +kernel

private theorem box13231_12_gram58_run : box13231_12_gram57_left.bind (run row13231Orientation.signs 36 0x20b9b0a792a6a296b285a0b4b9a4a974b074a98392b0b8408240a230a8b7a3b7b0a7b387a0b47084ba74b874a374b074907442b3708384738073b253904380437043423132404310) = box13231_12_gram58_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x20b9b0a792a6a296b285a0b4b9a4a974b074a98392b0b8408240a230a8b7a3b7b0a7b387a0b47084ba74b874a374b074907442b3708384738073b253904380437043423132404310 box13231_12_gram58_run0_eq (box13231_12_gram58_run32_eq)

def box13231_12_gram58 : Tree 12 := .close 36 0x20b9b0a792a6a296b285a0b4b9a4a974b074a98392b0b8408240a230a8b7a3b7b0a7b387a0b47084ba74b874a374b074907442b3708384738073b253904380437043423132404310
private theorem box13231_12_gram58_checked : box13231_12_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram58_run (by decide +kernel)

private def box13231_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram57_right.bind (run row13231Orientation.signs 27 0x432032b9b38792a642a6a296b9a4a974b25392b0b8403240a230a9b7a0b4ba74b974a374b074907442b38473b253b043904332404310))).map Grid.toRows)
private def box13231_12_gram59_run0 : Option (Grid 12) := box13231_12_gram59_run0Rows.map Grid.ofRows
private theorem box13231_12_gram59_run0_eq : (box13231_12_gram57_right.bind (run row13231Orientation.signs 27 0x432032b9b38792a642a6a296b9a4a974b25392b0b8403240a230a9b7a0b4ba74b974a374b074907442b38473b253b043904332404310)) = box13231_12_gram59_run0 := by decide +kernel

private theorem box13231_12_gram59_run : box13231_12_gram57_right.bind (run row13231Orientation.signs 27 0x432032b9b38792a642a6a296b9a4a974b25392b0b8403240a230a9b7a0b4ba74b974a374b074907442b38473b253b043904332404310) = box13231_12_gram59_run0 :=
  box13231_12_gram59_run0_eq

def box13231_12_gram59 : Tree 12 := .close 27 0x432032b9b38792a642a6a296b9a4a974b25392b0b8403240a230a9b7a0b4ba74b974a374b074907442b38473b253b043904332404310
private theorem box13231_12_gram59_checked : box13231_12_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram59_run (by decide +kernel)

def box13231_12_gram57 : Tree 12 := .split 31 0x423140312130b387b8403240b074b0434310b0a770838473b2437043a0814231403181438043213043104031324043104210937442b38473a04190414031 4 7 (-104498123340668) box13231_12_gram58 box13231_12_gram59
private theorem box13231_12_gram57_checked : box13231_12_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram57_run box13231_12_gram57_left_eq box13231_12_gram57_right_eq box13231_12_gram58_checked box13231_12_gram59_checked

def box13231_12_gram49 : Tree 12 := .split 4 0x54b764977584ba74 3 4 (91936278800453) box13231_12_gram50 box13231_12_gram57
private theorem box13231_12_gram49_checked : box13231_12_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram49_run box13231_12_gram49_left_eq box13231_12_gram49_right_eq box13231_12_gram50_checked box13231_12_gram57_checked

private def box13231_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram48_right.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74))).map Grid.toRows)
private def box13231_12_gram60_run0 : Option (Grid 12) := box13231_12_gram60_run0Rows.map Grid.ofRows
private theorem box13231_12_gram60_run0_eq : (box13231_12_gram48_right.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74)) = box13231_12_gram60_run0 := by decide +kernel

private theorem box13231_12_gram60_run : box13231_12_gram48_right.bind (run row13231Orientation.signs 3 0xa9b7b1a7ba74) = box13231_12_gram60_run0 :=
  box13231_12_gram60_run0_eq

private def box13231_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram60_run0 0 0 3 4 (91936278800453) false).map Grid.toRows)
private def box13231_12_gram60_left : Option (Grid 12) := box13231_12_gram60_leftRows.map Grid.ofRows
private theorem box13231_12_gram60_left_eq : splitChild? row13231Orientation.signs box13231_12_gram60_run0 0 0 3 4 (91936278800453) false = box13231_12_gram60_left := by decide +kernel

private def box13231_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram60_run0 0 0 3 4 (91936278800453) true).map Grid.toRows)
private def box13231_12_gram60_right : Option (Grid 12) := box13231_12_gram60_rightRows.map Grid.ofRows
private theorem box13231_12_gram60_right_eq : splitChild? row13231Orientation.signs box13231_12_gram60_run0 0 0 3 4 (91936278800453) true = box13231_12_gram60_right := by decide +kernel

private def box13231_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram60_left.bind (run row13231Orientation.signs 10 0xb043b041904172304210b1a75483714370434031))).map Grid.toRows)
private def box13231_12_gram61_run0 : Option (Grid 12) := box13231_12_gram61_run0Rows.map Grid.ofRows
private theorem box13231_12_gram61_run0_eq : (box13231_12_gram60_left.bind (run row13231Orientation.signs 10 0xb043b041904172304210b1a75483714370434031)) = box13231_12_gram61_run0 := by decide +kernel

private theorem box13231_12_gram61_run : box13231_12_gram60_left.bind (run row13231Orientation.signs 10 0xb043b041904172304210b1a75483714370434031) = box13231_12_gram61_run0 :=
  box13231_12_gram61_run0_eq

private def box13231_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram61_run0 0 0 4 7 (-82238134238894) false).map Grid.toRows)
private def box13231_12_gram61_left : Option (Grid 12) := box13231_12_gram61_leftRows.map Grid.ofRows
private theorem box13231_12_gram61_left_eq : splitChild? row13231Orientation.signs box13231_12_gram61_run0 0 0 4 7 (-82238134238894) false = box13231_12_gram61_left := by decide +kernel

private def box13231_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram61_run0 0 0 4 7 (-82238134238894) true).map Grid.toRows)
private def box13231_12_gram61_right : Option (Grid 12) := box13231_12_gram61_rightRows.map Grid.ofRows
private theorem box13231_12_gram61_right_eq : splitChild? row13231Orientation.signs box13231_12_gram61_run0 0 0 4 7 (-82238134238894) true = box13231_12_gram61_right := by decide +kernel

private def box13231_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram61_left.bind (run row13231Orientation.signs 16 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b0747043))).map Grid.toRows)
private def box13231_12_gram62_run0 : Option (Grid 12) := box13231_12_gram62_run0Rows.map Grid.ofRows
private theorem box13231_12_gram62_run0_eq : (box13231_12_gram61_left.bind (run row13231Orientation.signs 16 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b0747043)) = box13231_12_gram62_run0 := by decide +kernel

private theorem box13231_12_gram62_run : box13231_12_gram61_left.bind (run row13231Orientation.signs 16 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b0747043) = box13231_12_gram62_run0 :=
  box13231_12_gram62_run0_eq

private def box13231_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram62_run0 0 0 3 4 (81044925914454) false).map Grid.toRows)
private def box13231_12_gram62_left : Option (Grid 12) := box13231_12_gram62_leftRows.map Grid.ofRows
private theorem box13231_12_gram62_left_eq : splitChild? row13231Orientation.signs box13231_12_gram62_run0 0 0 3 4 (81044925914454) false = box13231_12_gram62_left := by decide +kernel

private def box13231_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram62_run0 0 0 3 4 (81044925914454) true).map Grid.toRows)
private def box13231_12_gram62_right : Option (Grid 12) := box13231_12_gram62_rightRows.map Grid.ofRows
private theorem box13231_12_gram62_right_eq : splitChild? row13231Orientation.signs box13231_12_gram62_run0 0 0 3 4 (81044925914454) true = box13231_12_gram62_right := by decide +kernel

private def box13231_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram62_left.bind (run row13231Orientation.signs 18 0x32baa296a2b392b3b253b250324042b342504210b3a79384a37454b38473504340312130))).map Grid.toRows)
private def box13231_12_gram63_run0 : Option (Grid 12) := box13231_12_gram63_run0Rows.map Grid.ofRows
private theorem box13231_12_gram63_run0_eq : (box13231_12_gram62_left.bind (run row13231Orientation.signs 18 0x32baa296a2b392b3b253b250324042b342504210b3a79384a37454b38473504340312130)) = box13231_12_gram63_run0 := by decide +kernel

private theorem box13231_12_gram63_run : box13231_12_gram62_left.bind (run row13231Orientation.signs 18 0x32baa296a2b392b3b253b250324042b342504210b3a79384a37454b38473504340312130) = box13231_12_gram63_run0 :=
  box13231_12_gram63_run0_eq

def box13231_12_gram63 : Tree 12 := .close 18 0x32baa296a2b392b3b253b250324042b342504210b3a79384a37454b38473504340312130
private theorem box13231_12_gram63_checked : box13231_12_gram63.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram63_run (by decide +kernel)

private def box13231_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram62_right.bind (run row13231Orientation.signs 32 0x9052927172902130721072b932b921b992a695a49084a5b395b392b3b253804372a0b2503240a230421090a6a0b49384b374a374b1749174907442b384737143b0437043504340312130))).map Grid.toRows)
private def box13231_12_gram64_run0 : Option (Grid 12) := box13231_12_gram64_run0Rows.map Grid.ofRows
private theorem box13231_12_gram64_run0_eq : (box13231_12_gram62_right.bind (run row13231Orientation.signs 32 0x9052927172902130721072b932b921b992a695a49084a5b395b392b3b253804372a0b2503240a230421090a6a0b49384b374a374b1749174907442b384737143b0437043504340312130)) = box13231_12_gram64_run0 := by decide +kernel

private def box13231_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram64_run0.bind (run row13231Orientation.signs 5 0x90529271729021307210))).map Grid.toRows)
private def box13231_12_gram64_run32 : Option (Grid 12) := box13231_12_gram64_run32Rows.map Grid.ofRows
private theorem box13231_12_gram64_run32_eq : (box13231_12_gram64_run0.bind (run row13231Orientation.signs 5 0x90529271729021307210)) = box13231_12_gram64_run32 := by decide +kernel

private theorem box13231_12_gram64_run : box13231_12_gram62_right.bind (run row13231Orientation.signs 37 0x9052927172902130721072b932b921b992a695a49084a5b395b392b3b253804372a0b2503240a230421090a6a0b49384b374a374b1749174907442b384737143b0437043504340312130) = box13231_12_gram64_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x9052927172902130721072b932b921b992a695a49084a5b395b392b3b253804372a0b2503240a230421090a6a0b49384b374a374b1749174907442b384737143b0437043504340312130 box13231_12_gram64_run0_eq (box13231_12_gram64_run32_eq)

def box13231_12_gram64 : Tree 12 := .close 37 0x9052927172902130721072b932b921b992a695a49084a5b395b392b3b253804372a0b2503240a230421090a6a0b49384b374a374b1749174907442b384737143b0437043504340312130
private theorem box13231_12_gram64_checked : box13231_12_gram64.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram64_run (by decide +kernel)

def box13231_12_gram62 : Tree 12 := .split 16 0x324054b342b3b3a7a37432a0a296a3b4a0b4b9a4ba74a974b374a374b0747043 3 4 (81044925914454) box13231_12_gram63 box13231_12_gram64
private theorem box13231_12_gram62_checked : box13231_12_gram62.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram62_run box13231_12_gram62_left_eq box13231_12_gram62_right_eq box13231_12_gram63_checked box13231_12_gram64_checked

private def box13231_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram61_right.bind (run row13231Orientation.signs 32 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7a2967543927132402130421054b342b3a873b85332402130b3a7a37442b3804372a032a0a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043))).map Grid.toRows)
private def box13231_12_gram65_run0 : Option (Grid 12) := box13231_12_gram65_run0Rows.map Grid.ofRows
private theorem box13231_12_gram65_run0_eq : (box13231_12_gram61_right.bind (run row13231Orientation.signs 32 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7a2967543927132402130421054b342b3a873b85332402130b3a7a37442b3804372a032a0a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043)) = box13231_12_gram65_run0 := by decide +kernel

private def box13231_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram65_run0.bind (run row13231Orientation.signs 32 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7))).map Grid.toRows)
private def box13231_12_gram65_run32 : Option (Grid 12) := box13231_12_gram65_run32Rows.map Grid.ofRows
private theorem box13231_12_gram65_run32_eq : (box13231_12_gram65_run0.bind (run row13231Orientation.signs 32 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7)) = box13231_12_gram65_run32 := by decide +kernel

private def box13231_12_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram65_run32.bind (run row13231Orientation.signs 13 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296))).map Grid.toRows)
private def box13231_12_gram65_run64 : Option (Grid 12) := box13231_12_gram65_run64Rows.map Grid.ofRows
private theorem box13231_12_gram65_run64_eq : (box13231_12_gram65_run32.bind (run row13231Orientation.signs 13 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296)) = box13231_12_gram65_run64 := by decide +kernel

private theorem box13231_12_gram65_run : box13231_12_gram61_right.bind (run row13231Orientation.signs 77 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7a2967543927132402130421054b342b3a873b85332402130b3a7a37442b3804372a032a0a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043) = box13231_12_gram65_run64 :=
  run_from_eq row13231Orientation.signs 32 45 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7a2967543927132402130421054b342b3a873b85332402130b3a7a37442b3804372a032a0a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043 box13231_12_gram65_run0_eq (run_from_eq row13231Orientation.signs 32 13 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7 box13231_12_gram65_run32_eq (box13231_12_gram65_run64_eq))

def box13231_12_gram65 : Tree 12 := .close 77 0xa352a532324042a7a29672b592a4b2a3b25342b0324042a6a296b25392713240213042a6a296b28572a19271423182a032a02130a296425372a1927172a032a02130a296927172a032a02130a296927172a0324021304210a5b7a2967543927132402130421054b342b3a873b85332402130b3a7a37442b3804372a032a0a296a3b4a1b4a0b4ba74a974b374a374b1749174b074847371437043
private theorem box13231_12_gram65_checked : box13231_12_gram65.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram61_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram65_run (by decide +kernel)

def box13231_12_gram61 : Tree 12 := .split 10 0xb043b041904172304210b1a75483714370434031 4 7 (-82238134238894) box13231_12_gram62 box13231_12_gram65
private theorem box13231_12_gram61_checked : box13231_12_gram61.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram60_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram61_run box13231_12_gram61_left_eq box13231_12_gram61_right_eq box13231_12_gram62_checked box13231_12_gram65_checked

private def box13231_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram60_right.bind (run row13231Orientation.signs 16 0x3240423140312130431040313240b24342312130431090413240421042b34031))).map Grid.toRows)
private def box13231_12_gram66_run0 : Option (Grid 12) := box13231_12_gram66_run0Rows.map Grid.ofRows
private theorem box13231_12_gram66_run0_eq : (box13231_12_gram60_right.bind (run row13231Orientation.signs 16 0x3240423140312130431040313240b24342312130431090413240421042b34031)) = box13231_12_gram66_run0 := by decide +kernel

private theorem box13231_12_gram66_run : box13231_12_gram60_right.bind (run row13231Orientation.signs 16 0x3240423140312130431040313240b24342312130431090413240421042b34031) = box13231_12_gram66_run0 :=
  box13231_12_gram66_run0_eq

private def box13231_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram66_run0 0 0 4 7 (-82238134238894) false).map Grid.toRows)
private def box13231_12_gram66_left : Option (Grid 12) := box13231_12_gram66_leftRows.map Grid.ofRows
private theorem box13231_12_gram66_left_eq : splitChild? row13231Orientation.signs box13231_12_gram66_run0 0 0 4 7 (-82238134238894) false = box13231_12_gram66_left := by decide +kernel

private def box13231_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram66_run0 0 0 4 7 (-82238134238894) true).map Grid.toRows)
private def box13231_12_gram66_right : Option (Grid 12) := box13231_12_gram66_rightRows.map Grid.ofRows
private theorem box13231_12_gram66_right_eq : splitChild? row13231Orientation.signs box13231_12_gram66_run0 0 0 4 7 (-82238134238894) true = box13231_12_gram66_right := by decide +kernel

private def box13231_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram66_left.bind (run row13231Orientation.signs 28 0x4290924092a642a6a296a29490b292b092a6b0749074a2b37083b2538043b04132406497b9a4ba74a974a374b1748473b043704342312130))).map Grid.toRows)
private def box13231_12_gram67_run0 : Option (Grid 12) := box13231_12_gram67_run0Rows.map Grid.ofRows
private theorem box13231_12_gram67_run0_eq : (box13231_12_gram66_left.bind (run row13231Orientation.signs 28 0x4290924092a642a6a296a29490b292b092a6b0749074a2b37083b2538043b04132406497b9a4ba74a974a374b1748473b043704342312130)) = box13231_12_gram67_run0 := by decide +kernel

private theorem box13231_12_gram67_run : box13231_12_gram66_left.bind (run row13231Orientation.signs 28 0x4290924092a642a6a296a29490b292b092a6b0749074a2b37083b2538043b04132406497b9a4ba74a974a374b1748473b043704342312130) = box13231_12_gram67_run0 :=
  box13231_12_gram67_run0_eq

def box13231_12_gram67 : Tree 12 := .close 28 0x4290924092a642a6a296a29490b292b092a6b0749074a2b37083b2538043b04132406497b9a4ba74a974a374b1748473b043704342312130
private theorem box13231_12_gram67_checked : box13231_12_gram67.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram66_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram67_run (by decide +kernel)

private def box13231_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram66_right.bind (run row13231Orientation.signs 22 0x312032ba21a7a296b253927172403240723072b4a1b4ba74a974a374b1749174714370434231403121304310))).map Grid.toRows)
private def box13231_12_gram68_run0 : Option (Grid 12) := box13231_12_gram68_run0Rows.map Grid.ofRows
private theorem box13231_12_gram68_run0_eq : (box13231_12_gram66_right.bind (run row13231Orientation.signs 22 0x312032ba21a7a296b253927172403240723072b4a1b4ba74a974a374b1749174714370434231403121304310)) = box13231_12_gram68_run0 := by decide +kernel

private theorem box13231_12_gram68_run : box13231_12_gram66_right.bind (run row13231Orientation.signs 22 0x312032ba21a7a296b253927172403240723072b4a1b4ba74a974a374b1749174714370434231403121304310) = box13231_12_gram68_run0 :=
  box13231_12_gram68_run0_eq

def box13231_12_gram68 : Tree 12 := .close 22 0x312032ba21a7a296b253927172403240723072b4a1b4ba74a974a374b1749174714370434231403121304310
private theorem box13231_12_gram68_checked : box13231_12_gram68.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram68_run (by decide +kernel)

def box13231_12_gram66 : Tree 12 := .split 16 0x3240423140312130431040313240b24342312130431090413240421042b34031 4 7 (-82238134238894) box13231_12_gram67 box13231_12_gram68
private theorem box13231_12_gram66_checked : box13231_12_gram66.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram66_run box13231_12_gram66_left_eq box13231_12_gram66_right_eq box13231_12_gram67_checked box13231_12_gram68_checked

def box13231_12_gram60 : Tree 12 := .split 3 0xa9b7b1a7ba74 3 4 (91936278800453) box13231_12_gram61 box13231_12_gram66
private theorem box13231_12_gram60_checked : box13231_12_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram60_run box13231_12_gram60_left_eq box13231_12_gram60_right_eq box13231_12_gram61_checked box13231_12_gram66_checked

def box13231_12_gram48 : Tree 12 := .split 1 0x42b3 4 7 (-93368128789781) box13231_12_gram49 box13231_12_gram60
theorem box13231_12_gram48_checked : box13231_12_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram48_run box13231_12_gram48_left_eq box13231_12_gram48_right_eq box13231_12_gram49_checked box13231_12_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
