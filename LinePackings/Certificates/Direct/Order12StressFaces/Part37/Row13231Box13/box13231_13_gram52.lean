module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box13.Bounds

/-! # Gram checks for row 13231 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_13_gram52_run : box13231_13_gram22_right.bind (run row13231Orientation.signs 0 0x0) = box13231_13_gram22_right :=
  run_from_zero row13231Orientation.signs 0 box13231_13_gram22_right

private def box13231_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram22_right 0 0 4 7 (-93337617770343) false).map Grid.toRows)
private def box13231_13_gram52_left : Option (Grid 12) := box13231_13_gram52_leftRows.map Grid.ofRows
private theorem box13231_13_gram52_left_eq : splitChild? row13231Orientation.signs box13231_13_gram22_right 0 0 4 7 (-93337617770343) false = box13231_13_gram52_left := by decide +kernel

private def box13231_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram22_right 0 0 4 7 (-93337617770343) true).map Grid.toRows)
private def box13231_13_gram52_right : Option (Grid 12) := box13231_13_gram52_rightRows.map Grid.ofRows
private theorem box13231_13_gram52_right_eq : splitChild? row13231Orientation.signs box13231_13_gram22_right 0 0 4 7 (-93337617770343) true = box13231_13_gram52_right := by decide +kernel

private def box13231_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram52_left.bind (run row13231Orientation.signs 3 0x64975487ba74))).map Grid.toRows)
private def box13231_13_gram53_run0 : Option (Grid 12) := box13231_13_gram53_run0Rows.map Grid.ofRows
private theorem box13231_13_gram53_run0_eq : (box13231_13_gram52_left.bind (run row13231Orientation.signs 3 0x64975487ba74)) = box13231_13_gram53_run0 := by decide +kernel

private theorem box13231_13_gram53_run : box13231_13_gram52_left.bind (run row13231Orientation.signs 3 0x64975487ba74) = box13231_13_gram53_run0 :=
  box13231_13_gram53_run0_eq

private def box13231_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram53_run0 0 0 3 4 (92276533657368) false).map Grid.toRows)
private def box13231_13_gram53_left : Option (Grid 12) := box13231_13_gram53_leftRows.map Grid.ofRows
private theorem box13231_13_gram53_left_eq : splitChild? row13231Orientation.signs box13231_13_gram53_run0 0 0 3 4 (92276533657368) false = box13231_13_gram53_left := by decide +kernel

private def box13231_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram53_run0 0 0 3 4 (92276533657368) true).map Grid.toRows)
private def box13231_13_gram53_right : Option (Grid 12) := box13231_13_gram53_rightRows.map Grid.ofRows
private theorem box13231_13_gram53_right_eq : splitChild? row13231Orientation.signs box13231_13_gram53_run0 0 0 3 4 (92276533657368) true = box13231_13_gram53_right := by decide +kernel

private def box13231_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram53_left.bind (run row13231Orientation.signs 6 0x708380438473a04190414031))).map Grid.toRows)
private def box13231_13_gram54_run0 : Option (Grid 12) := box13231_13_gram54_run0Rows.map Grid.ofRows
private theorem box13231_13_gram54_run0_eq : (box13231_13_gram53_left.bind (run row13231Orientation.signs 6 0x708380438473a04190414031)) = box13231_13_gram54_run0 := by decide +kernel

private theorem box13231_13_gram54_run : box13231_13_gram53_left.bind (run row13231Orientation.signs 6 0x708380438473a04190414031) = box13231_13_gram54_run0 :=
  box13231_13_gram54_run0_eq

private def box13231_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram54_run0 0 0 4 7 (-104280172048346) false).map Grid.toRows)
private def box13231_13_gram54_left : Option (Grid 12) := box13231_13_gram54_leftRows.map Grid.ofRows
private theorem box13231_13_gram54_left_eq : splitChild? row13231Orientation.signs box13231_13_gram54_run0 0 0 4 7 (-104280172048346) false = box13231_13_gram54_left := by decide +kernel

private def box13231_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram54_run0 0 0 4 7 (-104280172048346) true).map Grid.toRows)
private def box13231_13_gram54_right : Option (Grid 12) := box13231_13_gram54_rightRows.map Grid.ofRows
private theorem box13231_13_gram54_right_eq : splitChild? row13231Orientation.signs box13231_13_gram54_run0 0 0 4 7 (-104280172048346) true = box13231_13_gram54_right := by decide +kernel

private def box13231_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram54_left.bind (run row13231Orientation.signs 19 0xb9a4a974a9b7a8b7b9a4b840a9b7b9a4b0438043a9b7b0a76497ba74a9749174a07484737043))).map Grid.toRows)
private def box13231_13_gram55_run0 : Option (Grid 12) := box13231_13_gram55_run0Rows.map Grid.ofRows
private theorem box13231_13_gram55_run0_eq : (box13231_13_gram54_left.bind (run row13231Orientation.signs 19 0xb9a4a974a9b7a8b7b9a4b840a9b7b9a4b0438043a9b7b0a76497ba74a9749174a07484737043)) = box13231_13_gram55_run0 := by decide +kernel

private theorem box13231_13_gram55_run : box13231_13_gram54_left.bind (run row13231Orientation.signs 19 0xb9a4a974a9b7a8b7b9a4b840a9b7b9a4b0438043a9b7b0a76497ba74a9749174a07484737043) = box13231_13_gram55_run0 :=
  box13231_13_gram55_run0_eq

private def box13231_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram55_run0 0 0 3 4 (81510826731528) false).map Grid.toRows)
private def box13231_13_gram55_left : Option (Grid 12) := box13231_13_gram55_leftRows.map Grid.ofRows
private theorem box13231_13_gram55_left_eq : splitChild? row13231Orientation.signs box13231_13_gram55_run0 0 0 3 4 (81510826731528) false = box13231_13_gram55_left := by decide +kernel

private def box13231_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram55_run0 0 0 3 4 (81510826731528) true).map Grid.toRows)
private def box13231_13_gram55_right : Option (Grid 12) := box13231_13_gram55_rightRows.map Grid.ofRows
private theorem box13231_13_gram55_right_eq : splitChild? row13231Orientation.signs box13231_13_gram55_run0 0 0 3 4 (81510826731528) true = box13231_13_gram55_right := by decide +kernel

private def box13231_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram55_left.bind (run row13231Orientation.signs 32 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b25390b292b032b04250a3b454b3b253504390b242b032a0b3a792a6b285a37454b3904382a0b840a230a3b4a0b49384b374a374b07490748473b043804370434031))).map Grid.toRows)
private def box13231_13_gram56_run0 : Option (Grid 12) := box13231_13_gram56_run0Rows.map Grid.ofRows
private theorem box13231_13_gram56_run0_eq : (box13231_13_gram55_left.bind (run row13231Orientation.signs 32 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b25390b292b032b04250a3b454b3b253504390b242b032a0b3a792a6b285a37454b3904382a0b840a230a3b4a0b49384b374a374b07490748473b043804370434031)) = box13231_13_gram56_run0 := by decide +kernel

private def box13231_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram56_run0.bind (run row13231Orientation.signs 18 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b253))).map Grid.toRows)
private def box13231_13_gram56_run32 : Option (Grid 12) := box13231_13_gram56_run32Rows.map Grid.ofRows
private theorem box13231_13_gram56_run32_eq : (box13231_13_gram56_run0.bind (run row13231Orientation.signs 18 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b253)) = box13231_13_gram56_run32 := by decide +kernel

private theorem box13231_13_gram56_run : box13231_13_gram55_left.bind (run row13231Orientation.signs 50 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b25390b292b032b04250a3b454b3b253504390b242b032a0b3a792a6b285a37454b3904382a0b840a230a3b4a0b49384b374a374b07490748473b043804370434031) = box13231_13_gram56_run32 :=
  run_from_eq row13231Orientation.signs 32 18 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b25390b292b032b04250a3b454b3b253504390b242b032a0b3a792a6b285a37454b3904382a0b840a230a3b4a0b49384b374a374b07490748473b043804370434031 box13231_13_gram56_run0_eq (box13231_13_gram56_run32_eq)

def box13231_13_gram56 : Tree 12 := .close 50 0xa296a29492b342b3b253324092a642a6a2969384a2b3b253425392b0849032404296b25390b292b032b04250a3b454b3b253504390b242b032a0b3a792a6b285a37454b3904382a0b840a230a3b4a0b49384b374a374b07490748473b043804370434031
private theorem box13231_13_gram56_checked : box13231_13_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram56_run (by decide +kernel)

private def box13231_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram55_right.bind (run row13231Orientation.signs 32 0x209892a682b5a2b3b253824390b292b042b032b0b290b38792a6b285a38482a0b840a230a8b7a0b4b874a374b074907470838473b04390438043704393414031))).map Grid.toRows)
private def box13231_13_gram57_run0 : Option (Grid 12) := box13231_13_gram57_run0Rows.map Grid.ofRows
private theorem box13231_13_gram57_run0_eq : (box13231_13_gram55_right.bind (run row13231Orientation.signs 32 0x209892a682b5a2b3b253824390b292b042b032b0b290b38792a6b285a38482a0b840a230a8b7a0b4b874a374b074907470838473b04390438043704393414031)) = box13231_13_gram57_run0 := by decide +kernel

private theorem box13231_13_gram57_run : box13231_13_gram55_right.bind (run row13231Orientation.signs 32 0x209892a682b5a2b3b253824390b292b042b032b0b290b38792a6b285a38482a0b840a230a8b7a0b4b874a374b074907470838473b04390438043704393414031) = box13231_13_gram57_run0 :=
  box13231_13_gram57_run0_eq

def box13231_13_gram57 : Tree 12 := .close 32 0x209892a682b5a2b3b253824390b292b042b032b0b290b38792a6b285a38482a0b840a230a8b7a0b4b874a374b074907470838473b04390438043704393414031
private theorem box13231_13_gram57_checked : box13231_13_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram57_run (by decide +kernel)

def box13231_13_gram55 : Tree 12 := .split 19 0xb9a4a974a9b7a8b7b9a4b840a9b7b9a4b0438043a9b7b0a76497ba74a9749174a07484737043 3 4 (81510826731528) box13231_13_gram56 box13231_13_gram57
private theorem box13231_13_gram55_checked : box13231_13_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram55_run box13231_13_gram55_left_eq box13231_13_gram55_right_eq box13231_13_gram56_checked box13231_13_gram57_checked

private def box13231_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram54_right.bind (run row13231Orientation.signs 6 0xb9a4a974a9b7b0a7ba747043))).map Grid.toRows)
private def box13231_13_gram58_run0 : Option (Grid 12) := box13231_13_gram58_run0Rows.map Grid.ofRows
private theorem box13231_13_gram58_run0_eq : (box13231_13_gram54_right.bind (run row13231Orientation.signs 6 0xb9a4a974a9b7b0a7ba747043)) = box13231_13_gram58_run0 := by decide +kernel

private theorem box13231_13_gram58_run : box13231_13_gram54_right.bind (run row13231Orientation.signs 6 0xb9a4a974a9b7b0a7ba747043) = box13231_13_gram58_run0 :=
  box13231_13_gram58_run0_eq

private def box13231_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram58_run0 0 0 3 4 (81510826731528) false).map Grid.toRows)
private def box13231_13_gram58_left : Option (Grid 12) := box13231_13_gram58_leftRows.map Grid.ofRows
private theorem box13231_13_gram58_left_eq : splitChild? row13231Orientation.signs box13231_13_gram58_run0 0 0 3 4 (81510826731528) false = box13231_13_gram58_left := by decide +kernel

private def box13231_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram58_run0 0 0 3 4 (81510826731528) true).map Grid.toRows)
private def box13231_13_gram58_right : Option (Grid 12) := box13231_13_gram58_rightRows.map Grid.ofRows
private theorem box13231_13_gram58_right_eq : splitChild? row13231Orientation.signs box13231_13_gram58_run0 0 0 3 4 (81510826731528) true = box13231_13_gram58_right := by decide +kernel

private def box13231_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram58_left.bind (run row13231Orientation.signs 32 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250324042535043905232404210b3a792a695a49084a374a5b395b354b342b380435043a2302130a5b7a3b4a0b49384b374a374b074907454b38473b04370434031))).map Grid.toRows)
private def box13231_13_gram59_run0 : Option (Grid 12) := box13231_13_gram59_run0Rows.map Grid.ofRows
private theorem box13231_13_gram59_run0_eq : (box13231_13_gram58_left.bind (run row13231Orientation.signs 32 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250324042535043905232404210b3a792a695a49084a374a5b395b354b342b380435043a2302130a5b7a3b4a0b49384b374a374b074907454b38473b04370434031)) = box13231_13_gram59_run0 := by decide +kernel

private def box13231_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram59_run0.bind (run row13231Orientation.signs 15 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250))).map Grid.toRows)
private def box13231_13_gram59_run32 : Option (Grid 12) := box13231_13_gram59_run32Rows.map Grid.ofRows
private theorem box13231_13_gram59_run32_eq : (box13231_13_gram59_run0.bind (run row13231Orientation.signs 15 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250)) = box13231_13_gram59_run32 := by decide +kernel

private theorem box13231_13_gram59_run : box13231_13_gram58_left.bind (run row13231Orientation.signs 47 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250324042535043905232404210b3a792a695a49084a374a5b395b354b342b380435043a2302130a5b7a3b4a0b49384b374a374b074907454b38473b04370434031) = box13231_13_gram59_run32 :=
  run_from_eq row13231Orientation.signs 32 15 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250324042535043905232404210b3a792a695a49084a374a5b395b354b342b380435043a2302130a5b7a3b4a0b49384b374a374b074907454b38473b04370434031 box13231_13_gram59_run0_eq (box13231_13_gram59_run32_eq)

def box13231_13_gram59 : Tree 12 := .close 47 0xa296a974a2b3b25392b09780324042969084b253905292b08490b2504250324042535043905232404210b3a792a695a49084a374a5b395b354b342b380435043a2302130a5b7a3b4a0b49384b374a374b074907454b38473b04370434031
private theorem box13231_13_gram59_checked : box13231_13_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram59_run (by decide +kernel)

private def box13231_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram58_right.bind (run row13231Orientation.signs 32 0xa296a29492714231218082407240324082b542b3b290b840213092a6917481437143804372a03240a230723071304210a0b4a374b074907442b38473b04370434031))).map Grid.toRows)
private def box13231_13_gram60_run0 : Option (Grid 12) := box13231_13_gram60_run0Rows.map Grid.ofRows
private theorem box13231_13_gram60_run0_eq : (box13231_13_gram58_right.bind (run row13231Orientation.signs 32 0xa296a29492714231218082407240324082b542b3b290b840213092a6917481437143804372a03240a230723071304210a0b4a374b074907442b38473b04370434031)) = box13231_13_gram60_run0 := by decide +kernel

private def box13231_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram60_run0.bind (run row13231Orientation.signs 1 0xa296))).map Grid.toRows)
private def box13231_13_gram60_run32 : Option (Grid 12) := box13231_13_gram60_run32Rows.map Grid.ofRows
private theorem box13231_13_gram60_run32_eq : (box13231_13_gram60_run0.bind (run row13231Orientation.signs 1 0xa296)) = box13231_13_gram60_run32 := by decide +kernel

private theorem box13231_13_gram60_run : box13231_13_gram58_right.bind (run row13231Orientation.signs 33 0xa296a29492714231218082407240324082b542b3b290b840213092a6917481437143804372a03240a230723071304210a0b4a374b074907442b38473b04370434031) = box13231_13_gram60_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0xa296a29492714231218082407240324082b542b3b290b840213092a6917481437143804372a03240a230723071304210a0b4a374b074907442b38473b04370434031 box13231_13_gram60_run0_eq (box13231_13_gram60_run32_eq)

def box13231_13_gram60 : Tree 12 := .close 33 0xa296a29492714231218082407240324082b542b3b290b840213092a6917481437143804372a03240a230723071304210a0b4a374b074907442b38473b04370434031
private theorem box13231_13_gram60_checked : box13231_13_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram60_run (by decide +kernel)

def box13231_13_gram58 : Tree 12 := .split 6 0xb9a4a974a9b7b0a7ba747043 3 4 (81510826731528) box13231_13_gram59 box13231_13_gram60
private theorem box13231_13_gram58_checked : box13231_13_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram58_run box13231_13_gram58_left_eq box13231_13_gram58_right_eq box13231_13_gram59_checked box13231_13_gram60_checked

def box13231_13_gram54 : Tree 12 := .split 6 0x708380438473a04190414031 4 7 (-104280172048346) box13231_13_gram55 box13231_13_gram58
private theorem box13231_13_gram54_checked : box13231_13_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram54_run box13231_13_gram54_left_eq box13231_13_gram54_right_eq box13231_13_gram55_checked box13231_13_gram58_checked

private def box13231_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram53_right.bind (run row13231Orientation.signs 32 0xb38742b34231b84032402130b38742314031b84032404310b074b0434231403121304310b0a770838473b24380437043a081403132404310a07481438043423140312130431084734031324043104210937442b390414031))).map Grid.toRows)
private def box13231_13_gram61_run0 : Option (Grid 12) := box13231_13_gram61_run0Rows.map Grid.ofRows
private theorem box13231_13_gram61_run0_eq : (box13231_13_gram53_right.bind (run row13231Orientation.signs 32 0xb38742b34231b84032402130b38742314031b84032404310b074b0434231403121304310b0a770838473b24380437043a081403132404310a07481438043423140312130431084734031324043104210937442b390414031)) = box13231_13_gram61_run0 := by decide +kernel

private def box13231_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram61_run0.bind (run row13231Orientation.signs 12 0xb38742b34231b84032402130b38742314031b84032404310))).map Grid.toRows)
private def box13231_13_gram61_run32 : Option (Grid 12) := box13231_13_gram61_run32Rows.map Grid.ofRows
private theorem box13231_13_gram61_run32_eq : (box13231_13_gram61_run0.bind (run row13231Orientation.signs 12 0xb38742b34231b84032402130b38742314031b84032404310)) = box13231_13_gram61_run32 := by decide +kernel

private theorem box13231_13_gram61_run : box13231_13_gram53_right.bind (run row13231Orientation.signs 44 0xb38742b34231b84032402130b38742314031b84032404310b074b0434231403121304310b0a770838473b24380437043a081403132404310a07481438043423140312130431084734031324043104210937442b390414031) = box13231_13_gram61_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0xb38742b34231b84032402130b38742314031b84032404310b074b0434231403121304310b0a770838473b24380437043a081403132404310a07481438043423140312130431084734031324043104210937442b390414031 box13231_13_gram61_run0_eq (box13231_13_gram61_run32_eq)

private def box13231_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram61_run32 0 0 4 7 (-104280172048346) false).map Grid.toRows)
private def box13231_13_gram61_left : Option (Grid 12) := box13231_13_gram61_leftRows.map Grid.ofRows
private theorem box13231_13_gram61_left_eq : splitChild? row13231Orientation.signs box13231_13_gram61_run32 0 0 4 7 (-104280172048346) false = box13231_13_gram61_left := by decide +kernel

private def box13231_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram61_run32 0 0 4 7 (-104280172048346) true).map Grid.toRows)
private def box13231_13_gram61_right : Option (Grid 12) := box13231_13_gram61_rightRows.map Grid.ofRows
private theorem box13231_13_gram61_right_eq : splitChild? row13231Orientation.signs box13231_13_gram61_run32 0 0 4 7 (-104280172048346) true = box13231_13_gram61_right := by decide +kernel

private def box13231_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram61_left.bind (run row13231Orientation.signs 32 0x32baa3b7b387a296b285b8a4a974a2b3a98392b032b0b9408240a8b7a3b7b0a7b387b285a0b4b8a47084ba74b874a874a374b0749074708384739043804370438240))).map Grid.toRows)
private def box13231_13_gram62_run0 : Option (Grid 12) := box13231_13_gram62_run0Rows.map Grid.ofRows
private theorem box13231_13_gram62_run0_eq : (box13231_13_gram61_left.bind (run row13231Orientation.signs 32 0x32baa3b7b387a296b285b8a4a974a2b3a98392b032b0b9408240a8b7a3b7b0a7b387b285a0b4b8a47084ba74b874a874a374b0749074708384739043804370438240)) = box13231_13_gram62_run0 := by decide +kernel

private def box13231_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram62_run0.bind (run row13231Orientation.signs 1 0x32ba))).map Grid.toRows)
private def box13231_13_gram62_run32 : Option (Grid 12) := box13231_13_gram62_run32Rows.map Grid.ofRows
private theorem box13231_13_gram62_run32_eq : (box13231_13_gram62_run0.bind (run row13231Orientation.signs 1 0x32ba)) = box13231_13_gram62_run32 := by decide +kernel

private theorem box13231_13_gram62_run : box13231_13_gram61_left.bind (run row13231Orientation.signs 33 0x32baa3b7b387a296b285b8a4a974a2b3a98392b032b0b9408240a8b7a3b7b0a7b387b285a0b4b8a47084ba74b874a874a374b0749074708384739043804370438240) = box13231_13_gram62_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x32baa3b7b387a296b285b8a4a974a2b3a98392b032b0b9408240a8b7a3b7b0a7b387b285a0b4b8a47084ba74b874a874a374b0749074708384739043804370438240 box13231_13_gram62_run0_eq (box13231_13_gram62_run32_eq)

def box13231_13_gram62 : Tree 12 := .close 33 0x32baa3b7b387a296b285b8a4a974a2b3a98392b032b0b9408240a8b7a3b7b0a7b387b285a0b4b8a47084ba74b874a874a374b0749074708384739043804370438240
private theorem box13231_13_gram62_checked : box13231_13_gram62.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram62_run (by decide +kernel)

private def box13231_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram61_right.bind (run row13231Orientation.signs 32 0x20944293904390b243929342423192b03240213092a642a6a296b9a4a974b253423192b03240a23021304310a9b7a0b4ba74b974a374b074907442b37083b253b04390438043704342314031324021304310))).map Grid.toRows)
private def box13231_13_gram63_run0 : Option (Grid 12) := box13231_13_gram63_run0Rows.map Grid.ofRows
private theorem box13231_13_gram63_run0_eq : (box13231_13_gram61_right.bind (run row13231Orientation.signs 32 0x20944293904390b243929342423192b03240213092a642a6a296b9a4a974b253423192b03240a23021304310a9b7a0b4ba74b974a374b074907442b37083b253b04390438043704342314031324021304310)) = box13231_13_gram63_run0 := by decide +kernel

private def box13231_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram63_run0.bind (run row13231Orientation.signs 9 0x20944293904390b243929342423192b03240))).map Grid.toRows)
private def box13231_13_gram63_run32 : Option (Grid 12) := box13231_13_gram63_run32Rows.map Grid.ofRows
private theorem box13231_13_gram63_run32_eq : (box13231_13_gram63_run0.bind (run row13231Orientation.signs 9 0x20944293904390b243929342423192b03240)) = box13231_13_gram63_run32 := by decide +kernel

private theorem box13231_13_gram63_run : box13231_13_gram61_right.bind (run row13231Orientation.signs 41 0x20944293904390b243929342423192b03240213092a642a6a296b9a4a974b253423192b03240a23021304310a9b7a0b4ba74b974a374b074907442b37083b253b04390438043704342314031324021304310) = box13231_13_gram63_run32 :=
  run_from_eq row13231Orientation.signs 32 9 0x20944293904390b243929342423192b03240213092a642a6a296b9a4a974b253423192b03240a23021304310a9b7a0b4ba74b974a374b074907442b37083b253b04390438043704342314031324021304310 box13231_13_gram63_run0_eq (box13231_13_gram63_run32_eq)

def box13231_13_gram63 : Tree 12 := .close 41 0x20944293904390b243929342423192b03240213092a642a6a296b9a4a974b253423192b03240a23021304310a9b7a0b4ba74b974a374b074907442b37083b253b04390438043704342314031324021304310
private theorem box13231_13_gram63_checked : box13231_13_gram63.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram63_run (by decide +kernel)

def box13231_13_gram61 : Tree 12 := .split 44 0xb38742b34231b84032402130b38742314031b84032404310b074b0434231403121304310b0a770838473b24380437043a081403132404310a07481438043423140312130431084734031324043104210937442b390414031 4 7 (-104280172048346) box13231_13_gram62 box13231_13_gram63
private theorem box13231_13_gram61_checked : box13231_13_gram61.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram61_run box13231_13_gram61_left_eq box13231_13_gram61_right_eq box13231_13_gram62_checked box13231_13_gram63_checked

def box13231_13_gram53 : Tree 12 := .split 3 0x64975487ba74 3 4 (92276533657368) box13231_13_gram54 box13231_13_gram61
private theorem box13231_13_gram53_checked : box13231_13_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram53_run box13231_13_gram53_left_eq box13231_13_gram53_right_eq box13231_13_gram54_checked box13231_13_gram61_checked

private def box13231_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram52_right.bind (run row13231Orientation.signs 1 0xba74))).map Grid.toRows)
private def box13231_13_gram64_run0 : Option (Grid 12) := box13231_13_gram64_run0Rows.map Grid.ofRows
private theorem box13231_13_gram64_run0_eq : (box13231_13_gram52_right.bind (run row13231Orientation.signs 1 0xba74)) = box13231_13_gram64_run0 := by decide +kernel

private theorem box13231_13_gram64_run : box13231_13_gram52_right.bind (run row13231Orientation.signs 1 0xba74) = box13231_13_gram64_run0 :=
  box13231_13_gram64_run0_eq

private def box13231_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram64_run0 0 0 3 4 (92276533657368) false).map Grid.toRows)
private def box13231_13_gram64_left : Option (Grid 12) := box13231_13_gram64_leftRows.map Grid.ofRows
private theorem box13231_13_gram64_left_eq : splitChild? row13231Orientation.signs box13231_13_gram64_run0 0 0 3 4 (92276533657368) false = box13231_13_gram64_left := by decide +kernel

private def box13231_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram64_run0 0 0 3 4 (92276533657368) true).map Grid.toRows)
private def box13231_13_gram64_right : Option (Grid 12) := box13231_13_gram64_rightRows.map Grid.ofRows
private theorem box13231_13_gram64_right_eq : splitChild? row13231Orientation.signs box13231_13_gram64_run0 0 0 3 4 (92276533657368) true = box13231_13_gram64_right := by decide +kernel

private def box13231_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram64_left.bind (run row13231Orientation.signs 10 0xb043b041904172304210b1a75483714370434031))).map Grid.toRows)
private def box13231_13_gram65_run0 : Option (Grid 12) := box13231_13_gram65_run0Rows.map Grid.ofRows
private theorem box13231_13_gram65_run0_eq : (box13231_13_gram64_left.bind (run row13231Orientation.signs 10 0xb043b041904172304210b1a75483714370434031)) = box13231_13_gram65_run0 := by decide +kernel

private theorem box13231_13_gram65_run : box13231_13_gram64_left.bind (run row13231Orientation.signs 10 0xb043b041904172304210b1a75483714370434031) = box13231_13_gram65_run0 :=
  box13231_13_gram65_run0_eq

private def box13231_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram65_run0 0 0 4 7 (-82395063492341) false).map Grid.toRows)
private def box13231_13_gram65_left : Option (Grid 12) := box13231_13_gram65_leftRows.map Grid.ofRows
private theorem box13231_13_gram65_left_eq : splitChild? row13231Orientation.signs box13231_13_gram65_run0 0 0 4 7 (-82395063492341) false = box13231_13_gram65_left := by decide +kernel

private def box13231_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram65_run0 0 0 4 7 (-82395063492341) true).map Grid.toRows)
private def box13231_13_gram65_right : Option (Grid 12) := box13231_13_gram65_rightRows.map Grid.ofRows
private theorem box13231_13_gram65_right_eq : splitChild? row13231Orientation.signs box13231_13_gram65_run0 0 0 4 7 (-82395063492341) true = box13231_13_gram65_right := by decide +kernel

private def box13231_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram65_left.bind (run row13231Orientation.signs 13 0x324054b342b3b3a7b9a4a974a374a9b76497a3b4ba74b3748473))).map Grid.toRows)
private def box13231_13_gram66_run0 : Option (Grid 12) := box13231_13_gram66_run0Rows.map Grid.ofRows
private theorem box13231_13_gram66_run0_eq : (box13231_13_gram65_left.bind (run row13231Orientation.signs 13 0x324054b342b3b3a7b9a4a974a374a9b76497a3b4ba74b3748473)) = box13231_13_gram66_run0 := by decide +kernel

private theorem box13231_13_gram66_run : box13231_13_gram65_left.bind (run row13231Orientation.signs 13 0x324054b342b3b3a7b9a4a974a374a9b76497a3b4ba74b3748473) = box13231_13_gram66_run0 :=
  box13231_13_gram66_run0_eq

private def box13231_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram66_run0 0 0 3 4 (81510826731528) false).map Grid.toRows)
private def box13231_13_gram66_left : Option (Grid 12) := box13231_13_gram66_leftRows.map Grid.ofRows
private theorem box13231_13_gram66_left_eq : splitChild? row13231Orientation.signs box13231_13_gram66_run0 0 0 3 4 (81510826731528) false = box13231_13_gram66_left := by decide +kernel

private def box13231_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram66_run0 0 0 3 4 (81510826731528) true).map Grid.toRows)
private def box13231_13_gram66_right : Option (Grid 12) := box13231_13_gram66_rightRows.map Grid.ofRows
private theorem box13231_13_gram66_right_eq : splitChild? row13231Orientation.signs box13231_13_gram66_run0 0 0 3 4 (81510826731528) true = box13231_13_gram66_right := by decide +kernel

private def box13231_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram66_left.bind (run row13231Orientation.signs 32 0xa352a532324042a6a296a2b392b3b25332a04250a296a5b354b3504392b0b2504210b3a7a0b493849084a374b074907454b38473b04380437043504340312130))).map Grid.toRows)
private def box13231_13_gram67_run0 : Option (Grid 12) := box13231_13_gram67_run0Rows.map Grid.ofRows
private theorem box13231_13_gram67_run0_eq : (box13231_13_gram66_left.bind (run row13231Orientation.signs 32 0xa352a532324042a6a296a2b392b3b25332a04250a296a5b354b3504392b0b2504210b3a7a0b493849084a374b074907454b38473b04380437043504340312130)) = box13231_13_gram67_run0 := by decide +kernel

private theorem box13231_13_gram67_run : box13231_13_gram66_left.bind (run row13231Orientation.signs 32 0xa352a532324042a6a296a2b392b3b25332a04250a296a5b354b3504392b0b2504210b3a7a0b493849084a374b074907454b38473b04380437043504340312130) = box13231_13_gram67_run0 :=
  box13231_13_gram67_run0_eq

def box13231_13_gram67 : Tree 12 := .close 32 0xa352a532324042a6a296a2b392b3b25332a04250a296a5b354b3504392b0b2504210b3a7a0b493849084a374b074907454b38473b04380437043504340312130
private theorem box13231_13_gram67_checked : box13231_13_gram67.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram67_run (by decide +kernel)

private def box13231_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram66_right.bind (run row13231Orientation.signs 31 0x809490529271724092a695a4a5b395b3423172a03240a230723021304210a0b49384b374a37493749174b074907442b384737143b0438043704350434031))).map Grid.toRows)
private def box13231_13_gram68_run0 : Option (Grid 12) := box13231_13_gram68_run0Rows.map Grid.ofRows
private theorem box13231_13_gram68_run0_eq : (box13231_13_gram66_right.bind (run row13231Orientation.signs 31 0x809490529271724092a695a4a5b395b3423172a03240a230723021304210a0b49384b374a37493749174b074907442b384737143b0438043704350434031)) = box13231_13_gram68_run0 := by decide +kernel

private theorem box13231_13_gram68_run : box13231_13_gram66_right.bind (run row13231Orientation.signs 31 0x809490529271724092a695a4a5b395b3423172a03240a230723021304210a0b49384b374a37493749174b074907442b384737143b0438043704350434031) = box13231_13_gram68_run0 :=
  box13231_13_gram68_run0_eq

def box13231_13_gram68 : Tree 12 := .close 31 0x809490529271724092a695a4a5b395b3423172a03240a230723021304210a0b49384b374a37493749174b074907442b384737143b0438043704350434031
private theorem box13231_13_gram68_checked : box13231_13_gram68.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram68_run (by decide +kernel)

def box13231_13_gram66 : Tree 12 := .split 13 0x324054b342b3b3a7b9a4a974a374a9b76497a3b4ba74b3748473 3 4 (81510826731528) box13231_13_gram67 box13231_13_gram68
private theorem box13231_13_gram66_checked : box13231_13_gram66.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram66_run box13231_13_gram66_left_eq box13231_13_gram66_right_eq box13231_13_gram67_checked box13231_13_gram68_checked

private def box13231_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram65_right.bind (run row13231Orientation.signs 32 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130a296927172a032404210a2969271213032404210213054b342b372a03240b3a7a296b9a4a974a37442b3a9b7a3b4a1b4a0b4ba74b374b1749174b07471437043))).map Grid.toRows)
private def box13231_13_gram69_run0 : Option (Grid 12) := box13231_13_gram69_run0Rows.map Grid.ofRows
private theorem box13231_13_gram69_run0_eq : (box13231_13_gram65_right.bind (run row13231Orientation.signs 32 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130a296927172a032404210a2969271213032404210213054b342b372a03240b3a7a296b9a4a974a37442b3a9b7a3b4a1b4a0b4ba74b374b1749174b07471437043)) = box13231_13_gram69_run0 := by decide +kernel

private def box13231_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram69_run0.bind (run row13231Orientation.signs 14 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130))).map Grid.toRows)
private def box13231_13_gram69_run32 : Option (Grid 12) := box13231_13_gram69_run32Rows.map Grid.ofRows
private theorem box13231_13_gram69_run32_eq : (box13231_13_gram69_run0.bind (run row13231Orientation.signs 14 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130)) = box13231_13_gram69_run32 := by decide +kernel

private theorem box13231_13_gram69_run : box13231_13_gram65_right.bind (run row13231Orientation.signs 46 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130a296927172a032404210a2969271213032404210213054b342b372a03240b3a7a296b9a4a974a37442b3a9b7a3b4a1b4a0b4ba74b374b1749174b07471437043) = box13231_13_gram69_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130a296927172a032404210a2969271213032404210213054b342b372a03240b3a7a296b9a4a974a37442b3a9b7a3b4a1b4a0b4ba74b374b1749174b07471437043 box13231_13_gram69_run0_eq (box13231_13_gram69_run32_eq)

private def box13231_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram69_run32 0 0 3 4 (81510826731528) false).map Grid.toRows)
private def box13231_13_gram69_left : Option (Grid 12) := box13231_13_gram69_leftRows.map Grid.ofRows
private theorem box13231_13_gram69_left_eq : splitChild? row13231Orientation.signs box13231_13_gram69_run32 0 0 3 4 (81510826731528) false = box13231_13_gram69_left := by decide +kernel

private def box13231_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram69_run32 0 0 3 4 (81510826731528) true).map Grid.toRows)
private def box13231_13_gram69_right : Option (Grid 12) := box13231_13_gram69_rightRows.map Grid.ofRows
private theorem box13231_13_gram69_right_eq : splitChild? row13231Orientation.signs box13231_13_gram69_run32 0 0 3 4 (81510826731528) true = box13231_13_gram69_right := by decide +kernel

private def box13231_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram69_left.bind (run row13231Orientation.signs 19 0x92a6a2b392b3b25332a0b250b3a7a296a0b49384a374a0748473b04370435043927140312130))).map Grid.toRows)
private def box13231_13_gram70_run0 : Option (Grid 12) := box13231_13_gram70_run0Rows.map Grid.ofRows
private theorem box13231_13_gram70_run0_eq : (box13231_13_gram69_left.bind (run row13231Orientation.signs 19 0x92a6a2b392b3b25332a0b250b3a7a296a0b49384a374a0748473b04370435043927140312130)) = box13231_13_gram70_run0 := by decide +kernel

private theorem box13231_13_gram70_run : box13231_13_gram69_left.bind (run row13231Orientation.signs 19 0x92a6a2b392b3b25332a0b250b3a7a296a0b49384a374a0748473b04370435043927140312130) = box13231_13_gram70_run0 :=
  box13231_13_gram70_run0_eq

def box13231_13_gram70 : Tree 12 := .close 19 0x92a6a2b392b3b25332a0b250b3a7a296a0b49384a374a0748473b04370435043927140312130
private theorem box13231_13_gram70_checked : box13231_13_gram70.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram70_run (by decide +kernel)

private def box13231_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram69_right.bind (run row13231Orientation.signs 15 0x92a6a2b392b3b25332b09384b374a3748473b253b243b043423140312130))).map Grid.toRows)
private def box13231_13_gram71_run0 : Option (Grid 12) := box13231_13_gram71_run0Rows.map Grid.ofRows
private theorem box13231_13_gram71_run0_eq : (box13231_13_gram69_right.bind (run row13231Orientation.signs 15 0x92a6a2b392b3b25332b09384b374a3748473b253b243b043423140312130)) = box13231_13_gram71_run0 := by decide +kernel

private theorem box13231_13_gram71_run : box13231_13_gram69_right.bind (run row13231Orientation.signs 15 0x92a6a2b392b3b25332b09384b374a3748473b253b243b043423140312130) = box13231_13_gram71_run0 :=
  box13231_13_gram71_run0_eq

def box13231_13_gram71 : Tree 12 := .close 15 0x92a6a2b392b3b25332b09384b374a3748473b253b243b043423140312130
private theorem box13231_13_gram71_checked : box13231_13_gram71.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram71_run (by decide +kernel)

def box13231_13_gram69 : Tree 12 := .split 46 0x72a132a0a296927172a12130a296927172a032a0a296927172a02130a296927172a032404210a2969271213032404210213054b342b372a03240b3a7a296b9a4a974a37442b3a9b7a3b4a1b4a0b4ba74b374b1749174b07471437043 3 4 (81510826731528) box13231_13_gram70 box13231_13_gram71
private theorem box13231_13_gram69_checked : box13231_13_gram69.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram69_run box13231_13_gram69_left_eq box13231_13_gram69_right_eq box13231_13_gram70_checked box13231_13_gram71_checked

def box13231_13_gram65 : Tree 12 := .split 10 0xb043b041904172304210b1a75483714370434031 4 7 (-82395063492341) box13231_13_gram66 box13231_13_gram69
private theorem box13231_13_gram65_checked : box13231_13_gram65.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box13231_13_gram65_run box13231_13_gram65_left_eq box13231_13_gram65_right_eq box13231_13_gram66_checked box13231_13_gram69_checked

private def box13231_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram64_right.bind (run row13231Orientation.signs 32 0x4031324043104231403121304310403132404310423140312130431032404231403132402130431042314031324021304310b243423140313240213043104210403132404310421042b390414031))).map Grid.toRows)
private def box13231_13_gram72_run0 : Option (Grid 12) := box13231_13_gram72_run0Rows.map Grid.ofRows
private theorem box13231_13_gram72_run0_eq : (box13231_13_gram64_right.bind (run row13231Orientation.signs 32 0x4031324043104231403121304310403132404310423140312130431032404231403132402130431042314031324021304310b243423140313240213043104210403132404310421042b390414031)) = box13231_13_gram72_run0 := by decide +kernel

private def box13231_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram72_run0.bind (run row13231Orientation.signs 7 0x4031324043104231403121304310))).map Grid.toRows)
private def box13231_13_gram72_run32 : Option (Grid 12) := box13231_13_gram72_run32Rows.map Grid.ofRows
private theorem box13231_13_gram72_run32_eq : (box13231_13_gram72_run0.bind (run row13231Orientation.signs 7 0x4031324043104231403121304310)) = box13231_13_gram72_run32 := by decide +kernel

private theorem box13231_13_gram72_run : box13231_13_gram64_right.bind (run row13231Orientation.signs 39 0x4031324043104231403121304310403132404310423140312130431032404231403132402130431042314031324021304310b243423140313240213043104210403132404310421042b390414031) = box13231_13_gram72_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x4031324043104231403121304310403132404310423140312130431032404231403132402130431042314031324021304310b243423140313240213043104210403132404310421042b390414031 box13231_13_gram72_run0_eq (box13231_13_gram72_run32_eq)

private def box13231_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram72_run32 0 0 4 7 (-82395063492341) false).map Grid.toRows)
private def box13231_13_gram72_left : Option (Grid 12) := box13231_13_gram72_leftRows.map Grid.ofRows
private theorem box13231_13_gram72_left_eq : splitChild? row13231Orientation.signs box13231_13_gram72_run32 0 0 4 7 (-82395063492341) false = box13231_13_gram72_left := by decide +kernel

private def box13231_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_13_gram72_run32 0 0 4 7 (-82395063492341) true).map Grid.toRows)
private def box13231_13_gram72_right : Option (Grid 12) := box13231_13_gram72_rightRows.map Grid.ofRows
private theorem box13231_13_gram72_right_eq : splitChild? row13231Orientation.signs box13231_13_gram72_run32 0 0 4 7 (-82395063492341) true = box13231_13_gram72_right := by decide +kernel

private def box13231_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram72_left.bind (run row13231Orientation.signs 32 0x20b992a6a294b253924390b2b092324092a642a6a296a294423192b0213092a6b9a4a974b0749074a2b37083b253b0438043b04132404310a9b7b1a76497ba74a374a174847370434231403121304310))).map Grid.toRows)
private def box13231_13_gram73_run0 : Option (Grid 12) := box13231_13_gram73_run0Rows.map Grid.ofRows
private theorem box13231_13_gram73_run0_eq : (box13231_13_gram72_left.bind (run row13231Orientation.signs 32 0x20b992a6a294b253924390b2b092324092a642a6a296a294423192b0213092a6b9a4a974b0749074a2b37083b253b0438043b04132404310a9b7b1a76497ba74a374a174847370434231403121304310)) = box13231_13_gram73_run0 := by decide +kernel

private def box13231_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram73_run0.bind (run row13231Orientation.signs 8 0x20b992a6a294b253924390b2b0923240))).map Grid.toRows)
private def box13231_13_gram73_run32 : Option (Grid 12) := box13231_13_gram73_run32Rows.map Grid.ofRows
private theorem box13231_13_gram73_run32_eq : (box13231_13_gram73_run0.bind (run row13231Orientation.signs 8 0x20b992a6a294b253924390b2b0923240)) = box13231_13_gram73_run32 := by decide +kernel

private theorem box13231_13_gram73_run : box13231_13_gram72_left.bind (run row13231Orientation.signs 40 0x20b992a6a294b253924390b2b092324092a642a6a296a294423192b0213092a6b9a4a974b0749074a2b37083b253b0438043b04132404310a9b7b1a76497ba74a374a174847370434231403121304310) = box13231_13_gram73_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x20b992a6a294b253924390b2b092324092a642a6a296a294423192b0213092a6b9a4a974b0749074a2b37083b253b0438043b04132404310a9b7b1a76497ba74a374a174847370434231403121304310 box13231_13_gram73_run0_eq (box13231_13_gram73_run32_eq)

def box13231_13_gram73 : Tree 12 := .close 40 0x20b992a6a294b253924390b2b092324092a642a6a296a294423192b0213092a6b9a4a974b0749074a2b37083b253b0438043b04132404310a9b7b1a76497ba74a374a174847370434231403121304310
private theorem box13231_13_gram73_checked : box13231_13_gram73.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box13231_13_gram73_run (by decide +kernel)

private def box13231_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_13_gram72_right.bind (run row13231Orientation.signs 22 0xa23032baa296a0b4a974b074b253927172407230a9b7b09772b4ba74b974a374917490747143b0437043b042))).map Grid.toRows)
private def box13231_13_gram74_run0 : Option (Grid 12) := box13231_13_gram74_run0Rows.map Grid.ofRows
private theorem box13231_13_gram74_run0_eq : (box13231_13_gram72_right.bind (run row13231Orientation.signs 22 0xa23032baa296a0b4a974b074b253927172407230a9b7b09772b4ba74b974a374917490747143b0437043b042)) = box13231_13_gram74_run0 := by decide +kernel

private theorem box13231_13_gram74_run : box13231_13_gram72_right.bind (run row13231Orientation.signs 22 0xa23032baa296a0b4a974b074b253927172407230a9b7b09772b4ba74b974a374917490747143b0437043b042) = box13231_13_gram74_run0 :=
  box13231_13_gram74_run0_eq

def box13231_13_gram74 : Tree 12 := .close 22 0xa23032baa296a0b4a974b074b253927172407230a9b7b09772b4ba74b974a374917490747143b0437043b042
private theorem box13231_13_gram74_checked : box13231_13_gram74.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box13231_13_gram74_run (by decide +kernel)

def box13231_13_gram72 : Tree 12 := .split 39 0x4031324043104231403121304310403132404310423140312130431032404231403132402130431042314031324021304310b243423140313240213043104210403132404310421042b390414031 4 7 (-82395063492341) box13231_13_gram73 box13231_13_gram74
private theorem box13231_13_gram72_checked : box13231_13_gram72.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram72_run box13231_13_gram72_left_eq box13231_13_gram72_right_eq box13231_13_gram73_checked box13231_13_gram74_checked

def box13231_13_gram64 : Tree 12 := .split 1 0xba74 3 4 (92276533657368) box13231_13_gram65 box13231_13_gram72
private theorem box13231_13_gram64_checked : box13231_13_gram64.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram64_run box13231_13_gram64_left_eq box13231_13_gram64_right_eq box13231_13_gram65_checked box13231_13_gram72_checked

def box13231_13_gram52 : Tree 12 := .split 0 0x0 4 7 (-93337617770343) box13231_13_gram53 box13231_13_gram64
theorem box13231_13_gram52_checked : box13231_13_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_13_gram52_run box13231_13_gram52_left_eq box13231_13_gram52_right_eq box13231_13_gram53_checked box13231_13_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
