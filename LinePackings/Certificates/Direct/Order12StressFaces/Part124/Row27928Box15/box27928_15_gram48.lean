module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram32_right.bind (run row27928Orientation.signs 1 0xa196))).map Grid.toRows)
private def box27928_15_gram48_run0 : Option (Grid 12) := box27928_15_gram48_run0Rows.map Grid.ofRows
private theorem box27928_15_gram48_run0_eq : (box27928_15_gram32_right.bind (run row27928Orientation.signs 1 0xa196)) = box27928_15_gram48_run0 := by decide +kernel

private theorem box27928_15_gram48_run : box27928_15_gram32_right.bind (run row27928Orientation.signs 1 0xa196) = box27928_15_gram48_run0 :=
  box27928_15_gram48_run0_eq

private def box27928_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram48_run0 0 0 1 9 (95368152781448) false).map Grid.toRows)
private def box27928_15_gram48_left : Option (Grid 12) := box27928_15_gram48_leftRows.map Grid.ofRows
private theorem box27928_15_gram48_left_eq : splitChild? row27928Orientation.signs box27928_15_gram48_run0 0 0 1 9 (95368152781448) false = box27928_15_gram48_left := by decide +kernel

private def box27928_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram48_run0 0 0 1 9 (95368152781448) true).map Grid.toRows)
private def box27928_15_gram48_right : Option (Grid 12) := box27928_15_gram48_rightRows.map Grid.ofRows
private theorem box27928_15_gram48_right_eq : splitChild? row27928Orientation.signs box27928_15_gram48_run0 0 0 1 9 (95368152781448) true = box27928_15_gram48_right := by decide +kernel

private def box27928_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram48_left.bind (run row27928Orientation.signs 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190))).map Grid.toRows)
private def box27928_15_gram49_run0 : Option (Grid 12) := box27928_15_gram49_run0Rows.map Grid.ofRows
private theorem box27928_15_gram49_run0_eq : (box27928_15_gram48_left.bind (run row27928Orientation.signs 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190)) = box27928_15_gram49_run0 := by decide +kernel

private theorem box27928_15_gram49_run : box27928_15_gram48_left.bind (run row27928Orientation.signs 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190) = box27928_15_gram49_run0 :=
  box27928_15_gram49_run0_eq

private def box27928_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram49_run0 0 0 1 6 (81703806508560) false).map Grid.toRows)
private def box27928_15_gram49_left : Option (Grid 12) := box27928_15_gram49_leftRows.map Grid.ofRows
private theorem box27928_15_gram49_left_eq : splitChild? row27928Orientation.signs box27928_15_gram49_run0 0 0 1 6 (81703806508560) false = box27928_15_gram49_left := by decide +kernel

private def box27928_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram49_run0 0 0 1 6 (81703806508560) true).map Grid.toRows)
private def box27928_15_gram49_right : Option (Grid 12) := box27928_15_gram49_rightRows.map Grid.ofRows
private theorem box27928_15_gram49_right_eq : splitChild? row27928Orientation.signs box27928_15_gram49_run0 0 0 1 6 (81703806508560) true = box27928_15_gram49_right := by decide +kernel

private def box27928_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram49_left.bind (run row27928Orientation.signs 20 0x94a0409194a0409194a0a062a29673a46092a762a391409192612190a296a1969461436192616031))).map Grid.toRows)
private def box27928_15_gram50_run0 : Option (Grid 12) := box27928_15_gram50_run0Rows.map Grid.ofRows
private theorem box27928_15_gram50_run0_eq : (box27928_15_gram49_left.bind (run row27928Orientation.signs 20 0x94a0409194a0409194a0a062a29673a46092a762a391409192612190a296a1969461436192616031)) = box27928_15_gram50_run0 := by decide +kernel

private theorem box27928_15_gram50_run : box27928_15_gram49_left.bind (run row27928Orientation.signs 20 0x94a0409194a0409194a0a062a29673a46092a762a391409192612190a296a1969461436192616031) = box27928_15_gram50_run0 :=
  box27928_15_gram50_run0_eq

private def box27928_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram50_run0 0 0 1 9 (85099107914022) false).map Grid.toRows)
private def box27928_15_gram50_left : Option (Grid 12) := box27928_15_gram50_leftRows.map Grid.ofRows
private theorem box27928_15_gram50_left_eq : splitChild? row27928Orientation.signs box27928_15_gram50_run0 0 0 1 9 (85099107914022) false = box27928_15_gram50_left := by decide +kernel

private def box27928_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram50_run0 0 0 1 9 (85099107914022) true).map Grid.toRows)
private def box27928_15_gram50_right : Option (Grid 12) := box27928_15_gram50_rightRows.map Grid.ofRows
private theorem box27928_15_gram50_right_eq : splitChild? row27928Orientation.signs box27928_15_gram50_run0 0 0 1 9 (85099107914022) true = box27928_15_gram50_right := by decide +kernel

private def box27928_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram50_left.bind (run row27928Orientation.signs 32 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a0219071647163a06276428691649182914291a09180914091926194a02190a2965296a19673648193a06276426491639143914291a091609140919561926190312190))).map Grid.toRows)
private def box27928_15_gram51_run0 : Option (Grid 12) := box27928_15_gram51_run0Rows.map Grid.ofRows
private theorem box27928_15_gram51_run0_eq : (box27928_15_gram50_left.bind (run row27928Orientation.signs 32 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a0219071647163a06276428691649182914291a09180914091926194a02190a2965296a19673648193a06276426491639143914291a091609140919561926190312190)) = box27928_15_gram51_run0 := by decide +kernel

private def box27928_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram51_run0.bind (run row27928Orientation.signs 23 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a02190))).map Grid.toRows)
private def box27928_15_gram51_run32 : Option (Grid 12) := box27928_15_gram51_run32Rows.map Grid.ofRows
private theorem box27928_15_gram51_run32_eq : (box27928_15_gram51_run0.bind (run row27928Orientation.signs 23 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a02190)) = box27928_15_gram51_run32 := by decide +kernel

private theorem box27928_15_gram51_run : box27928_15_gram50_left.bind (run row27928Orientation.signs 55 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a0219071647163a06276428691649182914291a09180914091926194a02190a2965296a19673648193a06276426491639143914291a091609140919561926190312190) = box27928_15_gram51_run32 :=
  run_from_eq row27928Orientation.signs 32 23 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a0219071647163a06276428691649182914291a09180914091926194a02190a2965296a19673648193a06276426491639143914291a091609140919561926190312190 box27928_15_gram51_run0_eq (box27928_15_gram51_run32_eq)

def box27928_15_gram51 : Tree 12 := .close 55 0x84728491829142919481219092408240942084b74287b486b6858491649182914291409185618721852194a0219071647163a06276428691649182914291a09180914091926194a02190a2965296a19673648193a06276426491639143914291a091609140919561926190312190
private theorem box27928_15_gram51_checked : box27928_15_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram51_run (by decide +kernel)

private def box27928_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram50_right.bind (run row27928Orientation.signs 30 0x6421219092409420428761928742873284918291429132914091926194a02190219673648193a0627642649163914291609140919461926190312190))).map Grid.toRows)
private def box27928_15_gram52_run0 : Option (Grid 12) := box27928_15_gram52_run0Rows.map Grid.ofRows
private theorem box27928_15_gram52_run0_eq : (box27928_15_gram50_right.bind (run row27928Orientation.signs 30 0x6421219092409420428761928742873284918291429132914091926194a02190219673648193a0627642649163914291609140919461926190312190)) = box27928_15_gram52_run0 := by decide +kernel

private theorem box27928_15_gram52_run : box27928_15_gram50_right.bind (run row27928Orientation.signs 30 0x6421219092409420428761928742873284918291429132914091926194a02190219673648193a0627642649163914291609140919461926190312190) = box27928_15_gram52_run0 :=
  box27928_15_gram52_run0_eq

def box27928_15_gram52 : Tree 12 := .close 30 0x6421219092409420428761928742873284918291429132914091926194a02190219673648193a0627642649163914291609140919461926190312190
private theorem box27928_15_gram52_checked : box27928_15_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram52_run (by decide +kernel)

def box27928_15_gram50 : Tree 12 := .split 20 0x94a0409194a0409194a0a062a29673a46092a762a391409192612190a296a1969461436192616031 1 9 (85099107914022) box27928_15_gram51 box27928_15_gram52
private theorem box27928_15_gram50_checked : box27928_15_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram50_run box27928_15_gram50_left_eq box27928_15_gram50_right_eq box27928_15_gram51_checked box27928_15_gram52_checked

private def box27928_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram49_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_15_gram53_run0 : Option (Grid 12) := box27928_15_gram53_run0Rows.map Grid.ofRows
private theorem box27928_15_gram53_run0_eq : (box27928_15_gram49_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_15_gram53_run0 := by decide +kernel

private theorem box27928_15_gram53_run : box27928_15_gram49_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_15_gram53_run0 :=
  box27928_15_gram53_run0_eq

def box27928_15_gram53 : Tree 12 := .close 2 0x92102196
private theorem box27928_15_gram53_checked : box27928_15_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram53_run (by decide +kernel)

def box27928_15_gram49 : Tree 12 := .split 18 0x8493439194a0a0626092a091a0819261a02160212190a296a196a2918091926190312190 1 6 (81703806508560) box27928_15_gram50 box27928_15_gram53
private theorem box27928_15_gram49_checked : box27928_15_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram49_run box27928_15_gram49_left_eq box27928_15_gram49_right_eq box27928_15_gram50_checked box27928_15_gram53_checked

private def box27928_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram48_right.bind (run row27928Orientation.signs 4 0x9210219690312190))).map Grid.toRows)
private def box27928_15_gram54_run0 : Option (Grid 12) := box27928_15_gram54_run0Rows.map Grid.ofRows
private theorem box27928_15_gram54_run0_eq : (box27928_15_gram48_right.bind (run row27928Orientation.signs 4 0x9210219690312190)) = box27928_15_gram54_run0 := by decide +kernel

private theorem box27928_15_gram54_run : box27928_15_gram48_right.bind (run row27928Orientation.signs 4 0x9210219690312190) = box27928_15_gram54_run0 :=
  box27928_15_gram54_run0_eq

def box27928_15_gram54 : Tree 12 := .close 4 0x9210219690312190
private theorem box27928_15_gram54_checked : box27928_15_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram54_run (by decide +kernel)

def box27928_15_gram48 : Tree 12 := .split 1 0xa196 1 9 (95368152781448) box27928_15_gram49 box27928_15_gram54
theorem box27928_15_gram48_checked : box27928_15_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram48_run box27928_15_gram48_left_eq box27928_15_gram48_right_eq box27928_15_gram49_checked box27928_15_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
