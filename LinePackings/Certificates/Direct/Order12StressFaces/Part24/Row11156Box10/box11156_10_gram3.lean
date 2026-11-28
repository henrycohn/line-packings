module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box10.Bounds

/-! # Gram checks for row 11156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_10_gram3_run : box11156_10_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram2_left

private def box11156_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram2_left 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11156_10_gram3_left : Option (Grid 12) := box11156_10_gram3_leftRows.map Grid.ofRows
private theorem box11156_10_gram3_left_eq : splitChild? row11156Orientation.signs box11156_10_gram2_left 0 0 3 4 (64032788332378) false = box11156_10_gram3_left := by decide +kernel

private def box11156_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram2_left 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11156_10_gram3_right : Option (Grid 12) := box11156_10_gram3_rightRows.map Grid.ofRows
private theorem box11156_10_gram3_right_eq : splitChild? row11156Orientation.signs box11156_10_gram2_left 0 0 3 4 (64032788332378) true = box11156_10_gram3_right := by decide +kernel

private theorem box11156_10_gram4_run : box11156_10_gram3_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram3_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram3_left

private def box11156_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram3_left 0 0 3 6 (46627659488568) false).map Grid.toRows)
private def box11156_10_gram4_left : Option (Grid 12) := box11156_10_gram4_leftRows.map Grid.ofRows
private theorem box11156_10_gram4_left_eq : splitChild? row11156Orientation.signs box11156_10_gram3_left 0 0 3 6 (46627659488568) false = box11156_10_gram4_left := by decide +kernel

private def box11156_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram3_left 0 0 3 6 (46627659488568) true).map Grid.toRows)
private def box11156_10_gram4_right : Option (Grid 12) := box11156_10_gram4_rightRows.map Grid.ofRows
private theorem box11156_10_gram4_right_eq : splitChild? row11156Orientation.signs box11156_10_gram3_left 0 0 3 6 (46627659488568) true = box11156_10_gram4_right := by decide +kernel

private def box11156_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram4_left.bind (run row11156Orientation.signs 3 0x914393646031))).map Grid.toRows)
private def box11156_10_gram5_run0 : Option (Grid 12) := box11156_10_gram5_run0Rows.map Grid.ofRows
private theorem box11156_10_gram5_run0_eq : (box11156_10_gram4_left.bind (run row11156Orientation.signs 3 0x914393646031)) = box11156_10_gram5_run0 := by decide +kernel

private theorem box11156_10_gram5_run : box11156_10_gram4_left.bind (run row11156Orientation.signs 3 0x914393646031) = box11156_10_gram5_run0 :=
  box11156_10_gram5_run0_eq

private def box11156_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram5_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11156_10_gram5_left : Option (Grid 12) := box11156_10_gram5_leftRows.map Grid.ofRows
private theorem box11156_10_gram5_left_eq : splitChild? row11156Orientation.signs box11156_10_gram5_run0 0 0 3 4 (44219253598314) false = box11156_10_gram5_left := by decide +kernel

private def box11156_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram5_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11156_10_gram5_right : Option (Grid 12) := box11156_10_gram5_rightRows.map Grid.ofRows
private theorem box11156_10_gram5_right_eq : splitChild? row11156Orientation.signs box11156_10_gram5_run0 0 0 3 4 (44219253598314) true = box11156_10_gram5_right := by decide +kernel

private def box11156_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram5_left.bind (run row11156Orientation.signs 32 0xa062a631a23132402140a130a398a198a098a2848493819342632163406382439043934160313260a340a098a39493649164849340638143614390436043934190414031))).map Grid.toRows)
private def box11156_10_gram6_run0 : Option (Grid 12) := box11156_10_gram6_run0Rows.map Grid.ofRows
private theorem box11156_10_gram6_run0_eq : (box11156_10_gram5_left.bind (run row11156Orientation.signs 32 0xa062a631a23132402140a130a398a198a098a2848493819342632163406382439043934160313260a340a098a39493649164849340638143614390436043934190414031)) = box11156_10_gram6_run0 := by decide +kernel

private def box11156_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram6_run0.bind (run row11156Orientation.signs 2 0xa062a631))).map Grid.toRows)
private def box11156_10_gram6_run32 : Option (Grid 12) := box11156_10_gram6_run32Rows.map Grid.ofRows
private theorem box11156_10_gram6_run32_eq : (box11156_10_gram6_run0.bind (run row11156Orientation.signs 2 0xa062a631)) = box11156_10_gram6_run32 := by decide +kernel

private theorem box11156_10_gram6_run : box11156_10_gram5_left.bind (run row11156Orientation.signs 34 0xa062a631a23132402140a130a398a198a098a2848493819342632163406382439043934160313260a340a098a39493649164849340638143614390436043934190414031) = box11156_10_gram6_run32 :=
  run_from_eq row11156Orientation.signs 32 2 0xa062a631a23132402140a130a398a198a098a2848493819342632163406382439043934160313260a340a098a39493649164849340638143614390436043934190414031 box11156_10_gram6_run0_eq (box11156_10_gram6_run32_eq)

def box11156_10_gram6 : Tree 12 := .close 34 0xa062a631a23132402140a130a398a198a098a2848493819342632163406382439043934160313260a340a098a39493649164849340638143614390436043934190414031
private theorem box11156_10_gram6_checked : box11156_10_gram6.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram6_run (by decide +kernel)

private def box11156_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram5_right.bind (run row11156Orientation.signs 12 0xa341a130a398a341a340a140a09893649043a04190414031))).map Grid.toRows)
private def box11156_10_gram7_run0 : Option (Grid 12) := box11156_10_gram7_run0Rows.map Grid.ofRows
private theorem box11156_10_gram7_run0_eq : (box11156_10_gram5_right.bind (run row11156Orientation.signs 12 0xa341a130a398a341a340a140a09893649043a04190414031)) = box11156_10_gram7_run0 := by decide +kernel

private theorem box11156_10_gram7_run : box11156_10_gram5_right.bind (run row11156Orientation.signs 12 0xa341a130a398a341a340a140a09893649043a04190414031) = box11156_10_gram7_run0 :=
  box11156_10_gram7_run0_eq

def box11156_10_gram7 : Tree 12 := .close 12 0xa341a130a398a341a340a140a09893649043a04190414031
private theorem box11156_10_gram7_checked : box11156_10_gram7.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram7_run (by decide +kernel)

def box11156_10_gram5 : Tree 12 := .split 3 0x914393646031 3 4 (44219253598314) box11156_10_gram6 box11156_10_gram7
private theorem box11156_10_gram5_checked : box11156_10_gram5.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram5_run box11156_10_gram5_left_eq box11156_10_gram5_right_eq box11156_10_gram6_checked box11156_10_gram7_checked

private def box11156_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram4_right.bind (run row11156Orientation.signs 1 0x9364))).map Grid.toRows)
private def box11156_10_gram8_run0 : Option (Grid 12) := box11156_10_gram8_run0Rows.map Grid.ofRows
private theorem box11156_10_gram8_run0_eq : (box11156_10_gram4_right.bind (run row11156Orientation.signs 1 0x9364)) = box11156_10_gram8_run0 := by decide +kernel

private theorem box11156_10_gram8_run : box11156_10_gram4_right.bind (run row11156Orientation.signs 1 0x9364) = box11156_10_gram8_run0 :=
  box11156_10_gram8_run0_eq

private def box11156_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram8_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11156_10_gram8_left : Option (Grid 12) := box11156_10_gram8_leftRows.map Grid.ofRows
private theorem box11156_10_gram8_left_eq : splitChild? row11156Orientation.signs box11156_10_gram8_run0 0 0 3 4 (44219253598314) false = box11156_10_gram8_left := by decide +kernel

private def box11156_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram8_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11156_10_gram8_right : Option (Grid 12) := box11156_10_gram8_rightRows.map Grid.ofRows
private theorem box11156_10_gram8_right_eq : splitChild? row11156Orientation.signs box11156_10_gram8_run0 0 0 3 4 (44219253598314) true = box11156_10_gram8_right := by decide +kernel

private def box11156_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram8_left.bind (run row11156Orientation.signs 8 0xa340a0989043903193649143a3414031))).map Grid.toRows)
private def box11156_10_gram9_run0 : Option (Grid 12) := box11156_10_gram9_run0Rows.map Grid.ofRows
private theorem box11156_10_gram9_run0_eq : (box11156_10_gram8_left.bind (run row11156Orientation.signs 8 0xa340a0989043903193649143a3414031)) = box11156_10_gram9_run0 := by decide +kernel

private theorem box11156_10_gram9_run : box11156_10_gram8_left.bind (run row11156Orientation.signs 8 0xa340a0989043903193649143a3414031) = box11156_10_gram9_run0 :=
  box11156_10_gram9_run0_eq

private def box11156_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram9_run0 0 0 3 6 (57738629800727) false).map Grid.toRows)
private def box11156_10_gram9_left : Option (Grid 12) := box11156_10_gram9_leftRows.map Grid.ofRows
private theorem box11156_10_gram9_left_eq : splitChild? row11156Orientation.signs box11156_10_gram9_run0 0 0 3 6 (57738629800727) false = box11156_10_gram9_left := by decide +kernel

private def box11156_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram9_run0 0 0 3 6 (57738629800727) true).map Grid.toRows)
private def box11156_10_gram9_right : Option (Grid 12) := box11156_10_gram9_rightRows.map Grid.ofRows
private theorem box11156_10_gram9_right_eq : splitChild? row11156Orientation.signs box11156_10_gram9_run0 0 0 3 6 (57738629800727) true = box11156_10_gram9_right := by decide +kernel

private def box11156_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram9_left.bind (run row11156Orientation.signs 32 0xa15454838463a163a64351435342a3615341324054ba86a9b4a6b4a542a5b6a451a4a263a163a6433240a39884934263406360313260a340a394936454634063614360436031))).map Grid.toRows)
private def box11156_10_gram10_run0 : Option (Grid 12) := box11156_10_gram10_run0Rows.map Grid.ofRows
private theorem box11156_10_gram10_run0_eq : (box11156_10_gram9_left.bind (run row11156Orientation.signs 32 0xa15454838463a163a64351435342a3615341324054ba86a9b4a6b4a542a5b6a451a4a263a163a6433240a39884934263406360313260a340a394936454634063614360436031)) = box11156_10_gram10_run0 := by decide +kernel

private def box11156_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram10_run0.bind (run row11156Orientation.signs 3 0xa15454838463))).map Grid.toRows)
private def box11156_10_gram10_run32 : Option (Grid 12) := box11156_10_gram10_run32Rows.map Grid.ofRows
private theorem box11156_10_gram10_run32_eq : (box11156_10_gram10_run0.bind (run row11156Orientation.signs 3 0xa15454838463)) = box11156_10_gram10_run32 := by decide +kernel

private theorem box11156_10_gram10_run : box11156_10_gram9_left.bind (run row11156Orientation.signs 35 0xa15454838463a163a64351435342a3615341324054ba86a9b4a6b4a542a5b6a451a4a263a163a6433240a39884934263406360313260a340a394936454634063614360436031) = box11156_10_gram10_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0xa15454838463a163a64351435342a3615341324054ba86a9b4a6b4a542a5b6a451a4a263a163a6433240a39884934263406360313260a340a394936454634063614360436031 box11156_10_gram10_run0_eq (box11156_10_gram10_run32_eq)

def box11156_10_gram10 : Tree 12 := .close 35 0xa15454838463a163a64351435342a3615341324054ba86a9b4a6b4a542a5b6a451a4a263a163a6433240a39884934263406360313260a340a394936454634063614360436031
private theorem box11156_10_gram10_checked : box11156_10_gram10.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram10_run (by decide +kernel)

private def box11156_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram9_right.bind (run row11156Orientation.signs 32 0xa25454838463a2435342324054ba86a9b4a6b4a542a5b6a453848463a263a943a643a361326054ba86a9b4a653a6b6a48493a1634063a6436031a398b4a59364546361436043))).map Grid.toRows)
private def box11156_10_gram11_run0 : Option (Grid 12) := box11156_10_gram11_run0Rows.map Grid.ofRows
private theorem box11156_10_gram11_run0_eq : (box11156_10_gram9_right.bind (run row11156Orientation.signs 32 0xa25454838463a2435342324054ba86a9b4a6b4a542a5b6a453848463a263a943a643a361326054ba86a9b4a653a6b6a48493a1634063a6436031a398b4a59364546361436043)) = box11156_10_gram11_run0 := by decide +kernel

private def box11156_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram11_run0.bind (run row11156Orientation.signs 3 0xa25454838463))).map Grid.toRows)
private def box11156_10_gram11_run32 : Option (Grid 12) := box11156_10_gram11_run32Rows.map Grid.ofRows
private theorem box11156_10_gram11_run32_eq : (box11156_10_gram11_run0.bind (run row11156Orientation.signs 3 0xa25454838463)) = box11156_10_gram11_run32 := by decide +kernel

private theorem box11156_10_gram11_run : box11156_10_gram9_right.bind (run row11156Orientation.signs 35 0xa25454838463a2435342324054ba86a9b4a6b4a542a5b6a453848463a263a943a643a361326054ba86a9b4a653a6b6a48493a1634063a6436031a398b4a59364546361436043) = box11156_10_gram11_run32 :=
  run_from_eq row11156Orientation.signs 32 3 0xa25454838463a2435342324054ba86a9b4a6b4a542a5b6a453848463a263a943a643a361326054ba86a9b4a653a6b6a48493a1634063a6436031a398b4a59364546361436043 box11156_10_gram11_run0_eq (box11156_10_gram11_run32_eq)

def box11156_10_gram11 : Tree 12 := .close 35 0xa25454838463a2435342324054ba86a9b4a6b4a542a5b6a453848463a263a943a643a361326054ba86a9b4a653a6b6a48493a1634063a6436031a398b4a59364546361436043
private theorem box11156_10_gram11_checked : box11156_10_gram11.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram11_run (by decide +kernel)

def box11156_10_gram9 : Tree 12 := .split 8 0xa340a0989043903193649143a3414031 3 6 (57738629800727) box11156_10_gram10 box11156_10_gram11
private theorem box11156_10_gram9_checked : box11156_10_gram9.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram9_run box11156_10_gram9_left_eq box11156_10_gram9_right_eq box11156_10_gram10_checked box11156_10_gram11_checked

private def box11156_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram8_right.bind (run row11156Orientation.signs 32 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a64392438243b342a3418490a14093a8a398b4a5a084a25472638043a3418490a340a14054baa09890438043b43284903240b4a59364849354639043a04190414031))).map Grid.toRows)
private def box11156_10_gram12_run0 : Option (Grid 12) := box11156_10_gram12_run0Rows.map Grid.ofRows
private theorem box11156_10_gram12_run0_eq : (box11156_10_gram8_right.bind (run row11156Orientation.signs 32 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a64392438243b342a3418490a14093a8a398b4a5a084a25472638043a3418490a340a14054baa09890438043b43284903240b4a59364849354639043a04190414031)) = box11156_10_gram12_run0 := by decide +kernel

private def box11156_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram12_run0.bind (run row11156Orientation.signs 20 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a643))).map Grid.toRows)
private def box11156_10_gram12_run32 : Option (Grid 12) := box11156_10_gram12_run32Rows.map Grid.ofRows
private theorem box11156_10_gram12_run32_eq : (box11156_10_gram12_run0.bind (run row11156Orientation.signs 20 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a643)) = box11156_10_gram12_run32 := by decide +kernel

private theorem box11156_10_gram12_run : box11156_10_gram8_right.bind (run row11156Orientation.signs 52 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a64392438243b342a3418490a14093a8a398b4a5a084a25472638043a3418490a340a14054baa09890438043b43284903240b4a59364849354639043a04190414031) = box11156_10_gram12_run32 :=
  run_from_eq row11156Orientation.signs 32 20 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a64392438243b342a3418490a14093a8a398b4a5a084a25472638043a3418490a340a14054baa09890438043b43284903240b4a59364849354639043a04190414031 box11156_10_gram12_run0_eq (box11156_10_gram12_run32_eq)

def box11156_10_gram12 : Tree 12 := .close 52 0x329832b7b3a692a6a3869286b2a582a5a285b6a4a694869486a384a3a8938493a983a263a943a64392438243b342a3418490a14093a8a398b4a5a084a25472638043a3418490a340a14054baa09890438043b43284903240b4a59364849354639043a04190414031
private theorem box11156_10_gram12_checked : box11156_10_gram12.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram12_run (by decide +kernel)

def box11156_10_gram8 : Tree 12 := .split 1 0x9364 3 4 (44219253598314) box11156_10_gram9 box11156_10_gram12
private theorem box11156_10_gram8_checked : box11156_10_gram8.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram8_run box11156_10_gram8_left_eq box11156_10_gram8_right_eq box11156_10_gram9_checked box11156_10_gram12_checked

def box11156_10_gram4 : Tree 12 := .split 0 0x0 3 6 (46627659488568) box11156_10_gram5 box11156_10_gram8
private theorem box11156_10_gram4_checked : box11156_10_gram4.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram4_run box11156_10_gram4_left_eq box11156_10_gram4_right_eq box11156_10_gram5_checked box11156_10_gram8_checked

private def box11156_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram3_right.bind (run row11156Orientation.signs 3 0xa14232404031))).map Grid.toRows)
private def box11156_10_gram13_run0 : Option (Grid 12) := box11156_10_gram13_run0Rows.map Grid.ofRows
private theorem box11156_10_gram13_run0_eq : (box11156_10_gram3_right.bind (run row11156Orientation.signs 3 0xa14232404031)) = box11156_10_gram13_run0 := by decide +kernel

private theorem box11156_10_gram13_run : box11156_10_gram3_right.bind (run row11156Orientation.signs 3 0xa14232404031) = box11156_10_gram13_run0 :=
  box11156_10_gram13_run0_eq

private def box11156_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram13_run0 0 0 3 6 (46627659488568) false).map Grid.toRows)
private def box11156_10_gram13_left : Option (Grid 12) := box11156_10_gram13_leftRows.map Grid.ofRows
private theorem box11156_10_gram13_left_eq : splitChild? row11156Orientation.signs box11156_10_gram13_run0 0 0 3 6 (46627659488568) false = box11156_10_gram13_left := by decide +kernel

private def box11156_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram13_run0 0 0 3 6 (46627659488568) true).map Grid.toRows)
private def box11156_10_gram13_right : Option (Grid 12) := box11156_10_gram13_rightRows.map Grid.ofRows
private theorem box11156_10_gram13_right_eq : splitChild? row11156Orientation.signs box11156_10_gram13_run0 0 0 3 6 (46627659488568) true = box11156_10_gram13_right := by decide +kernel

private def box11156_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram13_left.bind (run row11156Orientation.signs 3 0xa14293642163))).map Grid.toRows)
private def box11156_10_gram14_run0 : Option (Grid 12) := box11156_10_gram14_run0Rows.map Grid.ofRows
private theorem box11156_10_gram14_run0_eq : (box11156_10_gram13_left.bind (run row11156Orientation.signs 3 0xa14293642163)) = box11156_10_gram14_run0 := by decide +kernel

private theorem box11156_10_gram14_run : box11156_10_gram13_left.bind (run row11156Orientation.signs 3 0xa14293642163) = box11156_10_gram14_run0 :=
  box11156_10_gram14_run0_eq

private def box11156_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram14_run0 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11156_10_gram14_left : Option (Grid 12) := box11156_10_gram14_leftRows.map Grid.ofRows
private theorem box11156_10_gram14_left_eq : splitChild? row11156Orientation.signs box11156_10_gram14_run0 0 0 3 4 (83846323066442) false = box11156_10_gram14_left := by decide +kernel

private def box11156_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram14_run0 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11156_10_gram14_right : Option (Grid 12) := box11156_10_gram14_rightRows.map Grid.ofRows
private theorem box11156_10_gram14_right_eq : splitChild? row11156Orientation.signs box11156_10_gram14_run0 0 0 3 4 (83846323066442) true = box11156_10_gram14_right := by decide +kernel

private def box11156_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram14_left.bind (run row11156Orientation.signs 13 0xa341a130a398a0848493a340a09893649043a341a04190414031))).map Grid.toRows)
private def box11156_10_gram15_run0 : Option (Grid 12) := box11156_10_gram15_run0Rows.map Grid.ofRows
private theorem box11156_10_gram15_run0_eq : (box11156_10_gram14_left.bind (run row11156Orientation.signs 13 0xa341a130a398a0848493a340a09893649043a341a04190414031)) = box11156_10_gram15_run0 := by decide +kernel

private theorem box11156_10_gram15_run : box11156_10_gram14_left.bind (run row11156Orientation.signs 13 0xa341a130a398a0848493a340a09893649043a341a04190414031) = box11156_10_gram15_run0 :=
  box11156_10_gram15_run0_eq

def box11156_10_gram15 : Tree 12 := .close 13 0xa341a130a398a0848493a340a09893649043a341a04190414031
private theorem box11156_10_gram15_checked : box11156_10_gram15.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram15_run (by decide +kernel)

private def box11156_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram14_right.bind (run row11156Orientation.signs 14 0xa983a943a341a13093a8a398a09893649043a342a341a04190414031))).map Grid.toRows)
private def box11156_10_gram16_run0 : Option (Grid 12) := box11156_10_gram16_run0Rows.map Grid.ofRows
private theorem box11156_10_gram16_run0_eq : (box11156_10_gram14_right.bind (run row11156Orientation.signs 14 0xa983a943a341a13093a8a398a09893649043a342a341a04190414031)) = box11156_10_gram16_run0 := by decide +kernel

private theorem box11156_10_gram16_run : box11156_10_gram14_right.bind (run row11156Orientation.signs 14 0xa983a943a341a13093a8a398a09893649043a342a341a04190414031) = box11156_10_gram16_run0 :=
  box11156_10_gram16_run0_eq

def box11156_10_gram16 : Tree 12 := .close 14 0xa983a943a341a13093a8a398a09893649043a342a341a04190414031
private theorem box11156_10_gram16_checked : box11156_10_gram16.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram16_run (by decide +kernel)

def box11156_10_gram14 : Tree 12 := .split 3 0xa14293642163 3 4 (83846323066442) box11156_10_gram15 box11156_10_gram16
private theorem box11156_10_gram14_checked : box11156_10_gram14.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram14_run box11156_10_gram14_left_eq box11156_10_gram14_right_eq box11156_10_gram15_checked box11156_10_gram16_checked

private theorem box11156_10_gram17_run : box11156_10_gram13_right.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram13_right :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram13_right

private def box11156_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram13_right 0 0 3 4 (83846323066442) false).map Grid.toRows)
private def box11156_10_gram17_left : Option (Grid 12) := box11156_10_gram17_leftRows.map Grid.ofRows
private theorem box11156_10_gram17_left_eq : splitChild? row11156Orientation.signs box11156_10_gram13_right 0 0 3 4 (83846323066442) false = box11156_10_gram17_left := by decide +kernel

private def box11156_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram13_right 0 0 3 4 (83846323066442) true).map Grid.toRows)
private def box11156_10_gram17_right : Option (Grid 12) := box11156_10_gram17_rightRows.map Grid.ofRows
private theorem box11156_10_gram17_right_eq : splitChild? row11156Orientation.signs box11156_10_gram13_right 0 0 3 4 (83846323066442) true = box11156_10_gram17_right := by decide +kernel

private def box11156_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram17_left.bind (run row11156Orientation.signs 21 0xa394938484a38493a983a341a14093a8a398a0988043a3418490a340a140a09890439364a04190414031))).map Grid.toRows)
private def box11156_10_gram18_run0 : Option (Grid 12) := box11156_10_gram18_run0Rows.map Grid.ofRows
private theorem box11156_10_gram18_run0_eq : (box11156_10_gram17_left.bind (run row11156Orientation.signs 21 0xa394938484a38493a983a341a14093a8a398a0988043a3418490a340a140a09890439364a04190414031)) = box11156_10_gram18_run0 := by decide +kernel

private theorem box11156_10_gram18_run : box11156_10_gram17_left.bind (run row11156Orientation.signs 21 0xa394938484a38493a983a341a14093a8a398a0988043a3418490a340a140a09890439364a04190414031) = box11156_10_gram18_run0 :=
  box11156_10_gram18_run0_eq

def box11156_10_gram18 : Tree 12 := .close 21 0xa394938484a38493a983a341a14093a8a398a0988043a3418490a340a140a09890439364a04190414031
private theorem box11156_10_gram18_checked : box11156_10_gram18.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box11156_10_gram18_run (by decide +kernel)

private def box11156_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram17_right.bind (run row11156Orientation.signs 32 0x30a4a394a09493849084a96484a3a983a643a043804393629062a632a3418490324092644263a163a643a24390439062a6326032324093a8a398936492644263924360439362a3426032a34140313240))).map Grid.toRows)
private def box11156_10_gram19_run0 : Option (Grid 12) := box11156_10_gram19_run0Rows.map Grid.ofRows
private theorem box11156_10_gram19_run0_eq : (box11156_10_gram17_right.bind (run row11156Orientation.signs 32 0x30a4a394a09493849084a96484a3a983a643a043804393629062a632a3418490324092644263a163a643a24390439062a6326032324093a8a398936492644263924360439362a3426032a34140313240)) = box11156_10_gram19_run0 := by decide +kernel

private def box11156_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_gram19_run0.bind (run row11156Orientation.signs 8 0x30a4a394a09493849084a96484a3a983))).map Grid.toRows)
private def box11156_10_gram19_run32 : Option (Grid 12) := box11156_10_gram19_run32Rows.map Grid.ofRows
private theorem box11156_10_gram19_run32_eq : (box11156_10_gram19_run0.bind (run row11156Orientation.signs 8 0x30a4a394a09493849084a96484a3a983)) = box11156_10_gram19_run32 := by decide +kernel

private theorem box11156_10_gram19_run : box11156_10_gram17_right.bind (run row11156Orientation.signs 40 0x30a4a394a09493849084a96484a3a983a643a043804393629062a632a3418490324092644263a163a643a24390439062a6326032324093a8a398936492644263924360439362a3426032a34140313240) = box11156_10_gram19_run32 :=
  run_from_eq row11156Orientation.signs 32 8 0x30a4a394a09493849084a96484a3a983a643a043804393629062a632a3418490324092644263a163a643a24390439062a6326032324093a8a398936492644263924360439362a3426032a34140313240 box11156_10_gram19_run0_eq (box11156_10_gram19_run32_eq)

def box11156_10_gram19 : Tree 12 := .close 40 0x30a4a394a09493849084a96484a3a983a643a043804393629062a632a3418490324092644263a163a643a24390439062a6326032324093a8a398936492644263924360439362a3426032a34140313240
private theorem box11156_10_gram19_checked : box11156_10_gram19.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box11156_10_gram19_run (by decide +kernel)

def box11156_10_gram17 : Tree 12 := .split 0 0x0 3 4 (83846323066442) box11156_10_gram18 box11156_10_gram19
private theorem box11156_10_gram17_checked : box11156_10_gram17.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram17_run box11156_10_gram17_left_eq box11156_10_gram17_right_eq box11156_10_gram18_checked box11156_10_gram19_checked

def box11156_10_gram13 : Tree 12 := .split 3 0xa14232404031 3 6 (46627659488568) box11156_10_gram14 box11156_10_gram17
private theorem box11156_10_gram13_checked : box11156_10_gram13.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11156_10_gram13_run box11156_10_gram13_left_eq box11156_10_gram13_right_eq box11156_10_gram14_checked box11156_10_gram17_checked

def box11156_10_gram3 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11156_10_gram4 box11156_10_gram13
theorem box11156_10_gram3_checked : box11156_10_gram3.checkToFrom row11156Orientation.signs (fun _ => false) box11156_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11156_10_gram3_run box11156_10_gram3_left_eq box11156_10_gram3_right_eq box11156_10_gram4_checked box11156_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
