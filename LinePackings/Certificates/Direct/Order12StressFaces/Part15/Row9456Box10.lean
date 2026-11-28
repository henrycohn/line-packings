module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box9456_10_start : Option (Grid 12) := box9456_10_startRows.map Grid.ofRows
private theorem box9456_10_start_eq : (some (angleStart row9456Pattern row9456Cuts (207851678114774, 208221114021707))) = box9456_10_start := by decide +kernel

private def box9456_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_start.bind (run row9456Orientation.signs 4 0x9674908390425042))).map Grid.toRows)
private def box9456_10_gram0_run0 : Option (Grid 12) := box9456_10_gram0_run0Rows.map Grid.ofRows
private theorem box9456_10_gram0_run0_eq : (box9456_10_start.bind (run row9456Orientation.signs 4 0x9674908390425042)) = box9456_10_gram0_run0 := by decide +kernel

private theorem box9456_10_gram0_run : box9456_10_start.bind (run row9456Orientation.signs 4 0x9674908390425042) = box9456_10_gram0_run0 :=
  box9456_10_gram0_run0_eq

private def box9456_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram0_run0 0 0 5 6 (112640969563308) false).map Grid.toRows)
private def box9456_10_gram0_left : Option (Grid 12) := box9456_10_gram0_leftRows.map Grid.ofRows
private theorem box9456_10_gram0_left_eq : splitChild? row9456Orientation.signs box9456_10_gram0_run0 0 0 5 6 (112640969563308) false = box9456_10_gram0_left := by decide +kernel

private def box9456_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram0_run0 0 0 5 6 (112640969563308) true).map Grid.toRows)
private def box9456_10_gram0_right : Option (Grid 12) := box9456_10_gram0_rightRows.map Grid.ofRows
private theorem box9456_10_gram0_right_eq : splitChild? row9456Orientation.signs box9456_10_gram0_run0 0 0 5 6 (112640969563308) true = box9456_10_gram0_right := by decide +kernel

private def box9456_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram0_left.bind (run row9456Orientation.signs 18 0x4380214040314380431040314380431076b9403143804310403143804310403143804031))).map Grid.toRows)
private def box9456_10_gram1_run0 : Option (Grid 12) := box9456_10_gram1_run0Rows.map Grid.ofRows
private theorem box9456_10_gram1_run0_eq : (box9456_10_gram0_left.bind (run row9456Orientation.signs 18 0x4380214040314380431040314380431076b9403143804310403143804310403143804031)) = box9456_10_gram1_run0 := by decide +kernel

private theorem box9456_10_gram1_run : box9456_10_gram0_left.bind (run row9456Orientation.signs 18 0x4380214040314380431040314380431076b9403143804310403143804310403143804031) = box9456_10_gram1_run0 :=
  box9456_10_gram1_run0_eq

private def box9456_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram1_run0 0 0 6 9 (-117403943073857) false).map Grid.toRows)
private def box9456_10_gram1_left : Option (Grid 12) := box9456_10_gram1_leftRows.map Grid.ofRows
private theorem box9456_10_gram1_left_eq : splitChild? row9456Orientation.signs box9456_10_gram1_run0 0 0 6 9 (-117403943073857) false = box9456_10_gram1_left := by decide +kernel

private def box9456_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram1_run0 0 0 6 9 (-117403943073857) true).map Grid.toRows)
private def box9456_10_gram1_right : Option (Grid 12) := box9456_10_gram1_rightRows.map Grid.ofRows
private theorem box9456_10_gram1_right_eq : splitChild? row9456Orientation.signs box9456_10_gram1_run0 0 0 6 9 (-117403943073857) true = box9456_10_gram1_right := by decide +kernel

private def box9456_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7))).map Grid.toRows)
private def box9456_10_gram2_run0 : Option (Grid 12) := box9456_10_gram2_run0Rows.map Grid.ofRows
private theorem box9456_10_gram2_run0_eq : (box9456_10_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7)) = box9456_10_gram2_run0 := by decide +kernel

private theorem box9456_10_gram2_run : box9456_10_gram1_left.bind (run row9456Orientation.signs 5 0x97b676b996b776b996b7) = box9456_10_gram2_run0 :=
  box9456_10_gram2_run0_eq

def box9456_10_gram2 : Tree 12 := .close 5 0x97b676b996b776b996b7
private theorem box9456_10_gram2_checked : box9456_10_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_10_gram2_run (by decide +kernel)

private def box9456_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram1_right.bind (run row9456Orientation.signs 1 0x8143))).map Grid.toRows)
private def box9456_10_gram3_run0 : Option (Grid 12) := box9456_10_gram3_run0Rows.map Grid.ofRows
private theorem box9456_10_gram3_run0_eq : (box9456_10_gram1_right.bind (run row9456Orientation.signs 1 0x8143)) = box9456_10_gram3_run0 := by decide +kernel

private theorem box9456_10_gram3_run : box9456_10_gram1_right.bind (run row9456Orientation.signs 1 0x8143) = box9456_10_gram3_run0 :=
  box9456_10_gram3_run0_eq

private def box9456_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram3_run0 0 0 5 6 (69068469984203) false).map Grid.toRows)
private def box9456_10_gram3_left : Option (Grid 12) := box9456_10_gram3_leftRows.map Grid.ofRows
private theorem box9456_10_gram3_left_eq : splitChild? row9456Orientation.signs box9456_10_gram3_run0 0 0 5 6 (69068469984203) false = box9456_10_gram3_left := by decide +kernel

private def box9456_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram3_run0 0 0 5 6 (69068469984203) true).map Grid.toRows)
private def box9456_10_gram3_right : Option (Grid 12) := box9456_10_gram3_rightRows.map Grid.ofRows
private theorem box9456_10_gram3_right_eq : splitChild? row9456Orientation.signs box9456_10_gram3_run0 0 0 5 6 (69068469984203) true = box9456_10_gram3_right := by decide +kernel

private def box9456_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram3_left.bind (run row9456Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box9456_10_gram4_run0 : Option (Grid 12) := box9456_10_gram4_run0Rows.map Grid.ofRows
private theorem box9456_10_gram4_run0_eq : (box9456_10_gram3_left.bind (run row9456Orientation.signs 3 0xa26565a2a265)) = box9456_10_gram4_run0 := by decide +kernel

private theorem box9456_10_gram4_run : box9456_10_gram3_left.bind (run row9456Orientation.signs 3 0xa26565a2a265) = box9456_10_gram4_run0 :=
  box9456_10_gram4_run0_eq

def box9456_10_gram4 : Tree 12 := .close 3 0xa26565a2a265
private theorem box9456_10_gram4_checked : box9456_10_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box9456_10_gram4_run (by decide +kernel)

private def box9456_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265))).map Grid.toRows)
private def box9456_10_gram5_run0 : Option (Grid 12) := box9456_10_gram5_run0Rows.map Grid.ofRows
private theorem box9456_10_gram5_run0_eq : (box9456_10_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265)) = box9456_10_gram5_run0 := by decide +kernel

private theorem box9456_10_gram5_run : box9456_10_gram3_right.bind (run row9456Orientation.signs 2 0x92a5a265) = box9456_10_gram5_run0 :=
  box9456_10_gram5_run0_eq

private def box9456_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram5_run0 0 0 6 9 (-85979693467454) false).map Grid.toRows)
private def box9456_10_gram5_left : Option (Grid 12) := box9456_10_gram5_leftRows.map Grid.ofRows
private theorem box9456_10_gram5_left_eq : splitChild? row9456Orientation.signs box9456_10_gram5_run0 0 0 6 9 (-85979693467454) false = box9456_10_gram5_left := by decide +kernel

private def box9456_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram5_run0 0 0 6 9 (-85979693467454) true).map Grid.toRows)
private def box9456_10_gram5_right : Option (Grid 12) := box9456_10_gram5_rightRows.map Grid.ofRows
private theorem box9456_10_gram5_right_eq : splitChild? row9456Orientation.signs box9456_10_gram5_run0 0 0 6 9 (-85979693467454) true = box9456_10_gram5_right := by decide +kernel

private def box9456_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram5_left.bind (run row9456Orientation.signs 2 0x938776b9))).map Grid.toRows)
private def box9456_10_gram6_run0 : Option (Grid 12) := box9456_10_gram6_run0Rows.map Grid.ofRows
private theorem box9456_10_gram6_run0_eq : (box9456_10_gram5_left.bind (run row9456Orientation.signs 2 0x938776b9)) = box9456_10_gram6_run0 := by decide +kernel

private theorem box9456_10_gram6_run : box9456_10_gram5_left.bind (run row9456Orientation.signs 2 0x938776b9) = box9456_10_gram6_run0 :=
  box9456_10_gram6_run0_eq

private def box9456_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram6_run0 0 0 5 6 (90854719773755) false).map Grid.toRows)
private def box9456_10_gram6_left : Option (Grid 12) := box9456_10_gram6_leftRows.map Grid.ofRows
private theorem box9456_10_gram6_left_eq : splitChild? row9456Orientation.signs box9456_10_gram6_run0 0 0 5 6 (90854719773755) false = box9456_10_gram6_left := by decide +kernel

private def box9456_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram6_run0 0 0 5 6 (90854719773755) true).map Grid.toRows)
private def box9456_10_gram6_right : Option (Grid 12) := box9456_10_gram6_rightRows.map Grid.ofRows
private theorem box9456_10_gram6_right_eq : splitChild? row9456Orientation.signs box9456_10_gram6_run0 0 0 5 6 (90854719773755) true = box9456_10_gram6_right := by decide +kernel

private def box9456_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram6_left.bind (run row9456Orientation.signs 9 0x81768793938782a687648671b2a5a2658793))).map Grid.toRows)
private def box9456_10_gram7_run0 : Option (Grid 12) := box9456_10_gram7_run0Rows.map Grid.ofRows
private theorem box9456_10_gram7_run0_eq : (box9456_10_gram6_left.bind (run row9456Orientation.signs 9 0x81768793938782a687648671b2a5a2658793)) = box9456_10_gram7_run0 := by decide +kernel

private theorem box9456_10_gram7_run : box9456_10_gram6_left.bind (run row9456Orientation.signs 9 0x81768793938782a687648671b2a5a2658793) = box9456_10_gram7_run0 :=
  box9456_10_gram7_run0_eq

private def box9456_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram7_run0 0 0 6 9 (-101691818270656) false).map Grid.toRows)
private def box9456_10_gram7_left : Option (Grid 12) := box9456_10_gram7_leftRows.map Grid.ofRows
private theorem box9456_10_gram7_left_eq : splitChild? row9456Orientation.signs box9456_10_gram7_run0 0 0 6 9 (-101691818270656) false = box9456_10_gram7_left := by decide +kernel

private def box9456_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram7_run0 0 0 6 9 (-101691818270656) true).map Grid.toRows)
private def box9456_10_gram7_right : Option (Grid 12) := box9456_10_gram7_rightRows.map Grid.ofRows
private theorem box9456_10_gram7_right_eq : splitChild? row9456Orientation.signs box9456_10_gram7_run0 0 0 6 9 (-101691818270656) true = box9456_10_gram7_right := by decide +kernel

private def box9456_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram7_left.bind (run row9456Orientation.signs 29 0x218782a6728686748174876487937183867172612130321076b996b7938782a67296817621848174617487648671824176b974b942b6b496b296))).map Grid.toRows)
private def box9456_10_gram8_run0 : Option (Grid 12) := box9456_10_gram8_run0Rows.map Grid.ofRows
private theorem box9456_10_gram8_run0_eq : (box9456_10_gram7_left.bind (run row9456Orientation.signs 29 0x218782a6728686748174876487937183867172612130321076b996b7938782a67296817621848174617487648671824176b974b942b6b496b296)) = box9456_10_gram8_run0 := by decide +kernel

private theorem box9456_10_gram8_run : box9456_10_gram7_left.bind (run row9456Orientation.signs 29 0x218782a6728686748174876487937183867172612130321076b996b7938782a67296817621848174617487648671824176b974b942b6b496b296) = box9456_10_gram8_run0 :=
  box9456_10_gram8_run0_eq

def box9456_10_gram8 : Tree 12 := .close 29 0x218782a6728686748174876487937183867172612130321076b996b7938782a67296817621848174617487648671824176b974b942b6b496b296
private theorem box9456_10_gram8_checked : box9456_10_gram8.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box9456_10_gram8_run (by decide +kernel)

private def box9456_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram7_right.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a693769285218486748793867382312130321085ba63b9b3986398b897b397938782a686942184b8648764987386718271632072b682a672968176b2a560848764867176b974b9b596b496))).map Grid.toRows)
private def box9456_10_gram9_run0 : Option (Grid 12) := box9456_10_gram9_run0Rows.map Grid.ofRows
private theorem box9456_10_gram9_run0_eq : (box9456_10_gram7_right.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a693769285218486748793867382312130321085ba63b9b3986398b897b397938782a686942184b8648764987386718271632072b682a672968176b2a560848764867176b974b9b596b496)) = box9456_10_gram9_run0 := by decide +kernel

private def box9456_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram9_run0.bind (run row9456Orientation.signs 10 0x3120329893b7b39782a693769285218486748793))).map Grid.toRows)
private def box9456_10_gram9_run32 : Option (Grid 12) := box9456_10_gram9_run32Rows.map Grid.ofRows
private theorem box9456_10_gram9_run32_eq : (box9456_10_gram9_run0.bind (run row9456Orientation.signs 10 0x3120329893b7b39782a693769285218486748793)) = box9456_10_gram9_run32 := by decide +kernel

private theorem box9456_10_gram9_run : box9456_10_gram7_right.bind (run row9456Orientation.signs 42 0x3120329893b7b39782a693769285218486748793867382312130321085ba63b9b3986398b897b397938782a686942184b8648764987386718271632072b682a672968176b2a560848764867176b974b9b596b496) = box9456_10_gram9_run32 :=
  run_from_eq row9456Orientation.signs 32 10 0x3120329893b7b39782a693769285218486748793867382312130321085ba63b9b3986398b897b397938782a686942184b8648764987386718271632072b682a672968176b2a560848764867176b974b9b596b496 box9456_10_gram9_run0_eq (box9456_10_gram9_run32_eq)

def box9456_10_gram9 : Tree 12 := .close 42 0x3120329893b7b39782a693769285218486748793867382312130321085ba63b9b3986398b897b397938782a686942184b8648764987386718271632072b682a672968176b2a560848764867176b974b9b596b496
private theorem box9456_10_gram9_checked : box9456_10_gram9.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box9456_10_gram9_run (by decide +kernel)

def box9456_10_gram7 : Tree 12 := .split 9 0x81768793938782a687648671b2a5a2658793 6 9 (-101691818270656) box9456_10_gram8 box9456_10_gram9
private theorem box9456_10_gram7_checked : box9456_10_gram7.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box9456_10_gram7_run box9456_10_gram7_left_eq box9456_10_gram7_right_eq box9456_10_gram8_checked box9456_10_gram9_checked

private def box9456_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram6_right.bind (run row9456Orientation.signs 9 0x81768793938782a687648671b2a5a2658793))).map Grid.toRows)
private def box9456_10_gram10_run0 : Option (Grid 12) := box9456_10_gram10_run0Rows.map Grid.ofRows
private theorem box9456_10_gram10_run0_eq : (box9456_10_gram6_right.bind (run row9456Orientation.signs 9 0x81768793938782a687648671b2a5a2658793)) = box9456_10_gram10_run0 := by decide +kernel

private theorem box9456_10_gram10_run : box9456_10_gram6_right.bind (run row9456Orientation.signs 9 0x81768793938782a687648671b2a5a2658793) = box9456_10_gram10_run0 :=
  box9456_10_gram10_run0_eq

private def box9456_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram10_run0 0 0 6 9 (-101691818270656) false).map Grid.toRows)
private def box9456_10_gram10_left : Option (Grid 12) := box9456_10_gram10_leftRows.map Grid.ofRows
private theorem box9456_10_gram10_left_eq : splitChild? row9456Orientation.signs box9456_10_gram10_run0 0 0 6 9 (-101691818270656) false = box9456_10_gram10_left := by decide +kernel

private def box9456_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram10_run0 0 0 6 9 (-101691818270656) true).map Grid.toRows)
private def box9456_10_gram10_right : Option (Grid 12) := box9456_10_gram10_rightRows.map Grid.ofRows
private theorem box9456_10_gram10_right_eq : splitChild? row9456Orientation.signs box9456_10_gram10_run0 0 0 6 9 (-101691818270656) true = box9456_10_gram10_right := by decide +kernel

private def box9456_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram10_left.bind (run row9456Orientation.signs 21 0x8174879371838132823121303210938782a681762184817487648671829076b974b942b6b496b2969265))).map Grid.toRows)
private def box9456_10_gram11_run0 : Option (Grid 12) := box9456_10_gram11_run0Rows.map Grid.ofRows
private theorem box9456_10_gram11_run0_eq : (box9456_10_gram10_left.bind (run row9456Orientation.signs 21 0x8174879371838132823121303210938782a681762184817487648671829076b974b942b6b496b2969265)) = box9456_10_gram11_run0 := by decide +kernel

private theorem box9456_10_gram11_run : box9456_10_gram10_left.bind (run row9456Orientation.signs 21 0x8174879371838132823121303210938782a681762184817487648671829076b974b942b6b496b2969265) = box9456_10_gram11_run0 :=
  box9456_10_gram11_run0_eq

def box9456_10_gram11 : Tree 12 := .close 21 0x8174879371838132823121303210938782a681762184817487648671829076b974b942b6b496b2969265
private theorem box9456_10_gram11_checked : box9456_10_gram11.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box9456_10_gram11_run (by decide +kernel)

private def box9456_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram10_right.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a69376928582652184867487939873867385ba63b9b3986398b897b397938782a681768694b864876487939873867163209387817660848764867176b974b9b49681969176))).map Grid.toRows)
private def box9456_10_gram12_run0 : Option (Grid 12) := box9456_10_gram12_run0Rows.map Grid.ofRows
private theorem box9456_10_gram12_run0_eq : (box9456_10_gram10_right.bind (run row9456Orientation.signs 32 0x3120329893b7b39782a69376928582652184867487939873867385ba63b9b3986398b897b397938782a681768694b864876487939873867163209387817660848764867176b974b9b49681969176)) = box9456_10_gram12_run0 := by decide +kernel

private def box9456_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram12_run0.bind (run row9456Orientation.signs 7 0x3120329893b7b39782a693769285))).map Grid.toRows)
private def box9456_10_gram12_run32 : Option (Grid 12) := box9456_10_gram12_run32Rows.map Grid.ofRows
private theorem box9456_10_gram12_run32_eq : (box9456_10_gram12_run0.bind (run row9456Orientation.signs 7 0x3120329893b7b39782a693769285)) = box9456_10_gram12_run32 := by decide +kernel

private theorem box9456_10_gram12_run : box9456_10_gram10_right.bind (run row9456Orientation.signs 39 0x3120329893b7b39782a69376928582652184867487939873867385ba63b9b3986398b897b397938782a681768694b864876487939873867163209387817660848764867176b974b9b49681969176) = box9456_10_gram12_run32 :=
  run_from_eq row9456Orientation.signs 32 7 0x3120329893b7b39782a69376928582652184867487939873867385ba63b9b3986398b897b397938782a681768694b864876487939873867163209387817660848764867176b974b9b49681969176 box9456_10_gram12_run0_eq (box9456_10_gram12_run32_eq)

def box9456_10_gram12 : Tree 12 := .close 39 0x3120329893b7b39782a69376928582652184867487939873867385ba63b9b3986398b897b397938782a681768694b864876487939873867163209387817660848764867176b974b9b49681969176
private theorem box9456_10_gram12_checked : box9456_10_gram12.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box9456_10_gram12_run (by decide +kernel)

def box9456_10_gram10 : Tree 12 := .split 9 0x81768793938782a687648671b2a5a2658793 6 9 (-101691818270656) box9456_10_gram11 box9456_10_gram12
private theorem box9456_10_gram10_checked : box9456_10_gram10.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box9456_10_gram10_run box9456_10_gram10_left_eq box9456_10_gram10_right_eq box9456_10_gram11_checked box9456_10_gram12_checked

def box9456_10_gram6 : Tree 12 := .split 2 0x938776b9 5 6 (90854719773755) box9456_10_gram7 box9456_10_gram10
private theorem box9456_10_gram6_checked : box9456_10_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box9456_10_gram6_run box9456_10_gram6_left_eq box9456_10_gram6_right_eq box9456_10_gram7_checked box9456_10_gram10_checked

private def box9456_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram5_right.bind (run row9456Orientation.signs 32 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b864876487938231321076b974b9938782a6b496819686942184967491748793987374b99387b49681969674917487649041632074b9609885a682a6b4968694769463949164))).map Grid.toRows)
private def box9456_10_gram13_run0 : Option (Grid 12) := box9456_10_gram13_run0Rows.map Grid.ofRows
private theorem box9456_10_gram13_run0_eq : (box9456_10_gram5_right.bind (run row9456Orientation.signs 32 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b864876487938231321076b974b9938782a6b496819686942184967491748793987374b99387b49681969674917487649041632074b9609885a682a6b4968694769463949164)) = box9456_10_gram13_run0 := by decide +kernel

private def box9456_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram13_run0.bind (run row9456Orientation.signs 32 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b86487648793))).map Grid.toRows)
private def box9456_10_gram13_run32 : Option (Grid 12) := box9456_10_gram13_run32Rows.map Grid.ofRows
private theorem box9456_10_gram13_run32_eq : (box9456_10_gram13_run0.bind (run row9456Orientation.signs 32 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b86487648793)) = box9456_10_gram13_run32 := by decide +kernel

private def box9456_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram13_run32.bind (run row9456Orientation.signs 32 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130))).map Grid.toRows)
private def box9456_10_gram13_run64 : Option (Grid 12) := box9456_10_gram13_run64Rows.map Grid.ofRows
private theorem box9456_10_gram13_run64_eq : (box9456_10_gram13_run32.bind (run row9456Orientation.signs 32 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130)) = box9456_10_gram13_run64 := by decide +kernel

private def box9456_10_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram13_run64.bind (run row9456Orientation.signs 20 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085ba))).map Grid.toRows)
private def box9456_10_gram13_run96 : Option (Grid 12) := box9456_10_gram13_run96Rows.map Grid.ofRows
private theorem box9456_10_gram13_run96_eq : (box9456_10_gram13_run64.bind (run row9456Orientation.signs 20 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085ba)) = box9456_10_gram13_run96 := by decide +kernel

private theorem box9456_10_gram13_run : box9456_10_gram5_right.bind (run row9456Orientation.signs 116 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b864876487938231321076b974b9938782a6b496819686942184967491748793987374b99387b49681969674917487649041632074b9609885a682a6b4968694769463949164) = box9456_10_gram13_run96 :=
  run_from_eq row9456Orientation.signs 32 84 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b864876487938231321076b974b9938782a6b496819686942184967491748793987374b99387b49681969674917487649041632074b9609885a682a6b4968694769463949164 box9456_10_gram13_run0_eq (run_from_eq row9456Orientation.signs 32 52 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b86487648793 box9456_10_gram13_run32_eq (run_from_eq row9456Orientation.signs 32 20 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130 box9456_10_gram13_run64_eq (box9456_10_gram13_run96_eq)))

def box9456_10_gram13 : Tree 12 := .close 116 0x3210329882a621a69376a295928563749263a1b263924382b261823163218590a9802130321085baa1b893b7b3979376b276907692859085b19460942184637491746174b893a18371837043438290825082a362a062804281327032603272618231403172302130321085ba63b9b3986098b897b397938782a6928590858694218487937183708398737263814343825082506282312130321085ba639893872184b864876487938231321076b974b9938782a6b496819686942184967491748793987374b99387b49681969674917487649041632074b9609885a682a6b4968694769463949164
private theorem box9456_10_gram13_checked : box9456_10_gram13.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box9456_10_gram13_run (by decide +kernel)

def box9456_10_gram5 : Tree 12 := .split 2 0x92a5a265 6 9 (-85979693467454) box9456_10_gram6 box9456_10_gram13
private theorem box9456_10_gram5_checked : box9456_10_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box9456_10_gram5_run box9456_10_gram5_left_eq box9456_10_gram5_right_eq box9456_10_gram6_checked box9456_10_gram13_checked

def box9456_10_gram3 : Tree 12 := .split 1 0x8143 5 6 (69068469984203) box9456_10_gram4 box9456_10_gram5
private theorem box9456_10_gram3_checked : box9456_10_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box9456_10_gram3_run box9456_10_gram3_left_eq box9456_10_gram3_right_eq box9456_10_gram4_checked box9456_10_gram5_checked

def box9456_10_gram1 : Tree 12 := .split 18 0x4380214040314380431040314380431076b9403143804310403143804310403143804031 6 9 (-117403943073857) box9456_10_gram2 box9456_10_gram3
private theorem box9456_10_gram1_checked : box9456_10_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_10_gram1_run box9456_10_gram1_left_eq box9456_10_gram1_right_eq box9456_10_gram2_checked box9456_10_gram3_checked

private def box9456_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram0_right.bind (run row9456Orientation.signs 17 0x40314380214043108241403143804310403143802140431040314380431040314380))).map Grid.toRows)
private def box9456_10_gram14_run0 : Option (Grid 12) := box9456_10_gram14_run0Rows.map Grid.ofRows
private theorem box9456_10_gram14_run0_eq : (box9456_10_gram0_right.bind (run row9456Orientation.signs 17 0x40314380214043108241403143804310403143802140431040314380431040314380)) = box9456_10_gram14_run0 := by decide +kernel

private theorem box9456_10_gram14_run : box9456_10_gram0_right.bind (run row9456Orientation.signs 17 0x40314380214043108241403143804310403143802140431040314380431040314380) = box9456_10_gram14_run0 :=
  box9456_10_gram14_run0_eq

private def box9456_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram14_run0 0 0 6 9 (-107584737339314) false).map Grid.toRows)
private def box9456_10_gram14_left : Option (Grid 12) := box9456_10_gram14_leftRows.map Grid.ofRows
private theorem box9456_10_gram14_left_eq : splitChild? row9456Orientation.signs box9456_10_gram14_run0 0 0 6 9 (-107584737339314) false = box9456_10_gram14_left := by decide +kernel

private def box9456_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram14_run0 0 0 6 9 (-107584737339314) true).map Grid.toRows)
private def box9456_10_gram14_right : Option (Grid 12) := box9456_10_gram14_rightRows.map Grid.ofRows
private theorem box9456_10_gram14_right_eq : splitChild? row9456Orientation.signs box9456_10_gram14_run0 0 0 6 9 (-107584737339314) true = box9456_10_gram14_right := by decide +kernel

private def box9456_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram14_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_10_gram15_run0 : Option (Grid 12) := box9456_10_gram15_run0Rows.map Grid.ofRows
private theorem box9456_10_gram15_run0_eq : (box9456_10_gram14_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_10_gram15_run0 := by decide +kernel

private theorem box9456_10_gram15_run : box9456_10_gram14_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_10_gram15_run0 :=
  box9456_10_gram15_run0_eq

def box9456_10_gram15 : Tree 12 := .close 1 0x9065
private theorem box9456_10_gram15_checked : box9456_10_gram15.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box9456_10_gram15_run (by decide +kernel)

private def box9456_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram14_right.bind (run row9456Orientation.signs 11 0x967491748793605274b965979387b49676b940314310))).map Grid.toRows)
private def box9456_10_gram16_run0 : Option (Grid 12) := box9456_10_gram16_run0Rows.map Grid.ofRows
private theorem box9456_10_gram16_run0_eq : (box9456_10_gram14_right.bind (run row9456Orientation.signs 11 0x967491748793605274b965979387b49676b940314310)) = box9456_10_gram16_run0 := by decide +kernel

private theorem box9456_10_gram16_run : box9456_10_gram14_right.bind (run row9456Orientation.signs 11 0x967491748793605274b965979387b49676b940314310) = box9456_10_gram16_run0 :=
  box9456_10_gram16_run0_eq

private def box9456_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram16_run0 0 0 5 6 (148024984783081) false).map Grid.toRows)
private def box9456_10_gram16_left : Option (Grid 12) := box9456_10_gram16_leftRows.map Grid.ofRows
private theorem box9456_10_gram16_left_eq : splitChild? row9456Orientation.signs box9456_10_gram16_run0 0 0 5 6 (148024984783081) false = box9456_10_gram16_left := by decide +kernel

private def box9456_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram16_run0 0 0 5 6 (148024984783081) true).map Grid.toRows)
private def box9456_10_gram16_right : Option (Grid 12) := box9456_10_gram16_rightRows.map Grid.ofRows
private theorem box9456_10_gram16_right_eq : splitChild? row9456Orientation.signs box9456_10_gram16_run0 0 0 5 6 (148024984783081) true = box9456_10_gram16_right := by decide +kernel

private def box9456_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram16_left.bind (run row9456Orientation.signs 1 0xa265))).map Grid.toRows)
private def box9456_10_gram17_run0 : Option (Grid 12) := box9456_10_gram17_run0Rows.map Grid.ofRows
private theorem box9456_10_gram17_run0_eq : (box9456_10_gram16_left.bind (run row9456Orientation.signs 1 0xa265)) = box9456_10_gram17_run0 := by decide +kernel

private theorem box9456_10_gram17_run : box9456_10_gram16_left.bind (run row9456Orientation.signs 1 0xa265) = box9456_10_gram17_run0 :=
  box9456_10_gram17_run0_eq

private def box9456_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram17_run0 0 0 6 9 (-81761788580909) false).map Grid.toRows)
private def box9456_10_gram17_left : Option (Grid 12) := box9456_10_gram17_leftRows.map Grid.ofRows
private theorem box9456_10_gram17_left_eq : splitChild? row9456Orientation.signs box9456_10_gram17_run0 0 0 6 9 (-81761788580909) false = box9456_10_gram17_left := by decide +kernel

private def box9456_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_10_gram17_run0 0 0 6 9 (-81761788580909) true).map Grid.toRows)
private def box9456_10_gram17_right : Option (Grid 12) := box9456_10_gram17_rightRows.map Grid.ofRows
private theorem box9456_10_gram17_right_eq : splitChild? row9456Orientation.signs box9456_10_gram17_run0 0 0 6 9 (-81761788580909) true = box9456_10_gram17_right := by decide +kernel

private def box9456_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram17_left.bind (run row9456Orientation.signs 32 0x508686a5506260525042869054808540609885a686a598739082506286908540609885a682a687649082506290418690609882a691769082867176b982a65496819692658690))).map Grid.toRows)
private def box9456_10_gram18_run0 : Option (Grid 12) := box9456_10_gram18_run0Rows.map Grid.ofRows
private theorem box9456_10_gram18_run0_eq : (box9456_10_gram17_left.bind (run row9456Orientation.signs 32 0x508686a5506260525042869054808540609885a686a598739082506286908540609885a682a687649082506290418690609882a691769082867176b982a65496819692658690)) = box9456_10_gram18_run0 := by decide +kernel

private def box9456_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram18_run0.bind (run row9456Orientation.signs 3 0x508686a55062))).map Grid.toRows)
private def box9456_10_gram18_run32 : Option (Grid 12) := box9456_10_gram18_run32Rows.map Grid.ofRows
private theorem box9456_10_gram18_run32_eq : (box9456_10_gram18_run0.bind (run row9456Orientation.signs 3 0x508686a55062)) = box9456_10_gram18_run32 := by decide +kernel

private theorem box9456_10_gram18_run : box9456_10_gram17_left.bind (run row9456Orientation.signs 35 0x508686a5506260525042869054808540609885a686a598739082506286908540609885a682a687649082506290418690609882a691769082867176b982a65496819692658690) = box9456_10_gram18_run32 :=
  run_from_eq row9456Orientation.signs 32 3 0x508686a5506260525042869054808540609885a686a598739082506286908540609885a682a687649082506290418690609882a691769082867176b982a65496819692658690 box9456_10_gram18_run0_eq (box9456_10_gram18_run32_eq)

def box9456_10_gram18 : Tree 12 := .close 35 0x508686a5506260525042869054808540609885a686a598739082506286908540609885a682a687649082506290418690609882a691769082867176b982a65496819692658690
private theorem box9456_10_gram18_checked : box9456_10_gram18.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box9456_10_gram18_run (by decide +kernel)

private def box9456_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram17_right.bind (run row9456Orientation.signs 32 0x7063704343824082605250424031639082905480438092406320321085ba609882a6809670964295908586942184b864825498736052504254809280854085ba9387b4965496819696749174b86487645062904174b9609885a682a6b496869476949164))).map Grid.toRows)
private def box9456_10_gram19_run0 : Option (Grid 12) := box9456_10_gram19_run0Rows.map Grid.ofRows
private theorem box9456_10_gram19_run0_eq : (box9456_10_gram17_right.bind (run row9456Orientation.signs 32 0x7063704343824082605250424031639082905480438092406320321085ba609882a6809670964295908586942184b864825498736052504254809280854085ba9387b4965496819696749174b86487645062904174b9609885a682a6b496869476949164)) = box9456_10_gram19_run0 := by decide +kernel

private def box9456_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram19_run0.bind (run row9456Orientation.signs 18 0x7063704343824082605250424031639082905480438092406320321085ba609882a68096))).map Grid.toRows)
private def box9456_10_gram19_run32 : Option (Grid 12) := box9456_10_gram19_run32Rows.map Grid.ofRows
private theorem box9456_10_gram19_run32_eq : (box9456_10_gram19_run0.bind (run row9456Orientation.signs 18 0x7063704343824082605250424031639082905480438092406320321085ba609882a68096)) = box9456_10_gram19_run32 := by decide +kernel

private theorem box9456_10_gram19_run : box9456_10_gram17_right.bind (run row9456Orientation.signs 50 0x7063704343824082605250424031639082905480438092406320321085ba609882a6809670964295908586942184b864825498736052504254809280854085ba9387b4965496819696749174b86487645062904174b9609885a682a6b496869476949164) = box9456_10_gram19_run32 :=
  run_from_eq row9456Orientation.signs 32 18 0x7063704343824082605250424031639082905480438092406320321085ba609882a6809670964295908586942184b864825498736052504254809280854085ba9387b4965496819696749174b86487645062904174b9609885a682a6b496869476949164 box9456_10_gram19_run0_eq (box9456_10_gram19_run32_eq)

def box9456_10_gram19 : Tree 12 := .close 50 0x7063704343824082605250424031639082905480438092406320321085ba609882a6809670964295908586942184b864825498736052504254809280854085ba9387b4965496819696749174b86487645062904174b9609885a682a6b496869476949164
private theorem box9456_10_gram19_checked : box9456_10_gram19.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box9456_10_gram19_run (by decide +kernel)

def box9456_10_gram17 : Tree 12 := .split 1 0xa265 6 9 (-81761788580909) box9456_10_gram18 box9456_10_gram19
private theorem box9456_10_gram17_checked : box9456_10_gram17.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box9456_10_gram17_run box9456_10_gram17_left_eq box9456_10_gram17_right_eq box9456_10_gram18_checked box9456_10_gram19_checked

private def box9456_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_10_gram16_right.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_10_gram20_run0 : Option (Grid 12) := box9456_10_gram20_run0Rows.map Grid.ofRows
private theorem box9456_10_gram20_run0_eq : (box9456_10_gram16_right.bind (run row9456Orientation.signs 1 0x9065)) = box9456_10_gram20_run0 := by decide +kernel

private theorem box9456_10_gram20_run : box9456_10_gram16_right.bind (run row9456Orientation.signs 1 0x9065) = box9456_10_gram20_run0 :=
  box9456_10_gram20_run0_eq

def box9456_10_gram20 : Tree 12 := .close 1 0x9065
private theorem box9456_10_gram20_checked : box9456_10_gram20.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box9456_10_gram20_run (by decide +kernel)

def box9456_10_gram16 : Tree 12 := .split 11 0x967491748793605274b965979387b49676b940314310 5 6 (148024984783081) box9456_10_gram17 box9456_10_gram20
private theorem box9456_10_gram16_checked : box9456_10_gram16.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box9456_10_gram16_run box9456_10_gram16_left_eq box9456_10_gram16_right_eq box9456_10_gram17_checked box9456_10_gram20_checked

def box9456_10_gram14 : Tree 12 := .split 17 0x40314380214043108241403143804310403143802140431040314380431040314380 6 9 (-107584737339314) box9456_10_gram15 box9456_10_gram16
private theorem box9456_10_gram14_checked : box9456_10_gram14.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_10_gram14_run box9456_10_gram14_left_eq box9456_10_gram14_right_eq box9456_10_gram15_checked box9456_10_gram16_checked

def box9456_10_gram0 : Tree 12 := .split 4 0x9674908390425042 5 6 (112640969563308) box9456_10_gram1 box9456_10_gram14
private theorem box9456_10_gram0_checked : box9456_10_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_10_start = true :=
  Tree.checkToFrom_split_eq box9456_10_gram0_run box9456_10_gram0_left_eq box9456_10_gram0_right_eq box9456_10_gram1_checked box9456_10_gram14_checked

def box9456_10 : CoherenceTree 12 := .box box9456_10_gram0

theorem box9456_10_checked : box9456_10.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box9456_10_gram0)
    box9456_10_start_eq box9456_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
