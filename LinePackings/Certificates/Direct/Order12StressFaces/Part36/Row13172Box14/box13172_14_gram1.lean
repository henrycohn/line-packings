module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13172_14_gram1_run : box13172_14_gram0_left.bind (run row13172Orientation.signs 0 0x0) = box13172_14_gram0_left :=
  run_from_zero row13172Orientation.signs 0 box13172_14_gram0_left

private def box13172_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram0_left 0 0 3 4 (73441001821748) false).map Grid.toRows)
private def box13172_14_gram1_left : Option (Grid 12) := box13172_14_gram1_leftRows.map Grid.ofRows
private theorem box13172_14_gram1_left_eq : splitChild? row13172Orientation.signs box13172_14_gram0_left 0 0 3 4 (73441001821748) false = box13172_14_gram1_left := by decide +kernel

private def box13172_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram0_left 0 0 3 4 (73441001821748) true).map Grid.toRows)
private def box13172_14_gram1_right : Option (Grid 12) := box13172_14_gram1_rightRows.map Grid.ofRows
private theorem box13172_14_gram1_right_eq : splitChild? row13172Orientation.signs box13172_14_gram0_left 0 0 3 4 (73441001821748) true = box13172_14_gram1_right := by decide +kernel

private def box13172_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram1_left.bind (run row13172Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13172_14_gram2_run0 : Option (Grid 12) := box13172_14_gram2_run0Rows.map Grid.ofRows
private theorem box13172_14_gram2_run0_eq : (box13172_14_gram1_left.bind (run row13172Orientation.signs 1 0x4031)) = box13172_14_gram2_run0 := by decide +kernel

private theorem box13172_14_gram2_run : box13172_14_gram1_left.bind (run row13172Orientation.signs 1 0x4031) = box13172_14_gram2_run0 :=
  box13172_14_gram2_run0_eq

private def box13172_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram2_run0 0 0 3 10 (-168705113995124) false).map Grid.toRows)
private def box13172_14_gram2_left : Option (Grid 12) := box13172_14_gram2_leftRows.map Grid.ofRows
private theorem box13172_14_gram2_left_eq : splitChild? row13172Orientation.signs box13172_14_gram2_run0 0 0 3 10 (-168705113995124) false = box13172_14_gram2_left := by decide +kernel

private def box13172_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram2_run0 0 0 3 10 (-168705113995124) true).map Grid.toRows)
private def box13172_14_gram2_right : Option (Grid 12) := box13172_14_gram2_rightRows.map Grid.ofRows
private theorem box13172_14_gram2_right_eq : splitChild? row13172Orientation.signs box13172_14_gram2_run0 0 0 3 10 (-168705113995124) true = box13172_14_gram2_right := by decide +kernel

private def box13172_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram2_left.bind (run row13172Orientation.signs 1 0xa031))).map Grid.toRows)
private def box13172_14_gram3_run0 : Option (Grid 12) := box13172_14_gram3_run0Rows.map Grid.ofRows
private theorem box13172_14_gram3_run0_eq : (box13172_14_gram2_left.bind (run row13172Orientation.signs 1 0xa031)) = box13172_14_gram3_run0 := by decide +kernel

private theorem box13172_14_gram3_run : box13172_14_gram2_left.bind (run row13172Orientation.signs 1 0xa031) = box13172_14_gram3_run0 :=
  box13172_14_gram3_run0_eq

def box13172_14_gram3 : Tree 12 := .close 1 0xa031
private theorem box13172_14_gram3_checked : box13172_14_gram3.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram3_run (by decide +kernel)

private def box13172_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram2_right.bind (run row13172Orientation.signs 30 0x86b986b3b3a7b7838753b38553745483b3a853745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031))).map Grid.toRows)
private def box13172_14_gram4_run0 : Option (Grid 12) := box13172_14_gram4_run0Rows.map Grid.ofRows
private theorem box13172_14_gram4_run0_eq : (box13172_14_gram2_right.bind (run row13172Orientation.signs 30 0x86b986b3b3a7b7838753b38553745483b3a853745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031)) = box13172_14_gram4_run0 := by decide +kernel

private theorem box13172_14_gram4_run : box13172_14_gram2_right.bind (run row13172Orientation.signs 30 0x86b986b3b3a7b7838753b38553745483b3a853745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031) = box13172_14_gram4_run0 :=
  box13172_14_gram4_run0_eq

private def box13172_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram4_run0 0 0 3 4 (51109682040229) false).map Grid.toRows)
private def box13172_14_gram4_left : Option (Grid 12) := box13172_14_gram4_leftRows.map Grid.ofRows
private theorem box13172_14_gram4_left_eq : splitChild? row13172Orientation.signs box13172_14_gram4_run0 0 0 3 4 (51109682040229) false = box13172_14_gram4_left := by decide +kernel

private def box13172_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram4_run0 0 0 3 4 (51109682040229) true).map Grid.toRows)
private def box13172_14_gram4_right : Option (Grid 12) := box13172_14_gram4_rightRows.map Grid.ofRows
private theorem box13172_14_gram4_right_eq : splitChild? row13172Orientation.signs box13172_14_gram4_run0 0 0 3 4 (51109682040229) true = box13172_14_gram4_right := by decide +kernel

private def box13172_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram4_left.bind (run row13172Orientation.signs 15 0x837474838753845343855384537474835483845353845374548384738453))).map Grid.toRows)
private def box13172_14_gram5_run0 : Option (Grid 12) := box13172_14_gram5_run0Rows.map Grid.ofRows
private theorem box13172_14_gram5_run0_eq : (box13172_14_gram4_left.bind (run row13172Orientation.signs 15 0x837474838753845343855384537474835483845353845374548384738453)) = box13172_14_gram5_run0 := by decide +kernel

private theorem box13172_14_gram5_run : box13172_14_gram4_left.bind (run row13172Orientation.signs 15 0x837474838753845343855384537474835483845353845374548384738453) = box13172_14_gram5_run0 :=
  box13172_14_gram5_run0_eq

def box13172_14_gram5 : Tree 12 := .close 15 0x837474838753845343855384537474835483845353845374548384738453
private theorem box13172_14_gram5_checked : box13172_14_gram5.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram5_run (by decide +kernel)

private def box13172_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram4_right.bind (run row13172Orientation.signs 3 0x537490414031))).map Grid.toRows)
private def box13172_14_gram6_run0 : Option (Grid 12) := box13172_14_gram6_run0Rows.map Grid.ofRows
private theorem box13172_14_gram6_run0_eq : (box13172_14_gram4_right.bind (run row13172Orientation.signs 3 0x537490414031)) = box13172_14_gram6_run0 := by decide +kernel

private theorem box13172_14_gram6_run : box13172_14_gram4_right.bind (run row13172Orientation.signs 3 0x537490414031) = box13172_14_gram6_run0 :=
  box13172_14_gram6_run0_eq

private def box13172_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram6_run0 0 0 3 10 (-148392960121433) false).map Grid.toRows)
private def box13172_14_gram6_left : Option (Grid 12) := box13172_14_gram6_leftRows.map Grid.ofRows
private theorem box13172_14_gram6_left_eq : splitChild? row13172Orientation.signs box13172_14_gram6_run0 0 0 3 10 (-148392960121433) false = box13172_14_gram6_left := by decide +kernel

private def box13172_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram6_run0 0 0 3 10 (-148392960121433) true).map Grid.toRows)
private def box13172_14_gram6_right : Option (Grid 12) := box13172_14_gram6_rightRows.map Grid.ofRows
private theorem box13172_14_gram6_right_eq : splitChild? row13172Orientation.signs box13172_14_gram6_run0 0 0 3 10 (-148392960121433) true = box13172_14_gram6_right := by decide +kernel

private def box13172_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram6_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_14_gram7_run0 : Option (Grid 12) := box13172_14_gram7_run0Rows.map Grid.ofRows
private theorem box13172_14_gram7_run0_eq : (box13172_14_gram6_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_14_gram7_run0 := by decide +kernel

private theorem box13172_14_gram7_run : box13172_14_gram6_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_14_gram7_run0 :=
  box13172_14_gram7_run0_eq

def box13172_14_gram7 : Tree 12 := .close 1 0xa043
private theorem box13172_14_gram7_checked : box13172_14_gram7.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram7_run (by decide +kernel)

private def box13172_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram6_right.bind (run row13172Orientation.signs 20 0x54b3875353a8a574537454b353a8a574537454b3b3a7537454b3b78393b8b3a853a8b3a7a8738753))).map Grid.toRows)
private def box13172_14_gram8_run0 : Option (Grid 12) := box13172_14_gram8_run0Rows.map Grid.ofRows
private theorem box13172_14_gram8_run0_eq : (box13172_14_gram6_right.bind (run row13172Orientation.signs 20 0x54b3875353a8a574537454b353a8a574537454b3b3a7537454b3b78393b8b3a853a8b3a7a8738753)) = box13172_14_gram8_run0 := by decide +kernel

private theorem box13172_14_gram8_run : box13172_14_gram6_right.bind (run row13172Orientation.signs 20 0x54b3875353a8a574537454b353a8a574537454b3b3a7537454b3b78393b8b3a853a8b3a7a8738753) = box13172_14_gram8_run0 :=
  box13172_14_gram8_run0_eq

private def box13172_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram8_run0 0 0 3 4 (62275341930988) false).map Grid.toRows)
private def box13172_14_gram8_left : Option (Grid 12) := box13172_14_gram8_leftRows.map Grid.ofRows
private theorem box13172_14_gram8_left_eq : splitChild? row13172Orientation.signs box13172_14_gram8_run0 0 0 3 4 (62275341930988) false = box13172_14_gram8_left := by decide +kernel

private def box13172_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram8_run0 0 0 3 4 (62275341930988) true).map Grid.toRows)
private def box13172_14_gram8_right : Option (Grid 12) := box13172_14_gram8_rightRows.map Grid.ofRows
private theorem box13172_14_gram8_right_eq : splitChild? row13172Orientation.signs box13172_14_gram8_run0 0 0 3 4 (62275341930988) true = box13172_14_gram8_right := by decide +kernel

private def box13172_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram8_left.bind (run row13172Orientation.signs 32 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b254325442b3a5837483548371835183a87387538453b943954391438143b296928593845384a57453748254748354838453954342709384537454838473845370434031))).map Grid.toRows)
private def box13172_14_gram9_run0 : Option (Grid 12) := box13172_14_gram9_run0Rows.map Grid.ofRows
private theorem box13172_14_gram9_run0_eq : (box13172_14_gram8_left.bind (run row13172Orientation.signs 32 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b254325442b3a5837483548371835183a87387538453b943954391438143b296928593845384a57453748254748354838453954342709384537454838473845370434031)) = box13172_14_gram9_run0 := by decide +kernel

private def box13172_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram9_run0.bind (run row13172Orientation.signs 31 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b2543254))).map Grid.toRows)
private def box13172_14_gram9_run32 : Option (Grid 12) := box13172_14_gram9_run32Rows.map Grid.ofRows
private theorem box13172_14_gram9_run32_eq : (box13172_14_gram9_run0.bind (run row13172Orientation.signs 31 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b2543254)) = box13172_14_gram9_run32 := by decide +kernel

private theorem box13172_14_gram9_run : box13172_14_gram8_left.bind (run row13172Orientation.signs 63 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b254325442b3a5837483548371835183a87387538453b943954391438143b296928593845384a57453748254748354838453954342709384537454838473845370434031) = box13172_14_gram9_run32 :=
  run_from_eq row13172Orientation.signs 32 31 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b254325442b3a5837483548371835183a87387538453b943954391438143b296928593845384a57453748254748354838453954342709384537454838473845370434031 box13172_14_gram9_run0_eq (box13172_14_gram9_run32_eq)

def box13172_14_gram9 : Tree 12 := .close 63 0x429792a672b59785b7a4a98474838453b253974395439243a251427021703240a9b851985387b29672b542b597859285b875b7a4938453745174b254325442b3a5837483548371835183a87387538453b943954391438143b296928593845384a57453748254748354838453954342709384537454838473845370434031
private theorem box13172_14_gram9_checked : box13172_14_gram9.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram9_run (by decide +kernel)

private def box13172_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram8_right.bind (run row13172Orientation.signs 22 0x42b5b2969243324042b5b2969271217071839743814342703270974097858473845395439143904370434031))).map Grid.toRows)
private def box13172_14_gram10_run0 : Option (Grid 12) := box13172_14_gram10_run0Rows.map Grid.ofRows
private theorem box13172_14_gram10_run0_eq : (box13172_14_gram8_right.bind (run row13172Orientation.signs 22 0x42b5b2969243324042b5b2969271217071839743814342703270974097858473845395439143904370434031)) = box13172_14_gram10_run0 := by decide +kernel

private theorem box13172_14_gram10_run : box13172_14_gram8_right.bind (run row13172Orientation.signs 22 0x42b5b2969243324042b5b2969271217071839743814342703270974097858473845395439143904370434031) = box13172_14_gram10_run0 :=
  box13172_14_gram10_run0_eq

private def box13172_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram10_run0 0 0 3 10 (-138236883184587) false).map Grid.toRows)
private def box13172_14_gram10_left : Option (Grid 12) := box13172_14_gram10_leftRows.map Grid.ofRows
private theorem box13172_14_gram10_left_eq : splitChild? row13172Orientation.signs box13172_14_gram10_run0 0 0 3 10 (-138236883184587) false = box13172_14_gram10_left := by decide +kernel

private def box13172_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram10_run0 0 0 3 10 (-138236883184587) true).map Grid.toRows)
private def box13172_14_gram10_right : Option (Grid 12) := box13172_14_gram10_rightRows.map Grid.ofRows
private theorem box13172_14_gram10_right_eq : splitChild? row13172Orientation.signs box13172_14_gram10_run0 0 0 3 10 (-138236883184587) true = box13172_14_gram10_right := by decide +kernel

private def box13172_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram10_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_14_gram11_run0 : Option (Grid 12) := box13172_14_gram11_run0Rows.map Grid.ofRows
private theorem box13172_14_gram11_run0_eq : (box13172_14_gram10_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_14_gram11_run0 := by decide +kernel

private theorem box13172_14_gram11_run : box13172_14_gram10_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_14_gram11_run0 :=
  box13172_14_gram11_run0_eq

def box13172_14_gram11 : Tree 12 := .close 1 0xa043
private theorem box13172_14_gram11_checked : box13172_14_gram11.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram11_run (by decide +kernel)

private def box13172_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram10_right.bind (run row13172Orientation.signs 32 0x53a8a296537454b3845390439062a532a9b853a860a8a0b4537454b3a87387539243a532324074baa296537454b3b7839243b043a9b893b8b3a853a8b3a7a873))).map Grid.toRows)
private def box13172_14_gram12_run0 : Option (Grid 12) := box13172_14_gram12_run0Rows.map Grid.ofRows
private theorem box13172_14_gram12_run0_eq : (box13172_14_gram10_right.bind (run row13172Orientation.signs 32 0x53a8a296537454b3845390439062a532a9b853a860a8a0b4537454b3a87387539243a532324074baa296537454b3b7839243b043a9b893b8b3a853a8b3a7a873)) = box13172_14_gram12_run0 := by decide +kernel

private theorem box13172_14_gram12_run : box13172_14_gram10_right.bind (run row13172Orientation.signs 32 0x53a8a296537454b3845390439062a532a9b853a860a8a0b4537454b3a87387539243a532324074baa296537454b3b7839243b043a9b893b8b3a853a8b3a7a873) = box13172_14_gram12_run0 :=
  box13172_14_gram12_run0_eq

private def box13172_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram12_run0 0 0 3 4 (67858171876368) false).map Grid.toRows)
private def box13172_14_gram12_left : Option (Grid 12) := box13172_14_gram12_leftRows.map Grid.ofRows
private theorem box13172_14_gram12_left_eq : splitChild? row13172Orientation.signs box13172_14_gram12_run0 0 0 3 4 (67858171876368) false = box13172_14_gram12_left := by decide +kernel

private def box13172_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram12_run0 0 0 3 4 (67858171876368) true).map Grid.toRows)
private def box13172_14_gram12_right : Option (Grid 12) := box13172_14_gram12_rightRows.map Grid.ofRows
private theorem box13172_14_gram12_right_eq : splitChild? row13172Orientation.signs box13172_14_gram12_run0 0 0 3 4 (67858171876368) true = box13172_14_gram12_right := by decide +kernel

private def box13172_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram12_left.bind (run row13172Orientation.signs 32 0x432032a742a6a29672b5b7a474838453b253a253a980a940324053a8b296a0b490845374a5837483548384738453b943b043a0438043a5324031934032406420))).map Grid.toRows)
private def box13172_14_gram13_run0 : Option (Grid 12) := box13172_14_gram13_run0Rows.map Grid.ofRows
private theorem box13172_14_gram13_run0_eq : (box13172_14_gram12_left.bind (run row13172Orientation.signs 32 0x432032a742a6a29672b5b7a474838453b253a253a980a940324053a8b296a0b490845374a5837483548384738453b943b043a0438043a5324031934032406420)) = box13172_14_gram13_run0 := by decide +kernel

private theorem box13172_14_gram13_run : box13172_14_gram12_left.bind (run row13172Orientation.signs 32 0x432032a742a6a29672b5b7a474838453b253a253a980a940324053a8b296a0b490845374a5837483548384738453b943b043a0438043a5324031934032406420) = box13172_14_gram13_run0 :=
  box13172_14_gram13_run0_eq

def box13172_14_gram13 : Tree 12 := .close 32 0x432032a742a6a29672b5b7a474838453b253a253a980a940324053a8b296a0b490845374a5837483548384738453b943b043a0438043a5324031934032406420
private theorem box13172_14_gram13_checked : box13172_14_gram13.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram13_run (by decide +kernel)

private def box13172_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram12_right.bind (run row13172Orientation.signs 32 0x82b992a6a2859285827582a372a3a583a273a853b253b943874395438243a5328490a98042709340324053a8a296a0b4b3a49384537454b374a3a873847387538453a943a04390438043a532403193403240))).map Grid.toRows)
private def box13172_14_gram14_run0 : Option (Grid 12) := box13172_14_gram14_run0Rows.map Grid.ofRows
private theorem box13172_14_gram14_run0_eq : (box13172_14_gram12_right.bind (run row13172Orientation.signs 32 0x82b992a6a2859285827582a372a3a583a273a853b253b943874395438243a5328490a98042709340324053a8a296a0b4b3a49384537454b374a3a873847387538453a943a04390438043a532403193403240)) = box13172_14_gram14_run0 := by decide +kernel

private def box13172_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram14_run0.bind (run row13172Orientation.signs 9 0x82b992a6a2859285827582a372a3a583a273))).map Grid.toRows)
private def box13172_14_gram14_run32 : Option (Grid 12) := box13172_14_gram14_run32Rows.map Grid.ofRows
private theorem box13172_14_gram14_run32_eq : (box13172_14_gram14_run0.bind (run row13172Orientation.signs 9 0x82b992a6a2859285827582a372a3a583a273)) = box13172_14_gram14_run32 := by decide +kernel

private theorem box13172_14_gram14_run : box13172_14_gram12_right.bind (run row13172Orientation.signs 41 0x82b992a6a2859285827582a372a3a583a273a853b253b943874395438243a5328490a98042709340324053a8a296a0b4b3a49384537454b374a3a873847387538453a943a04390438043a532403193403240) = box13172_14_gram14_run32 :=
  run_from_eq row13172Orientation.signs 32 9 0x82b992a6a2859285827582a372a3a583a273a853b253b943874395438243a5328490a98042709340324053a8a296a0b4b3a49384537454b374a3a873847387538453a943a04390438043a532403193403240 box13172_14_gram14_run0_eq (box13172_14_gram14_run32_eq)

def box13172_14_gram14 : Tree 12 := .close 41 0x82b992a6a2859285827582a372a3a583a273a853b253b943874395438243a5328490a98042709340324053a8a296a0b4b3a49384537454b374a3a873847387538453a943a04390438043a532403193403240
private theorem box13172_14_gram14_checked : box13172_14_gram14.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram14_run (by decide +kernel)

def box13172_14_gram12 : Tree 12 := .split 32 0x53a8a296537454b3845390439062a532a9b853a860a8a0b4537454b3a87387539243a532324074baa296537454b3b7839243b043a9b893b8b3a853a8b3a7a873 3 4 (67858171876368) box13172_14_gram13 box13172_14_gram14
private theorem box13172_14_gram12_checked : box13172_14_gram12.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram12_run box13172_14_gram12_left_eq box13172_14_gram12_right_eq box13172_14_gram13_checked box13172_14_gram14_checked

def box13172_14_gram10 : Tree 12 := .split 22 0x42b5b2969243324042b5b2969271217071839743814342703270974097858473845395439143904370434031 3 10 (-138236883184587) box13172_14_gram11 box13172_14_gram12
private theorem box13172_14_gram10_checked : box13172_14_gram10.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram10_run box13172_14_gram10_left_eq box13172_14_gram10_right_eq box13172_14_gram11_checked box13172_14_gram12_checked

def box13172_14_gram8 : Tree 12 := .split 20 0x54b3875353a8a574537454b353a8a574537454b3b3a7537454b3b78393b8b3a853a8b3a7a8738753 3 4 (62275341930988) box13172_14_gram9 box13172_14_gram10
private theorem box13172_14_gram8_checked : box13172_14_gram8.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram8_run box13172_14_gram8_left_eq box13172_14_gram8_right_eq box13172_14_gram9_checked box13172_14_gram10_checked

def box13172_14_gram6 : Tree 12 := .split 3 0x537490414031 3 10 (-148392960121433) box13172_14_gram7 box13172_14_gram8
private theorem box13172_14_gram6_checked : box13172_14_gram6.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram6_run box13172_14_gram6_left_eq box13172_14_gram6_right_eq box13172_14_gram7_checked box13172_14_gram8_checked

def box13172_14_gram4 : Tree 12 := .split 30 0x86b986b3b3a7b7838753b38553745483b3a853745483a8738473875353a7a57454838473875353a7a5745483847387307043407163a770a3a073a031 3 4 (51109682040229) box13172_14_gram5 box13172_14_gram6
private theorem box13172_14_gram4_checked : box13172_14_gram4.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram4_run box13172_14_gram4_left_eq box13172_14_gram4_right_eq box13172_14_gram5_checked box13172_14_gram6_checked

def box13172_14_gram2 : Tree 12 := .split 1 0x4031 3 10 (-168705113995124) box13172_14_gram3 box13172_14_gram4
private theorem box13172_14_gram2_checked : box13172_14_gram2.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram2_run box13172_14_gram2_left_eq box13172_14_gram2_right_eq box13172_14_gram3_checked box13172_14_gram4_checked

private def box13172_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram1_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_14_gram15_run0 : Option (Grid 12) := box13172_14_gram15_run0Rows.map Grid.ofRows
private theorem box13172_14_gram15_run0_eq : (box13172_14_gram1_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_14_gram15_run0 := by decide +kernel

private theorem box13172_14_gram15_run : box13172_14_gram1_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_14_gram15_run0 :=
  box13172_14_gram15_run0_eq

def box13172_14_gram15 : Tree 12 := .close 1 0xa043
private theorem box13172_14_gram15_checked : box13172_14_gram15.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram15_run (by decide +kernel)

def box13172_14_gram1 : Tree 12 := .split 0 0x0 3 4 (73441001821748) box13172_14_gram2 box13172_14_gram15
theorem box13172_14_gram1_checked : box13172_14_gram1.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram1_run box13172_14_gram1_left_eq box13172_14_gram1_right_eq box13172_14_gram2_checked box13172_14_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
