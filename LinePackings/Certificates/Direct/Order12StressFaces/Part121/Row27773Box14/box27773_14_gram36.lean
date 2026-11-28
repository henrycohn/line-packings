module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_14_gram36_run : box27773_14_gram22_right.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram22_right :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram22_right

private def box27773_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram22_right 0 0 1 2 (76520715190640) false).map Grid.toRows)
private def box27773_14_gram36_left : Option (Grid 12) := box27773_14_gram36_leftRows.map Grid.ofRows
private theorem box27773_14_gram36_left_eq : splitChild? row27773Orientation.signs box27773_14_gram22_right 0 0 1 2 (76520715190640) false = box27773_14_gram36_left := by decide +kernel

private def box27773_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram22_right 0 0 1 2 (76520715190640) true).map Grid.toRows)
private def box27773_14_gram36_right : Option (Grid 12) := box27773_14_gram36_rightRows.map Grid.ofRows
private theorem box27773_14_gram36_right_eq : splitChild? row27773Orientation.signs box27773_14_gram22_right 0 0 1 2 (76520715190640) true = box27773_14_gram36_right := by decide +kernel

private def box27773_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram36_left.bind (run row27773Orientation.signs 5 0xa281a287803282713210))).map Grid.toRows)
private def box27773_14_gram37_run0 : Option (Grid 12) := box27773_14_gram37_run0Rows.map Grid.ofRows
private theorem box27773_14_gram37_run0_eq : (box27773_14_gram36_left.bind (run row27773Orientation.signs 5 0xa281a287803282713210)) = box27773_14_gram37_run0 := by decide +kernel

private theorem box27773_14_gram37_run : box27773_14_gram36_left.bind (run row27773Orientation.signs 5 0xa281a287803282713210) = box27773_14_gram37_run0 :=
  box27773_14_gram37_run0_eq

private def box27773_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram37_run0 0 0 0 5 (109985226354600) false).map Grid.toRows)
private def box27773_14_gram37_left : Option (Grid 12) := box27773_14_gram37_leftRows.map Grid.ofRows
private theorem box27773_14_gram37_left_eq : splitChild? row27773Orientation.signs box27773_14_gram37_run0 0 0 0 5 (109985226354600) false = box27773_14_gram37_left := by decide +kernel

private def box27773_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram37_run0 0 0 0 5 (109985226354600) true).map Grid.toRows)
private def box27773_14_gram37_right : Option (Grid 12) := box27773_14_gram37_rightRows.map Grid.ofRows
private theorem box27773_14_gram37_right_eq : splitChild? row27773Orientation.signs box27773_14_gram37_run0 0 0 0 5 (109985226354600) true = box27773_14_gram37_right := by decide +kernel

private def box27773_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram37_left.bind (run row27773Orientation.signs 18 0xa28182719540a265715490537532a62173219540a265b264615240514231435053105210))).map Grid.toRows)
private def box27773_14_gram38_run0 : Option (Grid 12) := box27773_14_gram38_run0Rows.map Grid.ofRows
private theorem box27773_14_gram38_run0_eq : (box27773_14_gram37_left.bind (run row27773Orientation.signs 18 0xa28182719540a265715490537532a62173219540a265b264615240514231435053105210)) = box27773_14_gram38_run0 := by decide +kernel

private theorem box27773_14_gram38_run : box27773_14_gram37_left.bind (run row27773Orientation.signs 18 0xa28182719540a265715490537532a62173219540a265b264615240514231435053105210) = box27773_14_gram38_run0 :=
  box27773_14_gram38_run0_eq

private def box27773_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram38_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27773_14_gram38_left : Option (Grid 12) := box27773_14_gram38_leftRows.map Grid.ofRows
private theorem box27773_14_gram38_left_eq : splitChild? row27773Orientation.signs box27773_14_gram38_run0 0 0 1 2 (68563656368651) false = box27773_14_gram38_left := by decide +kernel

private def box27773_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram38_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27773_14_gram38_right : Option (Grid 12) := box27773_14_gram38_rightRows.map Grid.ofRows
private theorem box27773_14_gram38_right_eq : splitChild? row27773Orientation.signs box27773_14_gram38_run0 0 0 1 2 (68563656368651) true = box27773_14_gram38_right := by decide +kernel

private def box27773_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram38_left.bind (run row27773Orientation.signs 32 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a32173219540a265b264715490536352615275324251a6217321532152103210))).map Grid.toRows)
private def box27773_14_gram39_run0 : Option (Grid 12) := box27773_14_gram39_run0Rows.map Grid.ofRows
private theorem box27773_14_gram39_run0_eq : (box27773_14_gram38_left.bind (run row27773Orientation.signs 32 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a32173219540a265b264715490536352615275324251a6217321532152103210)) = box27773_14_gram39_run0 := by decide +kernel

private def box27773_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram39_run0.bind (run row27773Orientation.signs 32 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721))).map Grid.toRows)
private def box27773_14_gram39_run32 : Option (Grid 12) := box27773_14_gram39_run32Rows.map Grid.ofRows
private theorem box27773_14_gram39_run32_eq : (box27773_14_gram39_run0.bind (run row27773Orientation.signs 32 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721)) = box27773_14_gram39_run32 := by decide +kernel

private def box27773_14_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram39_run32.bind (run row27773Orientation.signs 4 0xb2a5b265a265b593))).map Grid.toRows)
private def box27773_14_gram39_run64 : Option (Grid 12) := box27773_14_gram39_run64Rows.map Grid.ofRows
private theorem box27773_14_gram39_run64_eq : (box27773_14_gram39_run32.bind (run row27773Orientation.signs 4 0xb2a5b265a265b593)) = box27773_14_gram39_run64 := by decide +kernel

private theorem box27773_14_gram39_run : box27773_14_gram38_left.bind (run row27773Orientation.signs 68 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a32173219540a265b264715490536352615275324251a6217321532152103210) = box27773_14_gram39_run64 :=
  run_from_eq row27773Orientation.signs 32 36 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a32173219540a265b264715490536352615275324251a6217321532152103210 box27773_14_gram39_run0_eq (run_from_eq row27773Orientation.signs 32 4 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721 box27773_14_gram39_run32_eq (box27773_14_gram39_run64_eq))

def box27773_14_gram39 : Tree 12 := .close 68 0xb2a5b265a265b593a283b562b362a35263528271a3215321a2b652b6b2a5b2657154b593a28375328271a621a3217321954073a8b3657154b593a2839053b362a352a1527532a721954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a32173219540a265b264715490536352615275324251a6217321532152103210
private theorem box27773_14_gram39_checked : box27773_14_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram39_run (by decide +kernel)

private def box27773_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram38_right.bind (run row27773Orientation.signs 32 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053b362a352b342a2818271a721a621b490645043509540a265a065b264b06471549053b492b062635261526052604275324251a621a32173215321925052103210))).map Grid.toRows)
private def box27773_14_gram40_run0 : Option (Grid 12) := box27773_14_gram40_run0Rows.map Grid.ofRows
private theorem box27773_14_gram40_run0_eq : (box27773_14_gram38_right.bind (run row27773Orientation.signs 32 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053b362a352b342a2818271a721a621b490645043509540a265a065b264b06471549053b492b062635261526052604275324251a621a32173215321925052103210)) = box27773_14_gram40_run0 := by decide +kernel

private def box27773_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram40_run0.bind (run row27773Orientation.signs 26 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053))).map Grid.toRows)
private def box27773_14_gram40_run32 : Option (Grid 12) := box27773_14_gram40_run32Rows.map Grid.ofRows
private theorem box27773_14_gram40_run32_eq : (box27773_14_gram40_run0.bind (run row27773Orientation.signs 26 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053)) = box27773_14_gram40_run32 := by decide +kernel

private theorem box27773_14_gram40_run : box27773_14_gram38_right.bind (run row27773Orientation.signs 58 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053b362a352b342a2818271a721a621b490645043509540a265a065b264b06471549053b492b062635261526052604275324251a621a32173215321925052103210) = box27773_14_gram40_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053b362a352b342a2818271a721a621b490645043509540a265a065b264b06471549053b492b062635261526052604275324251a621a32173215321925052103210 box27773_14_gram40_run0_eq (box27773_14_gram40_run32_eq)

def box27773_14_gram40 : Tree 12 := .close 58 0xa7547532a7815321a4b0b49073a852b6b2a5b264b064b593a283a0839053b043a352a152a321b4909540a265b364b064a2839053b362a352b342a2818271a721a621b490645043509540a265a065b264b06471549053b492b062635261526052604275324251a621a32173215321925052103210
private theorem box27773_14_gram40_checked : box27773_14_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram40_run (by decide +kernel)

def box27773_14_gram38 : Tree 12 := .split 18 0xa28182719540a265715490537532a62173219540a265b264615240514231435053105210 1 2 (68563656368651) box27773_14_gram39 box27773_14_gram40
private theorem box27773_14_gram38_checked : box27773_14_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram38_run box27773_14_gram38_left_eq box27773_14_gram38_right_eq box27773_14_gram39_checked box27773_14_gram40_checked

private def box27773_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram37_right.bind (run row27773Orientation.signs 12 0x90539540a265a6214350a265905361524051853053105210))).map Grid.toRows)
private def box27773_14_gram41_run0 : Option (Grid 12) := box27773_14_gram41_run0Rows.map Grid.ofRows
private theorem box27773_14_gram41_run0_eq : (box27773_14_gram37_right.bind (run row27773Orientation.signs 12 0x90539540a265a6214350a265905361524051853053105210)) = box27773_14_gram41_run0 := by decide +kernel

private theorem box27773_14_gram41_run : box27773_14_gram37_right.bind (run row27773Orientation.signs 12 0x90539540a265a6214350a265905361524051853053105210) = box27773_14_gram41_run0 :=
  box27773_14_gram41_run0_eq

private def box27773_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram41_run0 0 0 1 2 (68563656368651) false).map Grid.toRows)
private def box27773_14_gram41_left : Option (Grid 12) := box27773_14_gram41_leftRows.map Grid.ofRows
private theorem box27773_14_gram41_left_eq : splitChild? row27773Orientation.signs box27773_14_gram41_run0 0 0 1 2 (68563656368651) false = box27773_14_gram41_left := by decide +kernel

private def box27773_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram41_run0 0 0 1 2 (68563656368651) true).map Grid.toRows)
private def box27773_14_gram41_right : Option (Grid 12) := box27773_14_gram41_rightRows.map Grid.ofRows
private theorem box27773_14_gram41_right_eq : splitChild? row27773Orientation.signs box27773_14_gram41_run0 0 0 1 2 (68563656368651) true = box27773_14_gram41_right := by decide +kernel

private def box27773_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram41_left.bind (run row27773Orientation.signs 32 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132713282a1a2818271a721732173a87154a352a1527532a72173a87154a283a352a1527532a2818271a721a32173214350a26571547532a6217321532152103210))).map Grid.toRows)
private def box27773_14_gram42_run0 : Option (Grid 12) := box27773_14_gram42_run0Rows.map Grid.ofRows
private theorem box27773_14_gram42_run0_eq : (box27773_14_gram41_left.bind (run row27773Orientation.signs 32 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132713282a1a2818271a721732173a87154a352a1527532a72173a87154a283a352a1527532a2818271a721a32173214350a26571547532a6217321532152103210)) = box27773_14_gram42_run0 := by decide +kernel

private def box27773_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram42_run0.bind (run row27773Orientation.signs 16 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132))).map Grid.toRows)
private def box27773_14_gram42_run32 : Option (Grid 12) := box27773_14_gram42_run32Rows.map Grid.ofRows
private theorem box27773_14_gram42_run32_eq : (box27773_14_gram42_run0.bind (run row27773Orientation.signs 16 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132)) = box27773_14_gram42_run32 := by decide +kernel

private theorem box27773_14_gram42_run : box27773_14_gram41_left.bind (run row27773Orientation.signs 48 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132713282a1a2818271a721732173a87154a352a1527532a72173a87154a283a352a1527532a2818271a721a32173214350a26571547532a6217321532152103210) = box27773_14_gram42_run32 :=
  run_from_eq row27773Orientation.signs 32 16 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132713282a1a2818271a721732173a87154a352a1527532a72173a87154a283a352a1527532a2818271a721a32173214350a26571547532a6217321532152103210 box27773_14_gram42_run0_eq (box27773_14_gram42_run32_eq)

def box27773_14_gram42 : Tree 12 := .close 48 0xa382a35282a1a281827152713271754173a87154754381a2a352a15275328132713282a1a2818271a721732173a87154a352a1527532a72173a87154a283a352a1527532a2818271a721a32173214350a26571547532a6217321532152103210
private theorem box27773_14_gram42_checked : box27773_14_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram42_run (by decide +kernel)

private def box27773_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram41_right.bind (run row27773Orientation.signs 32 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8b06498a3b06282a1a781a2818271a721a321b4a0a9509650a4506450a265a065b264b0647154a0836352605260427532a28142518231a621a321732152103210))).map Grid.toRows)
private def box27773_14_gram43_run0 : Option (Grid 12) := box27773_14_gram43_run0Rows.map Grid.ofRows
private theorem box27773_14_gram43_run0_eq : (box27773_14_gram41_right.bind (run row27773Orientation.signs 32 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8b06498a3b06282a1a781a2818271a721a321b4a0a9509650a4506450a265a065b264b0647154a0836352605260427532a28142518231a621a321732152103210)) = box27773_14_gram43_run0 := by decide +kernel

private def box27773_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram43_run0.bind (run row27773Orientation.signs 32 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8))).map Grid.toRows)
private def box27773_14_gram43_run32 : Option (Grid 12) := box27773_14_gram43_run32Rows.map Grid.ofRows
private theorem box27773_14_gram43_run32_eq : (box27773_14_gram43_run0.bind (run row27773Orientation.signs 32 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8)) = box27773_14_gram43_run32 := by decide +kernel

private def box27773_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram43_run32.bind (run row27773Orientation.signs 32 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a152))).map Grid.toRows)
private def box27773_14_gram43_run64 : Option (Grid 12) := box27773_14_gram43_run64Rows.map Grid.ofRows
private theorem box27773_14_gram43_run64_eq : (box27773_14_gram43_run32.bind (run row27773Orientation.signs 32 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a152)) = box27773_14_gram43_run64 := by decide +kernel

private def box27773_14_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram43_run64.bind (run row27773Orientation.signs 15 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8))).map Grid.toRows)
private def box27773_14_gram43_run96 : Option (Grid 12) := box27773_14_gram43_run96Rows.map Grid.ofRows
private theorem box27773_14_gram43_run96_eq : (box27773_14_gram43_run64.bind (run row27773Orientation.signs 15 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8)) = box27773_14_gram43_run96 := by decide +kernel

private theorem box27773_14_gram43_run : box27773_14_gram41_right.bind (run row27773Orientation.signs 111 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8b06498a3b06282a1a781a2818271a721a321b4a0a9509650a4506450a265a065b264b0647154a0836352605260427532a28142518231a621a321732152103210) = box27773_14_gram43_run96 :=
  run_from_eq row27773Orientation.signs 32 79 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8b06498a3b06282a1a781a2818271a721a321b4a0a9509650a4506450a265a065b264b0647154a0836352605260427532a28142518231a621a321732152103210 box27773_14_gram43_run0_eq (run_from_eq row27773Orientation.signs 32 47 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8 box27773_14_gram43_run32_eq (run_from_eq row27773Orientation.signs 32 15 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a152 box27773_14_gram43_run64_eq (box27773_14_gram43_run96_eq)))

def box27773_14_gram43 : Tree 12 := .close 111 0x847686a584a564a5a675a47575a476327532a7817321a4b0b49085a973a8a09852b6a47563b4b364b0647154b59398536053a15285327532803282a1a781a2818271a721a321a9b0b490b34063b973a896b4b0647154a083b243b043a1527532813282a1a2818271a721a321b49073a8b364b0647154a352a1527532813282a1a2818271a721b490b34073a8a175b0647154b34275328132a321b49073a8b06498a3b06282a1a781a2818271a721a321b4a0a9509650a4506450a265a065b264b0647154a0836352605260427532a28142518231a621a321732152103210
private theorem box27773_14_gram43_checked : box27773_14_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram43_run (by decide +kernel)

def box27773_14_gram41 : Tree 12 := .split 12 0x90539540a265a6214350a265905361524051853053105210 1 2 (68563656368651) box27773_14_gram42 box27773_14_gram43
private theorem box27773_14_gram41_checked : box27773_14_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram41_run box27773_14_gram41_left_eq box27773_14_gram41_right_eq box27773_14_gram42_checked box27773_14_gram43_checked

def box27773_14_gram37 : Tree 12 := .split 5 0xa281a287803282713210 0 5 (109985226354600) box27773_14_gram38 box27773_14_gram41
private theorem box27773_14_gram37_checked : box27773_14_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram37_run box27773_14_gram37_left_eq box27773_14_gram37_right_eq box27773_14_gram38_checked box27773_14_gram41_checked

private def box27773_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram36_right.bind (run row27773Orientation.signs 11 0xa621a281a287a2656152827142518231732152103210))).map Grid.toRows)
private def box27773_14_gram44_run0 : Option (Grid 12) := box27773_14_gram44_run0Rows.map Grid.ofRows
private theorem box27773_14_gram44_run0_eq : (box27773_14_gram36_right.bind (run row27773Orientation.signs 11 0xa621a281a287a2656152827142518231732152103210)) = box27773_14_gram44_run0 := by decide +kernel

private theorem box27773_14_gram44_run : box27773_14_gram36_right.bind (run row27773Orientation.signs 11 0xa621a281a287a2656152827142518231732152103210) = box27773_14_gram44_run0 :=
  box27773_14_gram44_run0_eq

private def box27773_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram44_run0 0 0 0 5 (109985226354600) false).map Grid.toRows)
private def box27773_14_gram44_left : Option (Grid 12) := box27773_14_gram44_leftRows.map Grid.ofRows
private theorem box27773_14_gram44_left_eq : splitChild? row27773Orientation.signs box27773_14_gram44_run0 0 0 0 5 (109985226354600) false = box27773_14_gram44_left := by decide +kernel

private def box27773_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram44_run0 0 0 0 5 (109985226354600) true).map Grid.toRows)
private def box27773_14_gram44_right : Option (Grid 12) := box27773_14_gram44_rightRows.map Grid.ofRows
private theorem box27773_14_gram44_right_eq : splitChild? row27773Orientation.signs box27773_14_gram44_run0 0 0 0 5 (109985226354600) true = box27773_14_gram44_right := by decide +kernel

private def box27773_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram44_left.bind (run row27773Orientation.signs 32 0xb062b2967194b064975392539053b4909650964095409053b0629540b496b296b06491549053965091509640954092539053645043509540a265b264905360526042753240514231435053105210))).map Grid.toRows)
private def box27773_14_gram45_run0 : Option (Grid 12) := box27773_14_gram45_run0Rows.map Grid.ofRows
private theorem box27773_14_gram45_run0_eq : (box27773_14_gram44_left.bind (run row27773Orientation.signs 32 0xb062b2967194b064975392539053b4909650964095409053b0629540b496b296b06491549053965091509640954092539053645043509540a265b264905360526042753240514231435053105210)) = box27773_14_gram45_run0 := by decide +kernel

private def box27773_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram45_run0.bind (run row27773Orientation.signs 7 0xb062b2967194b064975392539053))).map Grid.toRows)
private def box27773_14_gram45_run32 : Option (Grid 12) := box27773_14_gram45_run32Rows.map Grid.ofRows
private theorem box27773_14_gram45_run32_eq : (box27773_14_gram45_run0.bind (run row27773Orientation.signs 7 0xb062b2967194b064975392539053)) = box27773_14_gram45_run32 := by decide +kernel

private theorem box27773_14_gram45_run : box27773_14_gram44_left.bind (run row27773Orientation.signs 39 0xb062b2967194b064975392539053b4909650964095409053b0629540b496b296b06491549053965091509640954092539053645043509540a265b264905360526042753240514231435053105210) = box27773_14_gram45_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0xb062b2967194b064975392539053b4909650964095409053b0629540b496b296b06491549053965091509640954092539053645043509540a265b264905360526042753240514231435053105210 box27773_14_gram45_run0_eq (box27773_14_gram45_run32_eq)

private def box27773_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram45_run32 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27773_14_gram45_left : Option (Grid 12) := box27773_14_gram45_leftRows.map Grid.ofRows
private theorem box27773_14_gram45_left_eq : splitChild? row27773Orientation.signs box27773_14_gram45_run32 0 0 1 2 (84477774012628) false = box27773_14_gram45_left := by decide +kernel

private def box27773_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram45_run32 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27773_14_gram45_right : Option (Grid 12) := box27773_14_gram45_rightRows.map Grid.ofRows
private theorem box27773_14_gram45_right_eq : splitChild? row27773Orientation.signs box27773_14_gram45_run32 0 0 1 2 (84477774012628) true = box27773_14_gram45_right := by decide +kernel

private def box27773_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram45_left.bind (run row27773Orientation.signs 32 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b59352639053b043a271a721b490b54063b996b4b364b064b342a781b4909650645043509540b06471549053b0626352605260427532425173215321b49052103210))).map Grid.toRows)
private def box27773_14_gram46_run0 : Option (Grid 12) := box27773_14_gram46_run0Rows.map Grid.ofRows
private theorem box27773_14_gram46_run0_eq : (box27773_14_gram45_left.bind (run row27773Orientation.signs 32 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b59352639053b043a271a721b490b54063b996b4b364b064b342a781b4909650645043509540b06471549053b0626352605260427532425173215321b49052103210)) = box27773_14_gram46_run0 := by decide +kernel

private def box27773_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram46_run0.bind (run row27773Orientation.signs 13 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b593))).map Grid.toRows)
private def box27773_14_gram46_run32 : Option (Grid 12) := box27773_14_gram46_run32Rows.map Grid.ofRows
private theorem box27773_14_gram46_run32_eq : (box27773_14_gram46_run0.bind (run row27773Orientation.signs 13 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b593)) = box27773_14_gram46_run32 := by decide +kernel

private theorem box27773_14_gram46_run : box27773_14_gram45_left.bind (run row27773Orientation.signs 45 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b59352639053b043a271a721b490b54063b996b4b364b064b342a781b4909650645043509540b06471549053b0626352605260427532425173215321b49052103210) = box27773_14_gram46_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b59352639053b043a271a721b490b54063b996b4b364b064b342a781b4909650645043509540b06471549053b0626352605260427532425173215321b49052103210 box27773_14_gram46_run0_eq (box27773_14_gram46_run32_eq)

def box27773_14_gram46 : Tree 12 := .close 45 0xb4636453b36263525321b49063b952b6b2a5b26596b4b064b59352639053b043a271a721b490b54063b996b4b364b064b342a781b4909650645043509540b06471549053b0626352605260427532425173215321b49052103210
private theorem box27773_14_gram46_checked : box27773_14_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram46_run (by decide +kernel)

private def box27773_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram45_right.bind (run row27773Orientation.signs 32 0x50b6b0a560a5b593a083b043a382a352b34282a1a281b490a175b265a265b065a0657194b5939753b2436052b342a73275328132b0328032a781827142518231a621a3217321b49052103210))).map Grid.toRows)
private def box27773_14_gram47_run0 : Option (Grid 12) := box27773_14_gram47_run0Rows.map Grid.ofRows
private theorem box27773_14_gram47_run0_eq : (box27773_14_gram45_right.bind (run row27773Orientation.signs 32 0x50b6b0a560a5b593a083b043a382a352b34282a1a281b490a175b265a265b065a0657194b5939753b2436052b342a73275328132b0328032a781827142518231a621a3217321b49052103210)) = box27773_14_gram47_run0 := by decide +kernel

private def box27773_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram47_run0.bind (run row27773Orientation.signs 6 0x50b6b0a560a5b593a083b043))).map Grid.toRows)
private def box27773_14_gram47_run32 : Option (Grid 12) := box27773_14_gram47_run32Rows.map Grid.ofRows
private theorem box27773_14_gram47_run32_eq : (box27773_14_gram47_run0.bind (run row27773Orientation.signs 6 0x50b6b0a560a5b593a083b043)) = box27773_14_gram47_run32 := by decide +kernel

private theorem box27773_14_gram47_run : box27773_14_gram45_right.bind (run row27773Orientation.signs 38 0x50b6b0a560a5b593a083b043a382a352b34282a1a281b490a175b265a265b065a0657194b5939753b2436052b342a73275328132b0328032a781827142518231a621a3217321b49052103210) = box27773_14_gram47_run32 :=
  run_from_eq row27773Orientation.signs 32 6 0x50b6b0a560a5b593a083b043a382a352b34282a1a281b490a175b265a265b065a0657194b5939753b2436052b342a73275328132b0328032a781827142518231a621a3217321b49052103210 box27773_14_gram47_run0_eq (box27773_14_gram47_run32_eq)

def box27773_14_gram47 : Tree 12 := .close 38 0x50b6b0a560a5b593a083b043a382a352b34282a1a281b490a175b265a265b065a0657194b5939753b2436052b342a73275328132b0328032a781827142518231a621a3217321b49052103210
private theorem box27773_14_gram47_checked : box27773_14_gram47.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram47_run (by decide +kernel)

def box27773_14_gram45 : Tree 12 := .split 39 0xb062b2967194b064975392539053b4909650964095409053b0629540b496b296b06491549053965091509640954092539053645043509540a265b264905360526042753240514231435053105210 1 2 (84477774012628) box27773_14_gram46 box27773_14_gram47
private theorem box27773_14_gram45_checked : box27773_14_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram45_run box27773_14_gram45_left_eq box27773_14_gram45_right_eq box27773_14_gram46_checked box27773_14_gram47_checked

private def box27773_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram44_right.bind (run row27773Orientation.signs 21 0x9053b4a0a4509540a0839053b0328032a321645043509540a265a065b264905360524251405153105210))).map Grid.toRows)
private def box27773_14_gram48_run0 : Option (Grid 12) := box27773_14_gram48_run0Rows.map Grid.ofRows
private theorem box27773_14_gram48_run0_eq : (box27773_14_gram44_right.bind (run row27773Orientation.signs 21 0x9053b4a0a4509540a0839053b0328032a321645043509540a265a065b264905360524251405153105210)) = box27773_14_gram48_run0 := by decide +kernel

private theorem box27773_14_gram48_run : box27773_14_gram44_right.bind (run row27773Orientation.signs 21 0x9053b4a0a4509540a0839053b0328032a321645043509540a265a065b264905360524251405153105210) = box27773_14_gram48_run0 :=
  box27773_14_gram48_run0_eq

private def box27773_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram48_run0 0 0 1 2 (84477774012628) false).map Grid.toRows)
private def box27773_14_gram48_left : Option (Grid 12) := box27773_14_gram48_leftRows.map Grid.ofRows
private theorem box27773_14_gram48_left_eq : splitChild? row27773Orientation.signs box27773_14_gram48_run0 0 0 1 2 (84477774012628) false = box27773_14_gram48_left := by decide +kernel

private def box27773_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram48_run0 0 0 1 2 (84477774012628) true).map Grid.toRows)
private def box27773_14_gram48_right : Option (Grid 12) := box27773_14_gram48_rightRows.map Grid.ofRows
private theorem box27773_14_gram48_right_eq : splitChild? row27773Orientation.signs box27773_14_gram48_run0 0 0 1 2 (84477774012628) true = box27773_14_gram48_right := by decide +kernel

private def box27773_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram48_left.bind (run row27773Orientation.signs 32 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9b065b064b593b243b342a281b490b296b064b062813282a16321b490965064509640a265a065b264b0649253b062615260526042813282a14251823152103210))).map Grid.toRows)
private def box27773_14_gram49_run0 : Option (Grid 12) := box27773_14_gram49_run0Rows.map Grid.ofRows
private theorem box27773_14_gram49_run0_eq : (box27773_14_gram48_left.bind (run row27773Orientation.signs 32 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9b065b064b593b243b342a281b490b296b064b062813282a16321b490965064509640a265a065b264b0649253b062615260526042813282a14251823152103210)) = box27773_14_gram49_run0 := by decide +kernel

private def box27773_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram49_run0.bind (run row27773Orientation.signs 20 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9))).map Grid.toRows)
private def box27773_14_gram49_run32 : Option (Grid 12) := box27773_14_gram49_run32Rows.map Grid.ofRows
private theorem box27773_14_gram49_run32_eq : (box27773_14_gram49_run0.bind (run row27773Orientation.signs 20 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9)) = box27773_14_gram49_run32 := by decide +kernel

private theorem box27773_14_gram49_run : box27773_14_gram48_left.bind (run row27773Orientation.signs 52 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9b065b064b593b243b342a281b490b296b064b062813282a16321b490965064509640a265a065b264b0649253b062615260526042813282a14251823152103210) = box27773_14_gram49_run32 :=
  run_from_eq row27773Orientation.signs 32 20 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9b065b064b593b243b342a281b490b296b064b062813282a16321b490965064509640a265a065b264b0649253b062615260526042813282a14251823152103210 box27773_14_gram49_run0_eq (box27773_14_gram49_run32_eq)

def box27773_14_gram49 : Tree 12 := .close 52 0x326563b4b3646352b490645060ba63b952b6b06596b4b593a083b243b043b362a621a321b49063b9b065b064b593b243b342a281b490b296b064b062813282a16321b490965064509640a265a065b264b0649253b062615260526042813282a14251823152103210
private theorem box27773_14_gram49_checked : box27773_14_gram49.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram49_run (by decide +kernel)

private def box27773_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram48_right.bind (run row27773Orientation.signs 32 0x43707350754070a8a0657094a0839753a382a732803282a1a781a281a15060a5a083a382813282a1a281a621a321a265a065615260526042753281327132a281827142518231a621732152103210))).map Grid.toRows)
private def box27773_14_gram50_run0 : Option (Grid 12) := box27773_14_gram50_run0Rows.map Grid.ofRows
private theorem box27773_14_gram50_run0_eq : (box27773_14_gram48_right.bind (run row27773Orientation.signs 32 0x43707350754070a8a0657094a0839753a382a732803282a1a781a281a15060a5a083a382813282a1a281a621a321a265a065615260526042753281327132a281827142518231a621732152103210)) = box27773_14_gram50_run0 := by decide +kernel

private def box27773_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram50_run0.bind (run row27773Orientation.signs 7 0x43707350754070a8a0657094a083))).map Grid.toRows)
private def box27773_14_gram50_run32 : Option (Grid 12) := box27773_14_gram50_run32Rows.map Grid.ofRows
private theorem box27773_14_gram50_run32_eq : (box27773_14_gram50_run0.bind (run row27773Orientation.signs 7 0x43707350754070a8a0657094a083)) = box27773_14_gram50_run32 := by decide +kernel

private theorem box27773_14_gram50_run : box27773_14_gram48_right.bind (run row27773Orientation.signs 39 0x43707350754070a8a0657094a0839753a382a732803282a1a781a281a15060a5a083a382813282a1a281a621a321a265a065615260526042753281327132a281827142518231a621732152103210) = box27773_14_gram50_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0x43707350754070a8a0657094a0839753a382a732803282a1a781a281a15060a5a083a382813282a1a281a621a321a265a065615260526042753281327132a281827142518231a621732152103210 box27773_14_gram50_run0_eq (box27773_14_gram50_run32_eq)

def box27773_14_gram50 : Tree 12 := .close 39 0x43707350754070a8a0657094a0839753a382a732803282a1a781a281a15060a5a083a382813282a1a281a621a321a265a065615260526042753281327132a281827142518231a621732152103210
private theorem box27773_14_gram50_checked : box27773_14_gram50.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram50_run (by decide +kernel)

def box27773_14_gram48 : Tree 12 := .split 21 0x9053b4a0a4509540a0839053b0328032a321645043509540a265a065b264905360524251405153105210 1 2 (84477774012628) box27773_14_gram49 box27773_14_gram50
private theorem box27773_14_gram48_checked : box27773_14_gram48.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram48_run box27773_14_gram48_left_eq box27773_14_gram48_right_eq box27773_14_gram49_checked box27773_14_gram50_checked

def box27773_14_gram44 : Tree 12 := .split 11 0xa621a281a287a2656152827142518231732152103210 0 5 (109985226354600) box27773_14_gram45 box27773_14_gram48
private theorem box27773_14_gram44_checked : box27773_14_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram44_run box27773_14_gram44_left_eq box27773_14_gram44_right_eq box27773_14_gram45_checked box27773_14_gram48_checked

def box27773_14_gram36 : Tree 12 := .split 0 0x0 1 2 (76520715190640) box27773_14_gram37 box27773_14_gram44
theorem box27773_14_gram36_checked : box27773_14_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram36_run box27773_14_gram36_left_eq box27773_14_gram36_right_eq box27773_14_gram37_checked box27773_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
