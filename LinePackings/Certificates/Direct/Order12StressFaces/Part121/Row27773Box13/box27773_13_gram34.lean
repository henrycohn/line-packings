module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram22_right.bind (run row27773Orientation.signs 5 0x90539540905340515310))).map Grid.toRows)
private def box27773_13_gram34_run0 : Option (Grid 12) := box27773_13_gram34_run0Rows.map Grid.ofRows
private theorem box27773_13_gram34_run0_eq : (box27773_13_gram22_right.bind (run row27773Orientation.signs 5 0x90539540905340515310)) = box27773_13_gram34_run0 := by decide +kernel

private theorem box27773_13_gram34_run : box27773_13_gram22_right.bind (run row27773Orientation.signs 5 0x90539540905340515310) = box27773_13_gram34_run0 :=
  box27773_13_gram34_run0_eq

private def box27773_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram34_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box27773_13_gram34_left : Option (Grid 12) := box27773_13_gram34_leftRows.map Grid.ofRows
private theorem box27773_13_gram34_left_eq : splitChild? row27773Orientation.signs box27773_13_gram34_run0 0 0 1 2 (75629228445363) false = box27773_13_gram34_left := by decide +kernel

private def box27773_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram34_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box27773_13_gram34_right : Option (Grid 12) := box27773_13_gram34_rightRows.map Grid.ofRows
private theorem box27773_13_gram34_right_eq : splitChild? row27773Orientation.signs box27773_13_gram34_run0 0 0 1 2 (75629228445363) true = box27773_13_gram34_right := by decide +kernel

private def box27773_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram34_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_13_gram35_run0 : Option (Grid 12) := box27773_13_gram35_run0Rows.map Grid.ofRows
private theorem box27773_13_gram35_run0_eq : (box27773_13_gram34_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_13_gram35_run0 := by decide +kernel

private theorem box27773_13_gram35_run : box27773_13_gram34_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_13_gram35_run0 :=
  box27773_13_gram35_run0_eq

private def box27773_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram35_run0 0 0 0 5 (109242110007976) false).map Grid.toRows)
private def box27773_13_gram35_left : Option (Grid 12) := box27773_13_gram35_leftRows.map Grid.ofRows
private theorem box27773_13_gram35_left_eq : splitChild? row27773Orientation.signs box27773_13_gram35_run0 0 0 0 5 (109242110007976) false = box27773_13_gram35_left := by decide +kernel

private def box27773_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram35_run0 0 0 0 5 (109242110007976) true).map Grid.toRows)
private def box27773_13_gram35_right : Option (Grid 12) := box27773_13_gram35_rightRows.map Grid.ofRows
private theorem box27773_13_gram35_right_eq : splitChild? row27773Orientation.signs box27773_13_gram35_run0 0 0 0 5 (109242110007976) true = box27773_13_gram35_right := by decide +kernel

private def box27773_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram35_left.bind (run row27773Orientation.signs 11 0xa2819540a265b2649053615240514231435053105210))).map Grid.toRows)
private def box27773_13_gram36_run0 : Option (Grid 12) := box27773_13_gram36_run0Rows.map Grid.ofRows
private theorem box27773_13_gram36_run0_eq : (box27773_13_gram35_left.bind (run row27773Orientation.signs 11 0xa2819540a265b2649053615240514231435053105210)) = box27773_13_gram36_run0 := by decide +kernel

private theorem box27773_13_gram36_run : box27773_13_gram35_left.bind (run row27773Orientation.signs 11 0xa2819540a265b2649053615240514231435053105210) = box27773_13_gram36_run0 :=
  box27773_13_gram36_run0_eq

private def box27773_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram36_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27773_13_gram36_left : Option (Grid 12) := box27773_13_gram36_leftRows.map Grid.ofRows
private theorem box27773_13_gram36_left_eq : splitChild? row27773Orientation.signs box27773_13_gram36_run0 0 0 1 2 (67638072388190) false = box27773_13_gram36_left := by decide +kernel

private def box27773_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram36_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27773_13_gram36_right : Option (Grid 12) := box27773_13_gram36_rightRows.map Grid.ofRows
private theorem box27773_13_gram36_right_eq : splitChild? row27773Orientation.signs box27773_13_gram36_run0 0 0 1 2 (67638072388190) true = box27773_13_gram36_right := by decide +kernel

private def box27773_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram36_left.bind (run row27773Orientation.signs 32 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a321954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a321732143509540a265b264715490536352615275324251a6217321532152103210))).map Grid.toRows)
private def box27773_13_gram37_run0 : Option (Grid 12) := box27773_13_gram37_run0Rows.map Grid.ofRows
private theorem box27773_13_gram37_run0_eq : (box27773_13_gram36_left.bind (run row27773Orientation.signs 32 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a321954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a321732143509540a265b264715490536352615275324251a6217321532152103210)) = box27773_13_gram37_run0 := by decide +kernel

private def box27773_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram37_run0.bind (run row27773Orientation.signs 28 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a3219540))).map Grid.toRows)
private def box27773_13_gram37_run32 : Option (Grid 12) := box27773_13_gram37_run32Rows.map Grid.ofRows
private theorem box27773_13_gram37_run32_eq : (box27773_13_gram37_run0.bind (run row27773Orientation.signs 28 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a3219540)) = box27773_13_gram37_run32 := by decide +kernel

private theorem box27773_13_gram37_run : box27773_13_gram36_left.bind (run row27773Orientation.signs 60 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a321954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a321732143509540a265b264715490536352615275324251a6217321532152103210) = box27773_13_gram37_run32 :=
  run_from_eq row27773Orientation.signs 32 28 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a321954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a321732143509540a265b264715490536352615275324251a6217321532152103210 box27773_13_gram37_run0_eq (box27773_13_gram37_run32_eq)

def box27773_13_gram37 : Tree 12 := .close 60 0xb295b2659574b5939753925375434372b562b362753242517321532173a852b6b2a5b2657154b593a283b362a35275328271a721a321954073a8b2a5a2657154b593a2839053b362a352a1527532a2818271a721a621a321732143509540a265b264715490536352615275324251a6217321532152103210
private theorem box27773_13_gram37_checked : box27773_13_gram37.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram37_run (by decide +kernel)

private def box27773_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram36_right.bind (run row27773Orientation.signs 32 0x52b6b2a5b265b593a283a352a321b364a283b362a352b342a2818271b490645043509540a265b264b06471549053b492b06263526052604275324251a62173215321925052103210))).map Grid.toRows)
private def box27773_13_gram38_run0 : Option (Grid 12) := box27773_13_gram38_run0Rows.map Grid.ofRows
private theorem box27773_13_gram38_run0_eq : (box27773_13_gram36_right.bind (run row27773Orientation.signs 32 0x52b6b2a5b265b593a283a352a321b364a283b362a352b342a2818271b490645043509540a265b264b06471549053b492b06263526052604275324251a62173215321925052103210)) = box27773_13_gram38_run0 := by decide +kernel

private def box27773_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram38_run0.bind (run row27773Orientation.signs 4 0x52b6b2a5b265b593))).map Grid.toRows)
private def box27773_13_gram38_run32 : Option (Grid 12) := box27773_13_gram38_run32Rows.map Grid.ofRows
private theorem box27773_13_gram38_run32_eq : (box27773_13_gram38_run0.bind (run row27773Orientation.signs 4 0x52b6b2a5b265b593)) = box27773_13_gram38_run32 := by decide +kernel

private theorem box27773_13_gram38_run : box27773_13_gram36_right.bind (run row27773Orientation.signs 36 0x52b6b2a5b265b593a283a352a321b364a283b362a352b342a2818271b490645043509540a265b264b06471549053b492b06263526052604275324251a62173215321925052103210) = box27773_13_gram38_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0x52b6b2a5b265b593a283a352a321b364a283b362a352b342a2818271b490645043509540a265b264b06471549053b492b06263526052604275324251a62173215321925052103210 box27773_13_gram38_run0_eq (box27773_13_gram38_run32_eq)

def box27773_13_gram38 : Tree 12 := .close 36 0x52b6b2a5b265b593a283a352a321b364a283b362a352b342a2818271b490645043509540a265b264b06471549053b492b06263526052604275324251a62173215321925052103210
private theorem box27773_13_gram38_checked : box27773_13_gram38.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram38_run (by decide +kernel)

def box27773_13_gram36 : Tree 12 := .split 11 0xa2819540a265b2649053615240514231435053105210 1 2 (67638072388190) box27773_13_gram37 box27773_13_gram38
private theorem box27773_13_gram36_checked : box27773_13_gram36.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram36_run box27773_13_gram36_left_eq box27773_13_gram36_right_eq box27773_13_gram37_checked box27773_13_gram38_checked

private def box27773_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram35_right.bind (run row27773Orientation.signs 6 0xa281a2656152405153105210))).map Grid.toRows)
private def box27773_13_gram39_run0 : Option (Grid 12) := box27773_13_gram39_run0Rows.map Grid.ofRows
private theorem box27773_13_gram39_run0_eq : (box27773_13_gram35_right.bind (run row27773Orientation.signs 6 0xa281a2656152405153105210)) = box27773_13_gram39_run0 := by decide +kernel

private theorem box27773_13_gram39_run : box27773_13_gram35_right.bind (run row27773Orientation.signs 6 0xa281a2656152405153105210) = box27773_13_gram39_run0 :=
  box27773_13_gram39_run0_eq

private def box27773_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram39_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27773_13_gram39_left : Option (Grid 12) := box27773_13_gram39_leftRows.map Grid.ofRows
private theorem box27773_13_gram39_left_eq : splitChild? row27773Orientation.signs box27773_13_gram39_run0 0 0 1 2 (67638072388190) false = box27773_13_gram39_left := by decide +kernel

private def box27773_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram39_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27773_13_gram39_right : Option (Grid 12) := box27773_13_gram39_rightRows.map Grid.ofRows
private theorem box27773_13_gram39_right_eq : splitChild? row27773Orientation.signs box27773_13_gram39_run0 0 0 1 2 (67638072388190) true = box27773_13_gram39_right := by decide +kernel

private def box27773_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram39_left.bind (run row27773Orientation.signs 22 0x21747154427375437532713273a8a352a2818271a7214350a26571547532a621a32173215321425052103210))).map Grid.toRows)
private def box27773_13_gram40_run0 : Option (Grid 12) := box27773_13_gram40_run0Rows.map Grid.ofRows
private theorem box27773_13_gram40_run0_eq : (box27773_13_gram39_left.bind (run row27773Orientation.signs 22 0x21747154427375437532713273a8a352a2818271a7214350a26571547532a621a32173215321425052103210)) = box27773_13_gram40_run0 := by decide +kernel

private theorem box27773_13_gram40_run : box27773_13_gram39_left.bind (run row27773Orientation.signs 22 0x21747154427375437532713273a8a352a2818271a7214350a26571547532a621a32173215321425052103210) = box27773_13_gram40_run0 :=
  box27773_13_gram40_run0_eq

def box27773_13_gram40 : Tree 12 := .close 22 0x21747154427375437532713273a8a352a2818271a7214350a26571547532a621a32173215321425052103210
private theorem box27773_13_gram40_checked : box27773_13_gram40.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram40_run (by decide +kernel)

private def box27773_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram39_right.bind (run row27773Orientation.signs 30 0x21a8a253a382a352a15282a1a28182717154a1527532813282a1a28173a8a352a152813282a1a2818271a721a321a26571547532a621732152103210))).map Grid.toRows)
private def box27773_13_gram41_run0 : Option (Grid 12) := box27773_13_gram41_run0Rows.map Grid.ofRows
private theorem box27773_13_gram41_run0_eq : (box27773_13_gram39_right.bind (run row27773Orientation.signs 30 0x21a8a253a382a352a15282a1a28182717154a1527532813282a1a28173a8a352a152813282a1a2818271a721a321a26571547532a621732152103210)) = box27773_13_gram41_run0 := by decide +kernel

private theorem box27773_13_gram41_run : box27773_13_gram39_right.bind (run row27773Orientation.signs 30 0x21a8a253a382a352a15282a1a28182717154a1527532813282a1a28173a8a352a152813282a1a2818271a721a321a26571547532a621732152103210) = box27773_13_gram41_run0 :=
  box27773_13_gram41_run0_eq

def box27773_13_gram41 : Tree 12 := .close 30 0x21a8a253a382a352a15282a1a28182717154a1527532813282a1a28173a8a352a152813282a1a2818271a721a321a26571547532a621732152103210
private theorem box27773_13_gram41_checked : box27773_13_gram41.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram41_run (by decide +kernel)

def box27773_13_gram39 : Tree 12 := .split 6 0xa281a2656152405153105210 1 2 (67638072388190) box27773_13_gram40 box27773_13_gram41
private theorem box27773_13_gram39_checked : box27773_13_gram39.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram39_run box27773_13_gram39_left_eq box27773_13_gram39_right_eq box27773_13_gram40_checked box27773_13_gram41_checked

def box27773_13_gram35 : Tree 12 := .split 2 0xa2878271 0 5 (109242110007976) box27773_13_gram36 box27773_13_gram39
private theorem box27773_13_gram35_checked : box27773_13_gram35.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram35_run box27773_13_gram35_left_eq box27773_13_gram35_right_eq box27773_13_gram36_checked box27773_13_gram39_checked

private def box27773_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram34_right.bind (run row27773Orientation.signs 17 0xa281a08381328032a321a265a621a265a281a2876152827142518231732152103210))).map Grid.toRows)
private def box27773_13_gram42_run0 : Option (Grid 12) := box27773_13_gram42_run0Rows.map Grid.ofRows
private theorem box27773_13_gram42_run0_eq : (box27773_13_gram34_right.bind (run row27773Orientation.signs 17 0xa281a08381328032a321a265a621a265a281a2876152827142518231732152103210)) = box27773_13_gram42_run0 := by decide +kernel

private theorem box27773_13_gram42_run : box27773_13_gram34_right.bind (run row27773Orientation.signs 17 0xa281a08381328032a321a265a621a265a281a2876152827142518231732152103210) = box27773_13_gram42_run0 :=
  box27773_13_gram42_run0_eq

private def box27773_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram42_run0 0 0 0 5 (109242110007976) false).map Grid.toRows)
private def box27773_13_gram42_left : Option (Grid 12) := box27773_13_gram42_leftRows.map Grid.ofRows
private theorem box27773_13_gram42_left_eq : splitChild? row27773Orientation.signs box27773_13_gram42_run0 0 0 0 5 (109242110007976) false = box27773_13_gram42_left := by decide +kernel

private def box27773_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram42_run0 0 0 0 5 (109242110007976) true).map Grid.toRows)
private def box27773_13_gram42_right : Option (Grid 12) := box27773_13_gram42_rightRows.map Grid.ofRows
private theorem box27773_13_gram42_right_eq : splitChild? row27773Orientation.signs box27773_13_gram42_run0 0 0 0 5 (109242110007976) true = box27773_13_gram42_right := by decide +kernel

private def box27773_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram42_left.bind (run row27773Orientation.signs 32 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b0649253905382a1b4a09650a45096409540b064a0839053b062a321b4a0a4506450635043509540a265a065b264b06490536052604275324051423143509540853053105210))).map Grid.toRows)
private def box27773_13_gram43_run0 : Option (Grid 12) := box27773_13_gram43_run0Rows.map Grid.ofRows
private theorem box27773_13_gram43_run0_eq : (box27773_13_gram42_left.bind (run row27773Orientation.signs 32 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b0649253905382a1b4a09650a45096409540b064a0839053b062a321b4a0a4506450635043509540a265a065b264b06490536052604275324051423143509540853053105210)) = box27773_13_gram43_run0 := by decide +kernel

private def box27773_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram43_run0.bind (run row27773Orientation.signs 32 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b06492539053))).map Grid.toRows)
private def box27773_13_gram43_run32 : Option (Grid 12) := box27773_13_gram43_run32Rows.map Grid.ofRows
private theorem box27773_13_gram43_run32_eq : (box27773_13_gram43_run0.bind (run row27773Orientation.signs 32 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b06492539053)) = box27773_13_gram43_run32 := by decide +kernel

private def box27773_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram43_run32.bind (run row27773Orientation.signs 32 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b593987397539053))).map Grid.toRows)
private def box27773_13_gram43_run64 : Option (Grid 12) := box27773_13_gram43_run64Rows.map Grid.ofRows
private theorem box27773_13_gram43_run64_eq : (box27773_13_gram43_run32.bind (run row27773Orientation.signs 32 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b593987397539053)) = box27773_13_gram43_run64 := by decide +kernel

private def box27773_13_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram43_run64.bind (run row27773Orientation.signs 6 0x50baa09898a5b06498638653))).map Grid.toRows)
private def box27773_13_gram43_run96 : Option (Grid 12) := box27773_13_gram43_run96Rows.map Grid.ofRows
private theorem box27773_13_gram43_run96_eq : (box27773_13_gram43_run64.bind (run row27773Orientation.signs 6 0x50baa09898a5b06498638653)) = box27773_13_gram43_run96 := by decide +kernel

private theorem box27773_13_gram43_run : box27773_13_gram42_left.bind (run row27773Orientation.signs 102 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b0649253905382a1b4a09650a45096409540b064a0839053b062a321b4a0a4506450635043509540a265a065b264b06490536052604275324051423143509540853053105210) = box27773_13_gram43_run96 :=
  run_from_eq row27773Orientation.signs 32 70 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b0649253905382a1b4a09650a45096409540b064a0839053b062a321b4a0a4506450635043509540a265a065b264b06490536052604275324051423143509540853053105210 box27773_13_gram43_run0_eq (run_from_eq row27773Orientation.signs 32 38 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b06492539053 box27773_13_gram43_run32_eq (run_from_eq row27773Orientation.signs 32 6 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b593987397539053 box27773_13_gram43_run64_eq (box27773_13_gram43_run96_eq)))

def box27773_13_gram43 : Tree 12 := .close 102 0x50baa09898a5b064986386536352853282a1a9b0b490954063b986a5a265b06596b4b593a08352639053b043b0528532813282a1a321b49096506450954063b9b364b064b5939873975390536053b243b342a281b4909650954063b9b29696b4b0649053b3428132b49096509540b296b065b064b59392539053b342b490965096409540b296b0649253905382a1b4a09650a45096409540b064a0839053b062a321b4a0a4506450635043509540a265a065b264b06490536052604275324051423143509540853053105210
private theorem box27773_13_gram43_checked : box27773_13_gram43.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram43_run (by decide +kernel)

private def box27773_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram42_right.bind (run row27773Orientation.signs 20 0x9053813282a1b4a09540b0649053a450645043509540a265a065b264605260424251405153105210))).map Grid.toRows)
private def box27773_13_gram44_run0 : Option (Grid 12) := box27773_13_gram44_run0Rows.map Grid.ofRows
private theorem box27773_13_gram44_run0_eq : (box27773_13_gram42_right.bind (run row27773Orientation.signs 20 0x9053813282a1b4a09540b0649053a450645043509540a265a065b264605260424251405153105210)) = box27773_13_gram44_run0 := by decide +kernel

private theorem box27773_13_gram44_run : box27773_13_gram42_right.bind (run row27773Orientation.signs 20 0x9053813282a1b4a09540b0649053a450645043509540a265a065b264605260424251405153105210) = box27773_13_gram44_run0 :=
  box27773_13_gram44_run0_eq

private def box27773_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram44_run0 0 0 1 2 (83620384502535) false).map Grid.toRows)
private def box27773_13_gram44_left : Option (Grid 12) := box27773_13_gram44_leftRows.map Grid.ofRows
private theorem box27773_13_gram44_left_eq : splitChild? row27773Orientation.signs box27773_13_gram44_run0 0 0 1 2 (83620384502535) false = box27773_13_gram44_left := by decide +kernel

private def box27773_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram44_run0 0 0 1 2 (83620384502535) true).map Grid.toRows)
private def box27773_13_gram44_right : Option (Grid 12) := box27773_13_gram44_rightRows.map Grid.ofRows
private theorem box27773_13_gram44_right_eq : splitChild? row27773Orientation.signs box27773_13_gram44_run0 0 0 1 2 (83620384502535) true = box27773_13_gram44_right := by decide +kernel

private def box27773_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram44_left.bind (run row27773Orientation.signs 32 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065b064b593b243b362b342b49063b9b5a6b296b064b243b062b342a6216321b490965064509640a265b264b0649253b062615260526042a2814251823152103210))).map Grid.toRows)
private def box27773_13_gram45_run0 : Option (Grid 12) := box27773_13_gram45_run0Rows.map Grid.ofRows
private theorem box27773_13_gram45_run0_eq : (box27773_13_gram44_left.bind (run row27773Orientation.signs 32 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065b064b593b243b362b342b49063b9b5a6b296b064b243b062b342a6216321b490965064509640a265b264b0649253b062615260526042a2814251823152103210)) = box27773_13_gram45_run0 := by decide +kernel

private def box27773_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram45_run0.bind (run row27773Orientation.signs 20 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065))).map Grid.toRows)
private def box27773_13_gram45_run32 : Option (Grid 12) := box27773_13_gram45_run32Rows.map Grid.ofRows
private theorem box27773_13_gram45_run32_eq : (box27773_13_gram45_run0.bind (run row27773Orientation.signs 20 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065)) = box27773_13_gram45_run32 := by decide +kernel

private theorem box27773_13_gram45_run : box27773_13_gram44_left.bind (run row27773Orientation.signs 52 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065b064b593b243b362b342b49063b9b5a6b296b064b243b062b342a6216321b490965064509640a265b264b0649253b062615260526042a2814251823152103210) = box27773_13_gram45_run32 :=
  run_from_eq row27773Orientation.signs 32 20 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065b064b593b243b362b342b49063b9b5a6b296b064b243b062b342a6216321b490965064509640a265b264b0649253b062615260526042a2814251823152103210 box27773_13_gram45_run0_eq (box27773_13_gram45_run32_eq)

def box27773_13_gram45 : Tree 12 := .close 52 0xb653b562b3626352b532532163b952b6b26596b4b5935263b243b562b362b49063b9b365b265b065b064b593b243b362b342b49063b9b5a6b296b064b243b062b342a6216321b490965064509640a265b264b0649253b062615260526042a2814251823152103210
private theorem box27773_13_gram45_checked : box27773_13_gram45.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram45_run (by decide +kernel)

private def box27773_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram44_right.bind (run row27773Orientation.signs 32 0x804384a2a432843142314370a4507350754070a880a3a083a382a732813282a1a781a321a265a0657094975360526042753281327132a28142518231a621732152103210))).map Grid.toRows)
private def box27773_13_gram46_run0 : Option (Grid 12) := box27773_13_gram46_run0Rows.map Grid.ofRows
private theorem box27773_13_gram46_run0_eq : (box27773_13_gram44_right.bind (run row27773Orientation.signs 32 0x804384a2a432843142314370a4507350754070a880a3a083a382a732813282a1a781a321a265a0657094975360526042753281327132a28142518231a621732152103210)) = box27773_13_gram46_run0 := by decide +kernel

private def box27773_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram46_run0.bind (run row27773Orientation.signs 2 0x804384a2))).map Grid.toRows)
private def box27773_13_gram46_run32 : Option (Grid 12) := box27773_13_gram46_run32Rows.map Grid.ofRows
private theorem box27773_13_gram46_run32_eq : (box27773_13_gram46_run0.bind (run row27773Orientation.signs 2 0x804384a2)) = box27773_13_gram46_run32 := by decide +kernel

private theorem box27773_13_gram46_run : box27773_13_gram44_right.bind (run row27773Orientation.signs 34 0x804384a2a432843142314370a4507350754070a880a3a083a382a732813282a1a781a321a265a0657094975360526042753281327132a28142518231a621732152103210) = box27773_13_gram46_run32 :=
  run_from_eq row27773Orientation.signs 32 2 0x804384a2a432843142314370a4507350754070a880a3a083a382a732813282a1a781a321a265a0657094975360526042753281327132a28142518231a621732152103210 box27773_13_gram46_run0_eq (box27773_13_gram46_run32_eq)

def box27773_13_gram46 : Tree 12 := .close 34 0x804384a2a432843142314370a4507350754070a880a3a083a382a732813282a1a781a321a265a0657094975360526042753281327132a28142518231a621732152103210
private theorem box27773_13_gram46_checked : box27773_13_gram46.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram46_run (by decide +kernel)

def box27773_13_gram44 : Tree 12 := .split 20 0x9053813282a1b4a09540b0649053a450645043509540a265a065b264605260424251405153105210 1 2 (83620384502535) box27773_13_gram45 box27773_13_gram46
private theorem box27773_13_gram44_checked : box27773_13_gram44.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram44_run box27773_13_gram44_left_eq box27773_13_gram44_right_eq box27773_13_gram45_checked box27773_13_gram46_checked

def box27773_13_gram42 : Tree 12 := .split 17 0xa281a08381328032a321a265a621a265a281a2876152827142518231732152103210 0 5 (109242110007976) box27773_13_gram43 box27773_13_gram44
private theorem box27773_13_gram42_checked : box27773_13_gram42.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram42_run box27773_13_gram42_left_eq box27773_13_gram42_right_eq box27773_13_gram43_checked box27773_13_gram44_checked

def box27773_13_gram34 : Tree 12 := .split 5 0x90539540905340515310 1 2 (75629228445363) box27773_13_gram35 box27773_13_gram42
theorem box27773_13_gram34_checked : box27773_13_gram34.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram34_run box27773_13_gram34_left_eq box27773_13_gram34_right_eq box27773_13_gram35_checked box27773_13_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
