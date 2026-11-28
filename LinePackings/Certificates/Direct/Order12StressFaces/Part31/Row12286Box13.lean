module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12286_13_start : Option (Grid 12) := box12286_13_startRows.map Grid.ofRows
private theorem box12286_13_start_eq : (some (angleStart row12286Pattern row12286Cuts (208590549928640, 208959985835573))) = box12286_13_start := by decide +kernel

private def box12286_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_start.bind (run row12286Orientation.signs 2 0x74b9b397))).map Grid.toRows)
private def box12286_13_gram0_run0 : Option (Grid 12) := box12286_13_gram0_run0Rows.map Grid.ofRows
private theorem box12286_13_gram0_run0_eq : (box12286_13_start.bind (run row12286Orientation.signs 2 0x74b9b397)) = box12286_13_gram0_run0 := by decide +kernel

private theorem box12286_13_gram0_run : box12286_13_start.bind (run row12286Orientation.signs 2 0x74b9b397) = box12286_13_gram0_run0 :=
  box12286_13_gram0_run0_eq

private def box12286_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram0_run0 0 0 6 11 (-112462043832959) false).map Grid.toRows)
private def box12286_13_gram0_left : Option (Grid 12) := box12286_13_gram0_leftRows.map Grid.ofRows
private theorem box12286_13_gram0_left_eq : splitChild? row12286Orientation.signs box12286_13_gram0_run0 0 0 6 11 (-112462043832959) false = box12286_13_gram0_left := by decide +kernel

private def box12286_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram0_run0 0 0 6 11 (-112462043832959) true).map Grid.toRows)
private def box12286_13_gram0_right : Option (Grid 12) := box12286_13_gram0_rightRows.map Grid.ofRows
private theorem box12286_13_gram0_right_eq : splitChild? row12286Orientation.signs box12286_13_gram0_run0 0 0 6 11 (-112462043832959) true = box12286_13_gram0_right := by decide +kernel

private def box12286_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9))).map Grid.toRows)
private def box12286_13_gram1_run0 : Option (Grid 12) := box12286_13_gram1_run0Rows.map Grid.ofRows
private theorem box12286_13_gram1_run0_eq : (box12286_13_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9)) = box12286_13_gram1_run0 := by decide +kernel

private theorem box12286_13_gram1_run : box12286_13_gram0_left.bind (run row12286Orientation.signs 2 0x64ba64b9) = box12286_13_gram1_run0 :=
  box12286_13_gram1_run0_eq

private def box12286_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram1_run0 0 0 5 6 (95146800271293) false).map Grid.toRows)
private def box12286_13_gram1_left : Option (Grid 12) := box12286_13_gram1_leftRows.map Grid.ofRows
private theorem box12286_13_gram1_left_eq : splitChild? row12286Orientation.signs box12286_13_gram1_run0 0 0 5 6 (95146800271293) false = box12286_13_gram1_left := by decide +kernel

private def box12286_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram1_run0 0 0 5 6 (95146800271293) true).map Grid.toRows)
private def box12286_13_gram1_right : Option (Grid 12) := box12286_13_gram1_rightRows.map Grid.ofRows
private theorem box12286_13_gram1_right_eq : splitChild? row12286Orientation.signs box12286_13_gram1_run0 0 0 5 6 (95146800271293) true = box12286_13_gram1_right := by decide +kernel

private def box12286_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram1_left.bind (run row12286Orientation.signs 29 0x2130321021303210213032102130321021306082508250623260512032104296869565826082506286958295b685926565826082829592656582))).map Grid.toRows)
private def box12286_13_gram2_run0 : Option (Grid 12) := box12286_13_gram2_run0Rows.map Grid.ofRows
private theorem box12286_13_gram2_run0_eq : (box12286_13_gram1_left.bind (run row12286Orientation.signs 29 0x2130321021303210213032102130321021306082508250623260512032104296869565826082506286958295b685926565826082829592656582)) = box12286_13_gram2_run0 := by decide +kernel

private theorem box12286_13_gram2_run : box12286_13_gram1_left.bind (run row12286Orientation.signs 29 0x2130321021303210213032102130321021306082508250623260512032104296869565826082506286958295b685926565826082829592656582) = box12286_13_gram2_run0 :=
  box12286_13_gram2_run0_eq

private def box12286_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram2_run0 0 0 6 11 (-135865633835587) false).map Grid.toRows)
private def box12286_13_gram2_left : Option (Grid 12) := box12286_13_gram2_leftRows.map Grid.ofRows
private theorem box12286_13_gram2_left_eq : splitChild? row12286Orientation.signs box12286_13_gram2_run0 0 0 6 11 (-135865633835587) false = box12286_13_gram2_left := by decide +kernel

private def box12286_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram2_run0 0 0 6 11 (-135865633835587) true).map Grid.toRows)
private def box12286_13_gram2_right : Option (Grid 12) := box12286_13_gram2_rightRows.map Grid.ofRows
private theorem box12286_13_gram2_right_eq : splitChild? row12286Orientation.signs box12286_13_gram2_run0 0 0 6 11 (-135865633835587) true = box12286_13_gram2_right := by decide +kernel

private def box12286_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram2_left.bind (run row12286Orientation.signs 12 0x61545142429661a45164a172613064ba64b963b7a7b672b6))).map Grid.toRows)
private def box12286_13_gram3_run0 : Option (Grid 12) := box12286_13_gram3_run0Rows.map Grid.ofRows
private theorem box12286_13_gram3_run0_eq : (box12286_13_gram2_left.bind (run row12286Orientation.signs 12 0x61545142429661a45164a172613064ba64b963b7a7b672b6)) = box12286_13_gram3_run0 := by decide +kernel

private theorem box12286_13_gram3_run : box12286_13_gram2_left.bind (run row12286Orientation.signs 12 0x61545142429661a45164a172613064ba64b963b7a7b672b6) = box12286_13_gram3_run0 :=
  box12286_13_gram3_run0_eq

def box12286_13_gram3 : Tree 12 := .close 12 0x61545142429661a45164a172613064ba64b963b7a7b672b6
private theorem box12286_13_gram3_checked : box12286_13_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram3_run (by decide +kernel)

private def box12286_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram2_right.bind (run row12286Orientation.signs 11 0x4051517475a674a6a7b6a5b672b65142213063203210))).map Grid.toRows)
private def box12286_13_gram4_run0 : Option (Grid 12) := box12286_13_gram4_run0Rows.map Grid.ofRows
private theorem box12286_13_gram4_run0_eq : (box12286_13_gram2_right.bind (run row12286Orientation.signs 11 0x4051517475a674a6a7b6a5b672b65142213063203210)) = box12286_13_gram4_run0 := by decide +kernel

private theorem box12286_13_gram4_run : box12286_13_gram2_right.bind (run row12286Orientation.signs 11 0x4051517475a674a6a7b6a5b672b65142213063203210) = box12286_13_gram4_run0 :=
  box12286_13_gram4_run0_eq

private def box12286_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram4_run0 0 0 5 6 (77688057975396) false).map Grid.toRows)
private def box12286_13_gram4_left : Option (Grid 12) := box12286_13_gram4_leftRows.map Grid.ofRows
private theorem box12286_13_gram4_left_eq : splitChild? row12286Orientation.signs box12286_13_gram4_run0 0 0 5 6 (77688057975396) false = box12286_13_gram4_left := by decide +kernel

private def box12286_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram4_run0 0 0 5 6 (77688057975396) true).map Grid.toRows)
private def box12286_13_gram4_right : Option (Grid 12) := box12286_13_gram4_rightRows.map Grid.ofRows
private theorem box12286_13_gram4_right_eq : splitChild? row12286Orientation.signs box12286_13_gram4_run0 0 0 5 6 (77688057975396) true = box12286_13_gram4_right := by decide +kernel

private def box12286_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram4_left.bind (run row12286Orientation.signs 32 0xa210a176a0767065217472546154745375436082a1425142a042427172617451645140315360613021306320431075b674a64296409664958295926561a45174658260825082a1729052a142514242717261402132606130632075b674a642965086649582959265608250628652))).map Grid.toRows)
private def box12286_13_gram5_run0 : Option (Grid 12) := box12286_13_gram5_run0Rows.map Grid.ofRows
private theorem box12286_13_gram5_run0_eq : (box12286_13_gram4_left.bind (run row12286Orientation.signs 32 0xa210a176a0767065217472546154745375436082a1425142a042427172617451645140315360613021306320431075b674a64296409664958295926561a45174658260825082a1729052a142514242717261402132606130632075b674a642965086649582959265608250628652)) = box12286_13_gram5_run0 := by decide +kernel

private def box12286_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram5_run0.bind (run row12286Orientation.signs 23 0xa210a176a0767065217472546154745375436082a1425142a0424271726174516451403153606130213063204310))).map Grid.toRows)
private def box12286_13_gram5_run32 : Option (Grid 12) := box12286_13_gram5_run32Rows.map Grid.ofRows
private theorem box12286_13_gram5_run32_eq : (box12286_13_gram5_run0.bind (run row12286Orientation.signs 23 0xa210a176a0767065217472546154745375436082a1425142a0424271726174516451403153606130213063204310)) = box12286_13_gram5_run32 := by decide +kernel

private theorem box12286_13_gram5_run : box12286_13_gram4_left.bind (run row12286Orientation.signs 55 0xa210a176a0767065217472546154745375436082a1425142a042427172617451645140315360613021306320431075b674a64296409664958295926561a45174658260825082a1729052a142514242717261402132606130632075b674a642965086649582959265608250628652) = box12286_13_gram5_run32 :=
  run_from_eq row12286Orientation.signs 32 23 0xa210a176a0767065217472546154745375436082a1425142a042427172617451645140315360613021306320431075b674a64296409664958295926561a45174658260825082a1729052a142514242717261402132606130632075b674a642965086649582959265608250628652 box12286_13_gram5_run0_eq (box12286_13_gram5_run32_eq)

def box12286_13_gram5 : Tree 12 := .close 55 0xa210a176a0767065217472546154745375436082a1425142a042427172617451645140315360613021306320431075b674a64296409664958295926561a45174658260825082a1729052a142514242717261402132606130632075b674a642965086649582959265608250628652
private theorem box12286_13_gram5_checked : box12286_13_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram5_run (by decide +kernel)

private def box12286_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram4_right.bind (run row12286Orientation.signs 32 0x3041437575434052431074a64296538643756452405242714031213063204310321074a653864265745364824271403121306320431032104375745340524271425140312130431053864065514272614251403132606130632043105086437584654265406551746082508251424031431075b674a6538650868695649582959265426540655360))).map Grid.toRows)
private def box12286_13_gram6_run0 : Option (Grid 12) := box12286_13_gram6_run0Rows.map Grid.ofRows
private theorem box12286_13_gram6_run0_eq : (box12286_13_gram4_right.bind (run row12286Orientation.signs 32 0x3041437575434052431074a64296538643756452405242714031213063204310321074a653864265745364824271403121306320431032104375745340524271425140312130431053864065514272614251403132606130632043105086437584654265406551746082508251424031431075b674a6538650868695649582959265426540655360)) = box12286_13_gram6_run0 := by decide +kernel

private def box12286_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram6_run0.bind (run row12286Orientation.signs 32 0x3041437575434052431074a64296538643756452405242714031213063204310321074a6538642657453648242714031213063204310321043757453405242714251403121304310))).map Grid.toRows)
private def box12286_13_gram6_run32 : Option (Grid 12) := box12286_13_gram6_run32Rows.map Grid.ofRows
private theorem box12286_13_gram6_run32_eq : (box12286_13_gram6_run0.bind (run row12286Orientation.signs 32 0x3041437575434052431074a64296538643756452405242714031213063204310321074a6538642657453648242714031213063204310321043757453405242714251403121304310)) = box12286_13_gram6_run32 := by decide +kernel

private def box12286_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram6_run32.bind (run row12286Orientation.signs 4 0x3041437575434052))).map Grid.toRows)
private def box12286_13_gram6_run64 : Option (Grid 12) := box12286_13_gram6_run64Rows.map Grid.ofRows
private theorem box12286_13_gram6_run64_eq : (box12286_13_gram6_run32.bind (run row12286Orientation.signs 4 0x3041437575434052)) = box12286_13_gram6_run64 := by decide +kernel

private theorem box12286_13_gram6_run : box12286_13_gram4_right.bind (run row12286Orientation.signs 68 0x3041437575434052431074a64296538643756452405242714031213063204310321074a653864265745364824271403121306320431032104375745340524271425140312130431053864065514272614251403132606130632043105086437584654265406551746082508251424031431075b674a6538650868695649582959265426540655360) = box12286_13_gram6_run64 :=
  run_from_eq row12286Orientation.signs 32 36 0x3041437575434052431074a64296538643756452405242714031213063204310321074a653864265745364824271403121306320431032104375745340524271425140312130431053864065514272614251403132606130632043105086437584654265406551746082508251424031431075b674a6538650868695649582959265426540655360 box12286_13_gram6_run0_eq (run_from_eq row12286Orientation.signs 32 4 0x3041437575434052431074a64296538643756452405242714031213063204310321074a6538642657453648242714031213063204310321043757453405242714251403121304310 box12286_13_gram6_run32_eq (box12286_13_gram6_run64_eq))

def box12286_13_gram6 : Tree 12 := .close 68 0x3041437575434052431074a64296538643756452405242714031213063204310321074a653864265745364824271403121306320431032104375745340524271425140312130431053864065514272614251403132606130632043105086437584654265406551746082508251424031431075b674a6538650868695649582959265426540655360
private theorem box12286_13_gram6_checked : box12286_13_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram6_run (by decide +kernel)

def box12286_13_gram4 : Tree 12 := .split 11 0x4051517475a674a6a7b6a5b672b65142213063203210 5 6 (77688057975396) box12286_13_gram5 box12286_13_gram6
private theorem box12286_13_gram4_checked : box12286_13_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram4_run box12286_13_gram4_left_eq box12286_13_gram4_right_eq box12286_13_gram5_checked box12286_13_gram6_checked

def box12286_13_gram2 : Tree 12 := .split 29 0x2130321021303210213032102130321021306082508250623260512032104296869565826082506286958295b685926565826082829592656582 6 11 (-135865633835587) box12286_13_gram3 box12286_13_gram4
private theorem box12286_13_gram2_checked : box12286_13_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram2_run box12286_13_gram2_left_eq box12286_13_gram2_right_eq box12286_13_gram3_checked box12286_13_gram4_checked

private def box12286_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram1_right.bind (run row12286Orientation.signs 1 0xb065))).map Grid.toRows)
private def box12286_13_gram7_run0 : Option (Grid 12) := box12286_13_gram7_run0Rows.map Grid.ofRows
private theorem box12286_13_gram7_run0_eq : (box12286_13_gram1_right.bind (run row12286Orientation.signs 1 0xb065)) = box12286_13_gram7_run0 := by decide +kernel

private theorem box12286_13_gram7_run : box12286_13_gram1_right.bind (run row12286Orientation.signs 1 0xb065) = box12286_13_gram7_run0 :=
  box12286_13_gram7_run0_eq

def box12286_13_gram7 : Tree 12 := .close 1 0xb065
private theorem box12286_13_gram7_checked : box12286_13_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram7_run (by decide +kernel)

def box12286_13_gram1 : Tree 12 := .split 2 0x64ba64b9 5 6 (95146800271293) box12286_13_gram2 box12286_13_gram7
private theorem box12286_13_gram1_checked : box12286_13_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram1_run box12286_13_gram1_left_eq box12286_13_gram1_right_eq box12286_13_gram2_checked box12286_13_gram7_checked

private theorem box12286_13_gram8_run : box12286_13_gram0_right.bind (run row12286Orientation.signs 0 0x0) = box12286_13_gram0_right :=
  run_from_zero row12286Orientation.signs 0 box12286_13_gram0_right

private def box12286_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram0_right 0 0 5 6 (129449587584145) false).map Grid.toRows)
private def box12286_13_gram8_left : Option (Grid 12) := box12286_13_gram8_leftRows.map Grid.ofRows
private theorem box12286_13_gram8_left_eq : splitChild? row12286Orientation.signs box12286_13_gram0_right 0 0 5 6 (129449587584145) false = box12286_13_gram8_left := by decide +kernel

private def box12286_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram0_right 0 0 5 6 (129449587584145) true).map Grid.toRows)
private def box12286_13_gram8_right : Option (Grid 12) := box12286_13_gram8_rightRows.map Grid.ofRows
private theorem box12286_13_gram8_right_eq : splitChild? row12286Orientation.signs box12286_13_gram0_right 0 0 5 6 (129449587584145) true = box12286_13_gram8_right := by decide +kernel

private theorem box12286_13_gram9_run : box12286_13_gram8_left.bind (run row12286Orientation.signs 0 0x0) = box12286_13_gram8_left :=
  run_from_zero row12286Orientation.signs 0 box12286_13_gram8_left

private def box12286_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram8_left 0 0 6 11 (-70072167967644) false).map Grid.toRows)
private def box12286_13_gram9_left : Option (Grid 12) := box12286_13_gram9_leftRows.map Grid.ofRows
private theorem box12286_13_gram9_left_eq : splitChild? row12286Orientation.signs box12286_13_gram8_left 0 0 6 11 (-70072167967644) false = box12286_13_gram9_left := by decide +kernel

private def box12286_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram8_left 0 0 6 11 (-70072167967644) true).map Grid.toRows)
private def box12286_13_gram9_right : Option (Grid 12) := box12286_13_gram9_rightRows.map Grid.ofRows
private theorem box12286_13_gram9_right_eq : splitChild? row12286Orientation.signs box12286_13_gram8_left 0 0 6 11 (-70072167967644) true = box12286_13_gram9_right := by decide +kernel

private theorem box12286_13_gram10_run : box12286_13_gram9_left.bind (run row12286Orientation.signs 0 0x0) = box12286_13_gram9_left :=
  run_from_zero row12286Orientation.signs 0 box12286_13_gram9_left

private def box12286_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram9_left 0 0 5 6 (92805343770032) false).map Grid.toRows)
private def box12286_13_gram10_left : Option (Grid 12) := box12286_13_gram10_leftRows.map Grid.ofRows
private theorem box12286_13_gram10_left_eq : splitChild? row12286Orientation.signs box12286_13_gram9_left 0 0 5 6 (92805343770032) false = box12286_13_gram10_left := by decide +kernel

private def box12286_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram9_left 0 0 5 6 (92805343770032) true).map Grid.toRows)
private def box12286_13_gram10_right : Option (Grid 12) := box12286_13_gram10_rightRows.map Grid.ofRows
private theorem box12286_13_gram10_right_eq : splitChild? row12286Orientation.signs box12286_13_gram9_left 0 0 5 6 (92805343770032) true = box12286_13_gram10_right := by decide +kernel

private def box12286_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram10_left.bind (run row12286Orientation.signs 21 0x21303210213032102130321021306582608232608295926565826082a0625062b0528295926560828652))).map Grid.toRows)
private def box12286_13_gram11_run0 : Option (Grid 12) := box12286_13_gram11_run0Rows.map Grid.ofRows
private theorem box12286_13_gram11_run0_eq : (box12286_13_gram10_left.bind (run row12286Orientation.signs 21 0x21303210213032102130321021306582608232608295926565826082a0625062b0528295926560828652)) = box12286_13_gram11_run0 := by decide +kernel

private theorem box12286_13_gram11_run : box12286_13_gram10_left.bind (run row12286Orientation.signs 21 0x21303210213032102130321021306582608232608295926565826082a0625062b0528295926560828652) = box12286_13_gram11_run0 :=
  box12286_13_gram11_run0_eq

private def box12286_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram11_run0 0 0 6 11 (-91267105900302) false).map Grid.toRows)
private def box12286_13_gram11_left : Option (Grid 12) := box12286_13_gram11_leftRows.map Grid.ofRows
private theorem box12286_13_gram11_left_eq : splitChild? row12286Orientation.signs box12286_13_gram11_run0 0 0 6 11 (-91267105900302) false = box12286_13_gram11_left := by decide +kernel

private def box12286_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram11_run0 0 0 6 11 (-91267105900302) true).map Grid.toRows)
private def box12286_13_gram11_right : Option (Grid 12) := box12286_13_gram11_rightRows.map Grid.ofRows
private theorem box12286_13_gram11_right_eq : splitChild? row12286Orientation.signs box12286_13_gram11_run0 0 0 6 11 (-91267105900302) true = box12286_13_gram11_right := by decide +kernel

private def box12286_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram11_left.bind (run row12286Orientation.signs 2 0xa7b63210))).map Grid.toRows)
private def box12286_13_gram12_run0 : Option (Grid 12) := box12286_13_gram12_run0Rows.map Grid.ofRows
private theorem box12286_13_gram12_run0_eq : (box12286_13_gram11_left.bind (run row12286Orientation.signs 2 0xa7b63210)) = box12286_13_gram12_run0 := by decide +kernel

private theorem box12286_13_gram12_run : box12286_13_gram11_left.bind (run row12286Orientation.signs 2 0xa7b63210) = box12286_13_gram12_run0 :=
  box12286_13_gram12_run0_eq

private def box12286_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram12_run0 0 0 5 6 (76784227379504) false).map Grid.toRows)
private def box12286_13_gram12_left : Option (Grid 12) := box12286_13_gram12_leftRows.map Grid.ofRows
private theorem box12286_13_gram12_left_eq : splitChild? row12286Orientation.signs box12286_13_gram12_run0 0 0 5 6 (76784227379504) false = box12286_13_gram12_left := by decide +kernel

private def box12286_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram12_run0 0 0 5 6 (76784227379504) true).map Grid.toRows)
private def box12286_13_gram12_right : Option (Grid 12) := box12286_13_gram12_rightRows.map Grid.ofRows
private theorem box12286_13_gram12_right_eq : splitChild? row12286Orientation.signs box12286_13_gram12_run0 0 0 5 6 (76784227379504) true = box12286_13_gram12_right := by decide +kernel

private def box12286_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram12_left.bind (run row12286Orientation.signs 32 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b674a64096829592656354658260825082905240315360326021304310409664958295926565826082508290524021326042965086649582959265608250628652))).map Grid.toRows)
private def box12286_13_gram13_run0 : Option (Grid 12) := box12286_13_gram13_run0Rows.map Grid.ofRows
private theorem box12286_13_gram13_run0_eq : (box12286_13_gram12_left.bind (run row12286Orientation.signs 32 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b674a64096829592656354658260825082905240315360326021304310409664958295926565826082508290524021326042965086649582959265608250628652)) = box12286_13_gram13_run0 := by decide +kernel

private def box12286_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram13_run0.bind (run row12286Orientation.signs 32 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b6))).map Grid.toRows)
private def box12286_13_gram13_run32 : Option (Grid 12) := box12286_13_gram13_run32Rows.map Grid.ofRows
private theorem box12286_13_gram13_run32_eq : (box12286_13_gram13_run0.bind (run row12286Orientation.signs 32 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b6)) = box12286_13_gram13_run32 := by decide +kernel

private def box12286_13_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram13_run32.bind (run row12286Orientation.signs 12 0x304143b7b4a674a6b3a6409663547453a342427172614251))).map Grid.toRows)
private def box12286_13_gram13_run64 : Option (Grid 12) := box12286_13_gram13_run64Rows.map Grid.ofRows
private theorem box12286_13_gram13_run64_eq : (box12286_13_gram13_run32.bind (run row12286Orientation.signs 12 0x304143b7b4a674a6b3a6409663547453a342427172614251)) = box12286_13_gram13_run64 := by decide +kernel

private theorem box12286_13_gram13_run : box12286_13_gram12_left.bind (run row12286Orientation.signs 76 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b674a64096829592656354658260825082905240315360326021304310409664958295926565826082508290524021326042965086649582959265608250628652) = box12286_13_gram13_run64 :=
  run_from_eq row12286Orientation.signs 32 44 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b674a64096829592656354658260825082905240315360326021304310409664958295926565826082508290524021326042965086649582959265608250628652 box12286_13_gram13_run0_eq (run_from_eq row12286Orientation.signs 32 12 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b6 box12286_13_gram13_run32_eq (box12286_13_gram13_run64_eq))

def box12286_13_gram13 : Tree 12 := .close 76 0x304143b7b4a674a6b3a6409663547453a34242717261425164903260643061302130632051204310321074a64296409653863286b376a37672656354745364537543658260829052514240315360213063204310321075b674a64096829592656354658260825082905240315360326021304310409664958295926565826082508290524021326042965086649582959265608250628652
private theorem box12286_13_gram13_checked : box12286_13_gram13.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram13_run (by decide +kernel)

private def box12286_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram12_right.bind (run row12286Orientation.signs 16 0x6130632032102130326051204065608250829052508686956495829592655360))).map Grid.toRows)
private def box12286_13_gram14_run0 : Option (Grid 12) := box12286_13_gram14_run0Rows.map Grid.ofRows
private theorem box12286_13_gram14_run0_eq : (box12286_13_gram12_right.bind (run row12286Orientation.signs 16 0x6130632032102130326051204065608250829052508686956495829592655360)) = box12286_13_gram14_run0 := by decide +kernel

private theorem box12286_13_gram14_run : box12286_13_gram12_right.bind (run row12286Orientation.signs 16 0x6130632032102130326051204065608250829052508686956495829592655360) = box12286_13_gram14_run0 :=
  box12286_13_gram14_run0_eq

private def box12286_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram14_run0 0 0 6 11 (-101864574866631) false).map Grid.toRows)
private def box12286_13_gram14_left : Option (Grid 12) := box12286_13_gram14_leftRows.map Grid.ofRows
private theorem box12286_13_gram14_left_eq : splitChild? row12286Orientation.signs box12286_13_gram14_run0 0 0 6 11 (-101864574866631) false = box12286_13_gram14_left := by decide +kernel

private def box12286_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram14_run0 0 0 6 11 (-101864574866631) true).map Grid.toRows)
private def box12286_13_gram14_right : Option (Grid 12) := box12286_13_gram14_rightRows.map Grid.ofRows
private theorem box12286_13_gram14_right_eq : splitChild? row12286Orientation.signs box12286_13_gram14_run0 0 0 6 11 (-101864574866631) true = box12286_13_gram14_right := by decide +kernel

private def box12286_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram14_left.bind (run row12286Orientation.signs 9 0x5174514274a64296706264baa7b675b672b6))).map Grid.toRows)
private def box12286_13_gram15_run0 : Option (Grid 12) := box12286_13_gram15_run0Rows.map Grid.ofRows
private theorem box12286_13_gram15_run0_eq : (box12286_13_gram14_left.bind (run row12286Orientation.signs 9 0x5174514274a64296706264baa7b675b672b6)) = box12286_13_gram15_run0 := by decide +kernel

private theorem box12286_13_gram15_run : box12286_13_gram14_left.bind (run row12286Orientation.signs 9 0x5174514274a64296706264baa7b675b672b6) = box12286_13_gram15_run0 :=
  box12286_13_gram15_run0_eq

private def box12286_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram15_run0 0 0 5 6 (84794785574768) false).map Grid.toRows)
private def box12286_13_gram15_left : Option (Grid 12) := box12286_13_gram15_leftRows.map Grid.ofRows
private theorem box12286_13_gram15_left_eq : splitChild? row12286Orientation.signs box12286_13_gram15_run0 0 0 5 6 (84794785574768) false = box12286_13_gram15_left := by decide +kernel

private def box12286_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram15_run0 0 0 5 6 (84794785574768) true).map Grid.toRows)
private def box12286_13_gram15_right : Option (Grid 12) := box12286_13_gram15_rightRows.map Grid.ofRows
private theorem box12286_13_gram15_right_eq : splitChild? row12286Orientation.signs box12286_13_gram15_run0 0 0 5 6 (84794785574768) true = box12286_13_gram15_right := by decide +kernel

private def box12286_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram15_left.bind (run row12286Orientation.signs 26 0x4073405242714031743043104096709474539052403143104375406560825082405175b674a64296538650868695649582959265))).map Grid.toRows)
private def box12286_13_gram16_run0 : Option (Grid 12) := box12286_13_gram16_run0Rows.map Grid.ofRows
private theorem box12286_13_gram16_run0_eq : (box12286_13_gram15_left.bind (run row12286Orientation.signs 26 0x4073405242714031743043104096709474539052403143104375406560825082405175b674a64296538650868695649582959265)) = box12286_13_gram16_run0 := by decide +kernel

private theorem box12286_13_gram16_run : box12286_13_gram15_left.bind (run row12286Orientation.signs 26 0x4073405242714031743043104096709474539052403143104375406560825082405175b674a64296538650868695649582959265) = box12286_13_gram16_run0 :=
  box12286_13_gram16_run0_eq

def box12286_13_gram16 : Tree 12 := .close 26 0x4073405242714031743043104096709474539052403143104375406560825082405175b674a64296538650868695649582959265
private theorem box12286_13_gram16_checked : box12286_13_gram16.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram16_run (by decide +kernel)

private def box12286_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram15_right.bind (run row12286Orientation.signs 25 0x609490749052405250424271425140314310437570654065608250825142405175b674a65386508686956495829592654265))).map Grid.toRows)
private def box12286_13_gram17_run0 : Option (Grid 12) := box12286_13_gram17_run0Rows.map Grid.ofRows
private theorem box12286_13_gram17_run0_eq : (box12286_13_gram15_right.bind (run row12286Orientation.signs 25 0x609490749052405250424271425140314310437570654065608250825142405175b674a65386508686956495829592654265)) = box12286_13_gram17_run0 := by decide +kernel

private theorem box12286_13_gram17_run : box12286_13_gram15_right.bind (run row12286Orientation.signs 25 0x609490749052405250424271425140314310437570654065608250825142405175b674a65386508686956495829592654265) = box12286_13_gram17_run0 :=
  box12286_13_gram17_run0_eq

def box12286_13_gram17 : Tree 12 := .close 25 0x609490749052405250424271425140314310437570654065608250825142405175b674a65386508686956495829592654265
private theorem box12286_13_gram17_checked : box12286_13_gram17.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram17_run (by decide +kernel)

def box12286_13_gram15 : Tree 12 := .split 9 0x5174514274a64296706264baa7b675b672b6 5 6 (84794785574768) box12286_13_gram16 box12286_13_gram17
private theorem box12286_13_gram15_checked : box12286_13_gram15.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram15_run box12286_13_gram15_left_eq box12286_13_gram15_right_eq box12286_13_gram16_checked box12286_13_gram17_checked

private def box12286_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram14_right.bind (run row12286Orientation.signs 6 0x403143104031a9b7a7b697b6))).map Grid.toRows)
private def box12286_13_gram18_run0 : Option (Grid 12) := box12286_13_gram18_run0Rows.map Grid.ofRows
private theorem box12286_13_gram18_run0_eq : (box12286_13_gram14_right.bind (run row12286Orientation.signs 6 0x403143104031a9b7a7b697b6)) = box12286_13_gram18_run0 := by decide +kernel

private theorem box12286_13_gram18_run : box12286_13_gram14_right.bind (run row12286Orientation.signs 6 0x403143104031a9b7a7b697b6) = box12286_13_gram18_run0 :=
  box12286_13_gram18_run0_eq

private def box12286_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram18_run0 0 0 5 6 (84794785574768) false).map Grid.toRows)
private def box12286_13_gram18_left : Option (Grid 12) := box12286_13_gram18_leftRows.map Grid.ofRows
private theorem box12286_13_gram18_left_eq : splitChild? row12286Orientation.signs box12286_13_gram18_run0 0 0 5 6 (84794785574768) false = box12286_13_gram18_left := by decide +kernel

private def box12286_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram18_run0 0 0 5 6 (84794785574768) true).map Grid.toRows)
private def box12286_13_gram18_right : Option (Grid 12) := box12286_13_gram18_rightRows.map Grid.ofRows
private theorem box12286_13_gram18_right_eq : splitChild? row12286Orientation.signs box12286_13_gram18_run0 0 0 5 6 (84794785574768) true = box12286_13_gram18_right := by decide +kernel

private def box12286_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram18_left.bind (run row12286Orientation.signs 17 0x97419170741074ba70b9b498409797b670b6b4a674a6b08686956495b965b8658465))).map Grid.toRows)
private def box12286_13_gram19_run0 : Option (Grid 12) := box12286_13_gram19_run0Rows.map Grid.ofRows
private theorem box12286_13_gram19_run0_eq : (box12286_13_gram18_left.bind (run row12286Orientation.signs 17 0x97419170741074ba70b9b498409797b670b6b4a674a6b08686956495b965b8658465)) = box12286_13_gram19_run0 := by decide +kernel

private theorem box12286_13_gram19_run : box12286_13_gram18_left.bind (run row12286Orientation.signs 17 0x97419170741074ba70b9b498409797b670b6b4a674a6b08686956495b965b8658465) = box12286_13_gram19_run0 :=
  box12286_13_gram19_run0_eq

def box12286_13_gram19 : Tree 12 := .close 17 0x97419170741074ba70b9b498409797b670b6b4a674a6b08686956495b965b8658465
private theorem box12286_13_gram19_checked : box12286_13_gram19.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram19_run (by decide +kernel)

private def box12286_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram18_right.bind (run row12286Orientation.signs 15 0xa17661a4a194a172917064a9a9b697b672b670b6b296b086b8958695b965))).map Grid.toRows)
private def box12286_13_gram20_run0 : Option (Grid 12) := box12286_13_gram20_run0Rows.map Grid.ofRows
private theorem box12286_13_gram20_run0_eq : (box12286_13_gram18_right.bind (run row12286Orientation.signs 15 0xa17661a4a194a172917064a9a9b697b672b670b6b296b086b8958695b965)) = box12286_13_gram20_run0 := by decide +kernel

private theorem box12286_13_gram20_run : box12286_13_gram18_right.bind (run row12286Orientation.signs 15 0xa17661a4a194a172917064a9a9b697b672b670b6b296b086b8958695b965) = box12286_13_gram20_run0 :=
  box12286_13_gram20_run0_eq

def box12286_13_gram20 : Tree 12 := .close 15 0xa17661a4a194a172917064a9a9b697b672b670b6b296b086b8958695b965
private theorem box12286_13_gram20_checked : box12286_13_gram20.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram20_run (by decide +kernel)

def box12286_13_gram18 : Tree 12 := .split 6 0x403143104031a9b7a7b697b6 5 6 (84794785574768) box12286_13_gram19 box12286_13_gram20
private theorem box12286_13_gram18_checked : box12286_13_gram18.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram18_run box12286_13_gram18_left_eq box12286_13_gram18_right_eq box12286_13_gram19_checked box12286_13_gram20_checked

def box12286_13_gram14 : Tree 12 := .split 16 0x6130632032102130326051204065608250829052508686956495829592655360 6 11 (-101864574866631) box12286_13_gram15 box12286_13_gram18
private theorem box12286_13_gram14_checked : box12286_13_gram14.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram14_run box12286_13_gram14_left_eq box12286_13_gram14_right_eq box12286_13_gram15_checked box12286_13_gram18_checked

def box12286_13_gram12 : Tree 12 := .split 2 0xa7b63210 5 6 (76784227379504) box12286_13_gram13 box12286_13_gram14
private theorem box12286_13_gram12_checked : box12286_13_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram12_run box12286_13_gram12_left_eq box12286_13_gram12_right_eq box12286_13_gram13_checked box12286_13_gram14_checked

private def box12286_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram11_right.bind (run row12286Orientation.signs 3 0xb2a5a7b63210))).map Grid.toRows)
private def box12286_13_gram21_run0 : Option (Grid 12) := box12286_13_gram21_run0Rows.map Grid.ofRows
private theorem box12286_13_gram21_run0_eq : (box12286_13_gram11_right.bind (run row12286Orientation.signs 3 0xb2a5a7b63210)) = box12286_13_gram21_run0 := by decide +kernel

private theorem box12286_13_gram21_run : box12286_13_gram11_right.bind (run row12286Orientation.signs 3 0xb2a5a7b63210) = box12286_13_gram21_run0 :=
  box12286_13_gram21_run0_eq

private def box12286_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram21_run0 0 0 5 6 (76784227379504) false).map Grid.toRows)
private def box12286_13_gram21_left : Option (Grid 12) := box12286_13_gram21_leftRows.map Grid.ofRows
private theorem box12286_13_gram21_left_eq : splitChild? row12286Orientation.signs box12286_13_gram21_run0 0 0 5 6 (76784227379504) false = box12286_13_gram21_left := by decide +kernel

private def box12286_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram21_run0 0 0 5 6 (76784227379504) true).map Grid.toRows)
private def box12286_13_gram21_right : Option (Grid 12) := box12286_13_gram21_rightRows.map Grid.ofRows
private theorem box12286_13_gram21_right_eq : splitChild? row12286Orientation.signs box12286_13_gram21_run0 0 0 5 6 (76784227379504) true = box12286_13_gram21_right := by decide +kernel

private def box12286_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram21_left.bind (run row12286Orientation.signs 23 0x654151b06170b13061306320b120512064bab49860b770b650b6b0865086b0766495b965b8658465608250628652))).map Grid.toRows)
private def box12286_13_gram22_run0 : Option (Grid 12) := box12286_13_gram22_run0Rows.map Grid.ofRows
private theorem box12286_13_gram22_run0_eq : (box12286_13_gram21_left.bind (run row12286Orientation.signs 23 0x654151b06170b13061306320b120512064bab49860b770b650b6b0865086b0766495b965b8658465608250628652)) = box12286_13_gram22_run0 := by decide +kernel

private theorem box12286_13_gram22_run : box12286_13_gram21_left.bind (run row12286Orientation.signs 23 0x654151b06170b13061306320b120512064bab49860b770b650b6b0865086b0766495b965b8658465608250628652) = box12286_13_gram22_run0 :=
  box12286_13_gram22_run0_eq

def box12286_13_gram22 : Tree 12 := .close 23 0x654151b06170b13061306320b120512064bab49860b770b650b6b0865086b0766495b965b8658465608250628652
private theorem box12286_13_gram22_checked : box12286_13_gram22.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram22_run (by decide +kernel)

private def box12286_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram21_right.bind (run row12286Orientation.signs 30 0x71b6b1a671a6a19691a461a4a194917061306320b120a120a9b670b6b086a086a8b5b865a86560829052a9b797b6a5b65086869564958295b9659265))).map Grid.toRows)
private def box12286_13_gram23_run0 : Option (Grid 12) := box12286_13_gram23_run0Rows.map Grid.ofRows
private theorem box12286_13_gram23_run0_eq : (box12286_13_gram21_right.bind (run row12286Orientation.signs 30 0x71b6b1a671a6a19691a461a4a194917061306320b120a120a9b670b6b086a086a8b5b865a86560829052a9b797b6a5b65086869564958295b9659265)) = box12286_13_gram23_run0 := by decide +kernel

private theorem box12286_13_gram23_run : box12286_13_gram21_right.bind (run row12286Orientation.signs 30 0x71b6b1a671a6a19691a461a4a194917061306320b120a120a9b670b6b086a086a8b5b865a86560829052a9b797b6a5b65086869564958295b9659265) = box12286_13_gram23_run0 :=
  box12286_13_gram23_run0_eq

def box12286_13_gram23 : Tree 12 := .close 30 0x71b6b1a671a6a19691a461a4a194917061306320b120a120a9b670b6b086a086a8b5b865a86560829052a9b797b6a5b65086869564958295b9659265
private theorem box12286_13_gram23_checked : box12286_13_gram23.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram23_run (by decide +kernel)

def box12286_13_gram21 : Tree 12 := .split 3 0xb2a5a7b63210 5 6 (76784227379504) box12286_13_gram22 box12286_13_gram23
private theorem box12286_13_gram21_checked : box12286_13_gram21.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram21_run box12286_13_gram21_left_eq box12286_13_gram21_right_eq box12286_13_gram22_checked box12286_13_gram23_checked

def box12286_13_gram11 : Tree 12 := .split 21 0x21303210213032102130321021306582608232608295926565826082a0625062b0528295926560828652 6 11 (-91267105900302) box12286_13_gram12 box12286_13_gram21
private theorem box12286_13_gram11_checked : box12286_13_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram11_run box12286_13_gram11_left_eq box12286_13_gram11_right_eq box12286_13_gram12_checked box12286_13_gram21_checked

private def box12286_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram10_right.bind (run row12286Orientation.signs 14 0x2130321021303210213032102130b0623260608264a5869582959265))).map Grid.toRows)
private def box12286_13_gram24_run0 : Option (Grid 12) := box12286_13_gram24_run0Rows.map Grid.ofRows
private theorem box12286_13_gram24_run0_eq : (box12286_13_gram10_right.bind (run row12286Orientation.signs 14 0x2130321021303210213032102130b0623260608264a5869582959265)) = box12286_13_gram24_run0 := by decide +kernel

private theorem box12286_13_gram24_run : box12286_13_gram10_right.bind (run row12286Orientation.signs 14 0x2130321021303210213032102130b0623260608264a5869582959265) = box12286_13_gram24_run0 :=
  box12286_13_gram24_run0_eq

private def box12286_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram24_run0 0 0 6 11 (-91267105900302) false).map Grid.toRows)
private def box12286_13_gram24_left : Option (Grid 12) := box12286_13_gram24_leftRows.map Grid.ofRows
private theorem box12286_13_gram24_left_eq : splitChild? row12286Orientation.signs box12286_13_gram24_run0 0 0 6 11 (-91267105900302) false = box12286_13_gram24_left := by decide +kernel

private def box12286_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram24_run0 0 0 6 11 (-91267105900302) true).map Grid.toRows)
private def box12286_13_gram24_right : Option (Grid 12) := box12286_13_gram24_rightRows.map Grid.ofRows
private theorem box12286_13_gram24_right_eq : splitChild? row12286Orientation.signs box12286_13_gram24_run0 0 0 6 11 (-91267105900302) true = box12286_13_gram24_right := by decide +kernel

private def box12286_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram24_left.bind (run row12286Orientation.signs 8 0x42a561306320a7b6a5b672b621303210))).map Grid.toRows)
private def box12286_13_gram25_run0 : Option (Grid 12) := box12286_13_gram25_run0Rows.map Grid.ofRows
private theorem box12286_13_gram25_run0_eq : (box12286_13_gram24_left.bind (run row12286Orientation.signs 8 0x42a561306320a7b6a5b672b621303210)) = box12286_13_gram25_run0 := by decide +kernel

private theorem box12286_13_gram25_run : box12286_13_gram24_left.bind (run row12286Orientation.signs 8 0x42a561306320a7b6a5b672b621303210) = box12286_13_gram25_run0 :=
  box12286_13_gram25_run0_eq

private def box12286_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram25_run0 0 0 5 6 (111127465677088) false).map Grid.toRows)
private def box12286_13_gram25_left : Option (Grid 12) := box12286_13_gram25_leftRows.map Grid.ofRows
private theorem box12286_13_gram25_left_eq : splitChild? row12286Orientation.signs box12286_13_gram25_run0 0 0 5 6 (111127465677088) false = box12286_13_gram25_left := by decide +kernel

private def box12286_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram25_run0 0 0 5 6 (111127465677088) true).map Grid.toRows)
private def box12286_13_gram25_right : Option (Grid 12) := box12286_13_gram25_rightRows.map Grid.ofRows
private theorem box12286_13_gram25_right_eq : splitChild? row12286Orientation.signs box12286_13_gram25_run0 0 0 5 6 (111127465677088) true = box12286_13_gram25_right := by decide +kernel

private def box12286_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram25_left.bind (run row12286Orientation.signs 32 0x5173756253427142514242717241742143212130321074a64296538632867453645372614251432161302130632043103210514242514031213043105386406551424031536032606320512050864265608275b64296869582959265))).map Grid.toRows)
private def box12286_13_gram26_run0 : Option (Grid 12) := box12286_13_gram26_run0Rows.map Grid.ofRows
private theorem box12286_13_gram26_run0_eq : (box12286_13_gram25_left.bind (run row12286Orientation.signs 32 0x5173756253427142514242717241742143212130321074a64296538632867453645372614251432161302130632043103210514242514031213043105386406551424031536032606320512050864265608275b64296869582959265)) = box12286_13_gram26_run0 := by decide +kernel

private def box12286_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram26_run0.bind (run row12286Orientation.signs 14 0x5173756253427142514242717241742143212130321074a642965386))).map Grid.toRows)
private def box12286_13_gram26_run32 : Option (Grid 12) := box12286_13_gram26_run32Rows.map Grid.ofRows
private theorem box12286_13_gram26_run32_eq : (box12286_13_gram26_run0.bind (run row12286Orientation.signs 14 0x5173756253427142514242717241742143212130321074a642965386)) = box12286_13_gram26_run32 := by decide +kernel

private theorem box12286_13_gram26_run : box12286_13_gram25_left.bind (run row12286Orientation.signs 46 0x5173756253427142514242717241742143212130321074a64296538632867453645372614251432161302130632043103210514242514031213043105386406551424031536032606320512050864265608275b64296869582959265) = box12286_13_gram26_run32 :=
  run_from_eq row12286Orientation.signs 32 14 0x5173756253427142514242717241742143212130321074a64296538632867453645372614251432161302130632043103210514242514031213043105386406551424031536032606320512050864265608275b64296869582959265 box12286_13_gram26_run0_eq (box12286_13_gram26_run32_eq)

def box12286_13_gram26 : Tree 12 := .close 46 0x5173756253427142514242717241742143212130321074a64296538632867453645372614251432161302130632043103210514242514031213043105386406551424031536032606320512050864265608275b64296869582959265
private theorem box12286_13_gram26_checked : box12286_13_gram26.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram26_run (by decide +kernel)

private def box12286_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram25_right.bind (run row12286Orientation.signs 28 0x306161306320631061bab197b1655174a15491b260825142b1205120b197a5b675b674a64296b086508664a586958295b985b865b2659265))).map Grid.toRows)
private def box12286_13_gram27_run0 : Option (Grid 12) := box12286_13_gram27_run0Rows.map Grid.ofRows
private theorem box12286_13_gram27_run0_eq : (box12286_13_gram25_right.bind (run row12286Orientation.signs 28 0x306161306320631061bab197b1655174a15491b260825142b1205120b197a5b675b674a64296b086508664a586958295b985b865b2659265)) = box12286_13_gram27_run0 := by decide +kernel

private theorem box12286_13_gram27_run : box12286_13_gram25_right.bind (run row12286Orientation.signs 28 0x306161306320631061bab197b1655174a15491b260825142b1205120b197a5b675b674a64296b086508664a586958295b985b865b2659265) = box12286_13_gram27_run0 :=
  box12286_13_gram27_run0_eq

def box12286_13_gram27 : Tree 12 := .close 28 0x306161306320631061bab197b1655174a15491b260825142b1205120b197a5b675b674a64296b086508664a586958295b985b865b2659265
private theorem box12286_13_gram27_checked : box12286_13_gram27.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram27_run (by decide +kernel)

def box12286_13_gram25 : Tree 12 := .split 8 0x42a561306320a7b6a5b672b621303210 5 6 (111127465677088) box12286_13_gram26 box12286_13_gram27
private theorem box12286_13_gram25_checked : box12286_13_gram25.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram25_run box12286_13_gram25_left_eq box12286_13_gram25_right_eq box12286_13_gram26_checked box12286_13_gram27_checked

private def box12286_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram24_right.bind (run row12286Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12286_13_gram28_run0 : Option (Grid 12) := box12286_13_gram28_run0Rows.map Grid.ofRows
private theorem box12286_13_gram28_run0_eq : (box12286_13_gram24_right.bind (run row12286Orientation.signs 1 0xa7b6)) = box12286_13_gram28_run0 := by decide +kernel

private theorem box12286_13_gram28_run : box12286_13_gram24_right.bind (run row12286Orientation.signs 1 0xa7b6) = box12286_13_gram28_run0 :=
  box12286_13_gram28_run0_eq

private def box12286_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram28_run0 0 0 5 6 (111127465677088) false).map Grid.toRows)
private def box12286_13_gram28_left : Option (Grid 12) := box12286_13_gram28_leftRows.map Grid.ofRows
private theorem box12286_13_gram28_left_eq : splitChild? row12286Orientation.signs box12286_13_gram28_run0 0 0 5 6 (111127465677088) false = box12286_13_gram28_left := by decide +kernel

private def box12286_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram28_run0 0 0 5 6 (111127465677088) true).map Grid.toRows)
private def box12286_13_gram28_right : Option (Grid 12) := box12286_13_gram28_rightRows.map Grid.ofRows
private theorem box12286_13_gram28_right_eq : splitChild? row12286Orientation.signs box12286_13_gram28_run0 0 0 5 6 (111127465677088) true = box12286_13_gram28_right := by decide +kernel

private def box12286_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram28_left.bind (run row12286Orientation.signs 31 0xa1766154a1425142645142516130213063203210429632866194645291525142425121306320321051422130326051205086426560824296869582959265))).map Grid.toRows)
private def box12286_13_gram29_run0 : Option (Grid 12) := box12286_13_gram29_run0Rows.map Grid.ofRows
private theorem box12286_13_gram29_run0_eq : (box12286_13_gram28_left.bind (run row12286Orientation.signs 31 0xa1766154a1425142645142516130213063203210429632866194645291525142425121306320321051422130326051205086426560824296869582959265)) = box12286_13_gram29_run0 := by decide +kernel

private theorem box12286_13_gram29_run : box12286_13_gram28_left.bind (run row12286Orientation.signs 31 0xa1766154a1425142645142516130213063203210429632866194645291525142425121306320321051422130326051205086426560824296869582959265) = box12286_13_gram29_run0 :=
  box12286_13_gram29_run0_eq

def box12286_13_gram29 : Tree 12 := .close 31 0xa1766154a1425142645142516130213063203210429632866194645291525142425121306320321051422130326051205086426560824296869582959265
private theorem box12286_13_gram29_checked : box12286_13_gram29.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram29_run (by decide +kernel)

private def box12286_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram28_right.bind (run row12286Orientation.signs 21 0x61a46452a14242512130a1203286a07661306320512070b6b086508660825142429664a5869582959265))).map Grid.toRows)
private def box12286_13_gram30_run0 : Option (Grid 12) := box12286_13_gram30_run0Rows.map Grid.ofRows
private theorem box12286_13_gram30_run0_eq : (box12286_13_gram28_right.bind (run row12286Orientation.signs 21 0x61a46452a14242512130a1203286a07661306320512070b6b086508660825142429664a5869582959265)) = box12286_13_gram30_run0 := by decide +kernel

private theorem box12286_13_gram30_run : box12286_13_gram28_right.bind (run row12286Orientation.signs 21 0x61a46452a14242512130a1203286a07661306320512070b6b086508660825142429664a5869582959265) = box12286_13_gram30_run0 :=
  box12286_13_gram30_run0_eq

def box12286_13_gram30 : Tree 12 := .close 21 0x61a46452a14242512130a1203286a07661306320512070b6b086508660825142429664a5869582959265
private theorem box12286_13_gram30_checked : box12286_13_gram30.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram30_run (by decide +kernel)

def box12286_13_gram28 : Tree 12 := .split 1 0xa7b6 5 6 (111127465677088) box12286_13_gram29 box12286_13_gram30
private theorem box12286_13_gram28_checked : box12286_13_gram28.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram28_run box12286_13_gram28_left_eq box12286_13_gram28_right_eq box12286_13_gram29_checked box12286_13_gram30_checked

def box12286_13_gram24 : Tree 12 := .split 14 0x2130321021303210213032102130b0623260608264a5869582959265 6 11 (-91267105900302) box12286_13_gram25 box12286_13_gram28
private theorem box12286_13_gram24_checked : box12286_13_gram24.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram24_run box12286_13_gram24_left_eq box12286_13_gram24_right_eq box12286_13_gram25_checked box12286_13_gram28_checked

def box12286_13_gram10 : Tree 12 := .split 0 0x0 5 6 (92805343770032) box12286_13_gram11 box12286_13_gram24
private theorem box12286_13_gram10_checked : box12286_13_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram10_run box12286_13_gram10_left_eq box12286_13_gram10_right_eq box12286_13_gram11_checked box12286_13_gram24_checked

private def box12286_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram9_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_13_gram31_run0 : Option (Grid 12) := box12286_13_gram31_run0Rows.map Grid.ofRows
private theorem box12286_13_gram31_run0_eq : (box12286_13_gram9_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_13_gram31_run0 := by decide +kernel

private theorem box12286_13_gram31_run : box12286_13_gram9_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_13_gram31_run0 :=
  box12286_13_gram31_run0_eq

def box12286_13_gram31 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_13_gram31_checked : box12286_13_gram31.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram31_run (by decide +kernel)

def box12286_13_gram9 : Tree 12 := .split 0 0x0 6 11 (-70072167967644) box12286_13_gram10 box12286_13_gram31
private theorem box12286_13_gram9_checked : box12286_13_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box12286_13_gram9_run box12286_13_gram9_left_eq box12286_13_gram9_right_eq box12286_13_gram10_checked box12286_13_gram31_checked

private def box12286_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram8_right.bind (run row12286Orientation.signs 9 0x213032102130326074a664a5a76560826052))).map Grid.toRows)
private def box12286_13_gram32_run0 : Option (Grid 12) := box12286_13_gram32_run0Rows.map Grid.ofRows
private theorem box12286_13_gram32_run0_eq : (box12286_13_gram8_right.bind (run row12286Orientation.signs 9 0x213032102130326074a664a5a76560826052)) = box12286_13_gram32_run0 := by decide +kernel

private theorem box12286_13_gram32_run : box12286_13_gram8_right.bind (run row12286Orientation.signs 9 0x213032102130326074a664a5a76560826052) = box12286_13_gram32_run0 :=
  box12286_13_gram32_run0_eq

private def box12286_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram32_run0 0 0 6 11 (-70072167967644) false).map Grid.toRows)
private def box12286_13_gram32_left : Option (Grid 12) := box12286_13_gram32_leftRows.map Grid.ofRows
private theorem box12286_13_gram32_left_eq : splitChild? row12286Orientation.signs box12286_13_gram32_run0 0 0 6 11 (-70072167967644) false = box12286_13_gram32_left := by decide +kernel

private def box12286_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_13_gram32_run0 0 0 6 11 (-70072167967644) true).map Grid.toRows)
private def box12286_13_gram32_right : Option (Grid 12) := box12286_13_gram32_rightRows.map Grid.ofRows
private theorem box12286_13_gram32_right_eq : splitChild? row12286Orientation.signs box12286_13_gram32_run0 0 0 6 11 (-70072167967644) true = box12286_13_gram32_right := by decide +kernel

private def box12286_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram32_left.bind (run row12286Orientation.signs 32 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120a5b675b64296b086508692b542a58695b2958295b26592656082326065b9b197a5b6b6958295b985b865608292b586958295b265926565b9b985b865b0623210))).map Grid.toRows)
private def box12286_13_gram33_run0 : Option (Grid 12) := box12286_13_gram33_run0Rows.map Grid.ofRows
private theorem box12286_13_gram33_run0_eq : (box12286_13_gram32_left.bind (run row12286Orientation.signs 32 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120a5b675b64296b086508692b542a58695b2958295b26592656082326065b9b197a5b6b6958295b985b865608292b586958295b265926565b9b985b865b0623210)) = box12286_13_gram33_run0 := by decide +kernel

private def box12286_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram33_run0.bind (run row12286Orientation.signs 28 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120))).map Grid.toRows)
private def box12286_13_gram33_run32 : Option (Grid 12) := box12286_13_gram33_run32Rows.map Grid.ofRows
private theorem box12286_13_gram33_run32_eq : (box12286_13_gram33_run0.bind (run row12286Orientation.signs 28 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120)) = box12286_13_gram33_run32 := by decide +kernel

private theorem box12286_13_gram33_run : box12286_13_gram32_left.bind (run row12286Orientation.signs 60 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120a5b675b64296b086508692b542a58695b2958295b26592656082326065b9b197a5b6b6958295b985b865608292b586958295b265926565b9b985b865b0623210) = box12286_13_gram33_run32 :=
  run_from_eq row12286Orientation.signs 32 28 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120a5b675b64296b086508692b542a58695b2958295b26592656082326065b9b197a5b6b6958295b985b865608292b586958295b265926565b9b985b865b0623210 box12286_13_gram33_run0_eq (box12286_13_gram33_run32_eq)

def box12286_13_gram33 : Tree 12 := .close 60 0xa241a1b7b1a6b176a176b69561a4719491b2a1427451613021306320b1203210b197b985a175b86591b2b0826082514232602130b1205120a5b675b64296b086508692b542a58695b2958295b26592656082326065b9b197a5b6b6958295b985b865608292b586958295b265926565b9b985b865b0623210
private theorem box12286_13_gram33_checked : box12286_13_gram33.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box12286_13_gram33_run (by decide +kernel)

private def box12286_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_13_gram32_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6))).map Grid.toRows)
private def box12286_13_gram34_run0 : Option (Grid 12) := box12286_13_gram34_run0Rows.map Grid.ofRows
private theorem box12286_13_gram34_run0_eq : (box12286_13_gram32_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6)) = box12286_13_gram34_run0 := by decide +kernel

private theorem box12286_13_gram34_run : box12286_13_gram32_right.bind (run row12286Orientation.signs 2 0xa6b7a7b6) = box12286_13_gram34_run0 :=
  box12286_13_gram34_run0_eq

def box12286_13_gram34 : Tree 12 := .close 2 0xa6b7a7b6
private theorem box12286_13_gram34_checked : box12286_13_gram34.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box12286_13_gram34_run (by decide +kernel)

def box12286_13_gram32 : Tree 12 := .split 9 0x213032102130326074a664a5a76560826052 6 11 (-70072167967644) box12286_13_gram33 box12286_13_gram34
private theorem box12286_13_gram32_checked : box12286_13_gram32.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram32_run box12286_13_gram32_left_eq box12286_13_gram32_right_eq box12286_13_gram33_checked box12286_13_gram34_checked

def box12286_13_gram8 : Tree 12 := .split 0 0x0 5 6 (129449587584145) box12286_13_gram9 box12286_13_gram32
private theorem box12286_13_gram8_checked : box12286_13_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_13_gram8_run box12286_13_gram8_left_eq box12286_13_gram8_right_eq box12286_13_gram9_checked box12286_13_gram32_checked

def box12286_13_gram0 : Tree 12 := .split 2 0x74b9b397 6 11 (-112462043832959) box12286_13_gram1 box12286_13_gram8
private theorem box12286_13_gram0_checked : box12286_13_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_13_start = true :=
  Tree.checkToFrom_split_eq box12286_13_gram0_run box12286_13_gram0_left_eq box12286_13_gram0_right_eq box12286_13_gram1_checked box12286_13_gram8_checked

def box12286_13 : CoherenceTree 12 := .box box12286_13_gram0

theorem box12286_13_checked : box12286_13.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12286_13_gram0)
    box12286_13_start_eq box12286_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
