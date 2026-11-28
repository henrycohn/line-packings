module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box06.Bounds

/-! # Gram checks for row 27768 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_6_gram40_run : box27768_6_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_6_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_6_gram0_right

private def box27768_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram0_right 0 0 1 2 (85889272239705) false).map Grid.toRows)
private def box27768_6_gram40_left : Option (Grid 12) := box27768_6_gram40_leftRows.map Grid.ofRows
private theorem box27768_6_gram40_left_eq : splitChild? row27768Orientation.signs box27768_6_gram0_right 0 0 1 2 (85889272239705) false = box27768_6_gram40_left := by decide +kernel

private def box27768_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram0_right 0 0 1 2 (85889272239705) true).map Grid.toRows)
private def box27768_6_gram40_right : Option (Grid 12) := box27768_6_gram40_rightRows.map Grid.ofRows
private theorem box27768_6_gram40_right_eq : splitChild? row27768Orientation.signs box27768_6_gram0_right 0 0 1 2 (85889272239705) true = box27768_6_gram40_right := by decide +kernel

private theorem box27768_6_gram41_run : box27768_6_gram40_left.bind (run row27768Orientation.signs 0 0x0) = box27768_6_gram40_left :=
  run_from_zero row27768Orientation.signs 0 box27768_6_gram40_left

private def box27768_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram40_left 0 0 0 5 (160910657686000) false).map Grid.toRows)
private def box27768_6_gram41_left : Option (Grid 12) := box27768_6_gram41_leftRows.map Grid.ofRows
private theorem box27768_6_gram41_left_eq : splitChild? row27768Orientation.signs box27768_6_gram40_left 0 0 0 5 (160910657686000) false = box27768_6_gram41_left := by decide +kernel

private def box27768_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram40_left 0 0 0 5 (160910657686000) true).map Grid.toRows)
private def box27768_6_gram41_right : Option (Grid 12) := box27768_6_gram41_rightRows.map Grid.ofRows
private theorem box27768_6_gram41_right_eq : splitChild? row27768Orientation.signs box27768_6_gram40_left 0 0 0 5 (160910657686000) true = box27768_6_gram41_right := by decide +kernel

private def box27768_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram41_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_6_gram42_run0 : Option (Grid 12) := box27768_6_gram42_run0Rows.map Grid.ofRows
private theorem box27768_6_gram42_run0_eq : (box27768_6_gram41_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_6_gram42_run0 := by decide +kernel

private theorem box27768_6_gram42_run : box27768_6_gram41_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_6_gram42_run0 :=
  box27768_6_gram42_run0_eq

private def box27768_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram42_run0 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box27768_6_gram42_left : Option (Grid 12) := box27768_6_gram42_leftRows.map Grid.ofRows
private theorem box27768_6_gram42_left_eq : splitChild? row27768Orientation.signs box27768_6_gram42_run0 0 0 1 2 (52976690162841) false = box27768_6_gram42_left := by decide +kernel

private def box27768_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram42_run0 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box27768_6_gram42_right : Option (Grid 12) := box27768_6_gram42_rightRows.map Grid.ofRows
private theorem box27768_6_gram42_right_eq : splitChild? row27768Orientation.signs box27768_6_gram42_run0 0 0 1 2 (52976690162841) true = box27768_6_gram42_right := by decide +kernel

private def box27768_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram42_left.bind (run row27768Orientation.signs 4 0x738282a182a7a271))).map Grid.toRows)
private def box27768_6_gram43_run0 : Option (Grid 12) := box27768_6_gram43_run0Rows.map Grid.ofRows
private theorem box27768_6_gram43_run0_eq : (box27768_6_gram42_left.bind (run row27768Orientation.signs 4 0x738282a182a7a271)) = box27768_6_gram43_run0 := by decide +kernel

private theorem box27768_6_gram43_run : box27768_6_gram42_left.bind (run row27768Orientation.signs 4 0x738282a182a7a271) = box27768_6_gram43_run0 :=
  box27768_6_gram43_run0_eq

private def box27768_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram43_run0 0 0 0 5 (138179019285479) false).map Grid.toRows)
private def box27768_6_gram43_left : Option (Grid 12) := box27768_6_gram43_leftRows.map Grid.ofRows
private theorem box27768_6_gram43_left_eq : splitChild? row27768Orientation.signs box27768_6_gram43_run0 0 0 0 5 (138179019285479) false = box27768_6_gram43_left := by decide +kernel

private def box27768_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram43_run0 0 0 0 5 (138179019285479) true).map Grid.toRows)
private def box27768_6_gram43_right : Option (Grid 12) := box27768_6_gram43_rightRows.map Grid.ofRows
private theorem box27768_6_gram43_right_eq : splitChild? row27768Orientation.signs box27768_6_gram43_run0 0 0 0 5 (138179019285479) true = box27768_6_gram43_right := by decide +kernel

private def box27768_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram43_left.bind (run row27768Orientation.signs 7 0xb593925395404051325053105210))).map Grid.toRows)
private def box27768_6_gram44_run0 : Option (Grid 12) := box27768_6_gram44_run0Rows.map Grid.ofRows
private theorem box27768_6_gram44_run0_eq : (box27768_6_gram43_left.bind (run row27768Orientation.signs 7 0xb593925395404051325053105210)) = box27768_6_gram44_run0 := by decide +kernel

private theorem box27768_6_gram44_run : box27768_6_gram43_left.bind (run row27768Orientation.signs 7 0xb593925395404051325053105210) = box27768_6_gram44_run0 :=
  box27768_6_gram44_run0_eq

private def box27768_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram44_run0 0 0 1 2 (36520399124409) false).map Grid.toRows)
private def box27768_6_gram44_left : Option (Grid 12) := box27768_6_gram44_leftRows.map Grid.ofRows
private theorem box27768_6_gram44_left_eq : splitChild? row27768Orientation.signs box27768_6_gram44_run0 0 0 1 2 (36520399124409) false = box27768_6_gram44_left := by decide +kernel

private def box27768_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram44_run0 0 0 1 2 (36520399124409) true).map Grid.toRows)
private def box27768_6_gram44_right : Option (Grid 12) := box27768_6_gram44_rightRows.map Grid.ofRows
private theorem box27768_6_gram44_right_eq : splitChild? row27768Orientation.signs box27768_6_gram44_run0 0 0 1 2 (36520399124409) true = box27768_6_gram44_right := by decide +kernel

private def box27768_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram44_left.bind (run row27768Orientation.signs 20 0x92b8b2989853925385a282b6b285b264859385a2983282a1a2714251862192506120821052103210))).map Grid.toRows)
private def box27768_6_gram45_run0 : Option (Grid 12) := box27768_6_gram45_run0Rows.map Grid.ofRows
private theorem box27768_6_gram45_run0_eq : (box27768_6_gram44_left.bind (run row27768Orientation.signs 20 0x92b8b2989853925385a282b6b285b264859385a2983282a1a2714251862192506120821052103210)) = box27768_6_gram45_run0 := by decide +kernel

private theorem box27768_6_gram45_run : box27768_6_gram44_left.bind (run row27768Orientation.signs 20 0x92b8b2989853925385a282b6b285b264859385a2983282a1a2714251862192506120821052103210) = box27768_6_gram45_run0 :=
  box27768_6_gram45_run0_eq

def box27768_6_gram45 : Tree 12 := .close 20 0x92b8b2989853925385a282b6b285b264859385a2983282a1a2714251862192506120821052103210
private theorem box27768_6_gram45_checked : box27768_6_gram45.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram45_run (by decide +kernel)

private def box27768_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram44_right.bind (run row27768Orientation.signs 10 0x8672a45276427081a27142517321802152103210))).map Grid.toRows)
private def box27768_6_gram46_run0 : Option (Grid 12) := box27768_6_gram46_run0Rows.map Grid.ofRows
private theorem box27768_6_gram46_run0_eq : (box27768_6_gram44_right.bind (run row27768Orientation.signs 10 0x8672a45276427081a27142517321802152103210)) = box27768_6_gram46_run0 := by decide +kernel

private theorem box27768_6_gram46_run : box27768_6_gram44_right.bind (run row27768Orientation.signs 10 0x8672a45276427081a27142517321802152103210) = box27768_6_gram46_run0 :=
  box27768_6_gram46_run0_eq

private def box27768_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram46_run0 0 0 0 5 (126813200085218) false).map Grid.toRows)
private def box27768_6_gram46_left : Option (Grid 12) := box27768_6_gram46_leftRows.map Grid.ofRows
private theorem box27768_6_gram46_left_eq : splitChild? row27768Orientation.signs box27768_6_gram46_run0 0 0 0 5 (126813200085218) false = box27768_6_gram46_left := by decide +kernel

private def box27768_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram46_run0 0 0 0 5 (126813200085218) true).map Grid.toRows)
private def box27768_6_gram46_right : Option (Grid 12) := box27768_6_gram46_rightRows.map Grid.ofRows
private theorem box27768_6_gram46_right_eq : splitChild? row27768Orientation.signs box27768_6_gram46_run0 0 0 0 5 (126813200085218) true = box27768_6_gram46_right := by decide +kernel

private def box27768_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram46_left.bind (run row27768Orientation.signs 16 0x82b6862191509640954082b6b264905363726152605242514051954053105210))).map Grid.toRows)
private def box27768_6_gram47_run0 : Option (Grid 12) := box27768_6_gram47_run0Rows.map Grid.ofRows
private theorem box27768_6_gram47_run0_eq : (box27768_6_gram46_left.bind (run row27768Orientation.signs 16 0x82b6862191509640954082b6b264905363726152605242514051954053105210)) = box27768_6_gram47_run0 := by decide +kernel

private theorem box27768_6_gram47_run : box27768_6_gram46_left.bind (run row27768Orientation.signs 16 0x82b6862191509640954082b6b264905363726152605242514051954053105210) = box27768_6_gram47_run0 :=
  box27768_6_gram47_run0_eq

private def box27768_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram47_run0 0 0 1 2 (44748544643625) false).map Grid.toRows)
private def box27768_6_gram47_left : Option (Grid 12) := box27768_6_gram47_leftRows.map Grid.ofRows
private theorem box27768_6_gram47_left_eq : splitChild? row27768Orientation.signs box27768_6_gram47_run0 0 0 1 2 (44748544643625) false = box27768_6_gram47_left := by decide +kernel

private def box27768_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram47_run0 0 0 1 2 (44748544643625) true).map Grid.toRows)
private def box27768_6_gram47_right : Option (Grid 12) := box27768_6_gram47_rightRows.map Grid.ofRows
private theorem box27768_6_gram47_right_eq : splitChild? row27768Orientation.signs box27768_6_gram47_run0 0 0 1 2 (44748544643625) true = box27768_6_gram47_right := by decide +kernel

private def box27768_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram47_left.bind (run row27768Orientation.signs 32 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a27182718721a6217621732163219640b3a882b6b264975471548593925364726072b1626352a15261526052704298327532a2714251923186217521a321732152103210))).map Grid.toRows)
private def box27768_6_gram48_run0 : Option (Grid 12) := box27768_6_gram48_run0Rows.map Grid.ofRows
private theorem box27768_6_gram48_run0_eq : (box27768_6_gram47_left.bind (run row27768Orientation.signs 32 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a27182718721a6217621732163219640b3a882b6b264975471548593925364726072b1626352a15261526052704298327532a2714251923186217521a321732152103210)) = box27768_6_gram48_run0 := by decide +kernel

private def box27768_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram48_run0.bind (run row27768Orientation.signs 25 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a2718271))).map Grid.toRows)
private def box27768_6_gram48_run32 : Option (Grid 12) := box27768_6_gram48_run32Rows.map Grid.ofRows
private theorem box27768_6_gram48_run32_eq : (box27768_6_gram48_run0.bind (run row27768Orientation.signs 25 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a2718271)) = box27768_6_gram48_run32 := by decide +kernel

private theorem box27768_6_gram48_run : box27768_6_gram47_left.bind (run row27768Orientation.signs 57 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a27182718721a6217621732163219640b3a882b6b264975471548593925364726072b1626352a15261526052704298327532a2714251923186217521a321732152103210) = box27768_6_gram48_run32 :=
  run_from_eq row27768Orientation.signs 32 25 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a27182718721a6217621732163219640b3a882b6b264975471548593925364726072b1626352a15261526052704298327532a2714251923186217521a321732152103210 box27768_6_gram48_run0_eq (box27768_6_gram48_run32_eq)

def box27768_6_gram48 : Tree 12 := .close 57 0x5298928798b697b685b682b652b6b586b28686a5b285b265b593b783985385a2b792b3629742983287a182a1b281a27182718721a6217621732163219640b3a882b6b264975471548593925364726072b1626352a15261526052704298327532a2714251923186217521a321732152103210
private theorem box27768_6_gram48_checked : box27768_6_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram48_run (by decide +kernel)

private def box27768_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram47_right.bind (run row27768Orientation.signs 15 0x826186b996b898b686a58593a65396536352615298329231a32152103210))).map Grid.toRows)
private def box27768_6_gram49_run0 : Option (Grid 12) := box27768_6_gram49_run0Rows.map Grid.ofRows
private theorem box27768_6_gram49_run0_eq : (box27768_6_gram47_right.bind (run row27768Orientation.signs 15 0x826186b996b898b686a58593a65396536352615298329231a32152103210)) = box27768_6_gram49_run0 := by decide +kernel

private theorem box27768_6_gram49_run : box27768_6_gram47_right.bind (run row27768Orientation.signs 15 0x826186b996b898b686a58593a65396536352615298329231a32152103210) = box27768_6_gram49_run0 :=
  box27768_6_gram49_run0_eq

def box27768_6_gram49 : Tree 12 := .close 15 0x826186b996b898b686a58593a65396536352615298329231a32152103210
private theorem box27768_6_gram49_checked : box27768_6_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram49_run (by decide +kernel)

def box27768_6_gram47 : Tree 12 := .split 16 0x82b6862191509640954082b6b264905363726152605242514051954053105210 1 2 (44748544643625) box27768_6_gram48 box27768_6_gram49
private theorem box27768_6_gram47_checked : box27768_6_gram47.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram46_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram47_run box27768_6_gram47_left_eq box27768_6_gram47_right_eq box27768_6_gram48_checked box27768_6_gram49_checked

private def box27768_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram46_right.bind (run row27768Orientation.signs 28 0x409898b6847686a5859376218490965086b996b898b686a584a5859390539832a62196509250964095409053615260524051954053105210))).map Grid.toRows)
private def box27768_6_gram50_run0 : Option (Grid 12) := box27768_6_gram50_run0Rows.map Grid.ofRows
private theorem box27768_6_gram50_run0_eq : (box27768_6_gram46_right.bind (run row27768Orientation.signs 28 0x409898b6847686a5859376218490965086b996b898b686a584a5859390539832a62196509250964095409053615260524051954053105210)) = box27768_6_gram50_run0 := by decide +kernel

private theorem box27768_6_gram50_run : box27768_6_gram46_right.bind (run row27768Orientation.signs 28 0x409898b6847686a5859376218490965086b996b898b686a584a5859390539832a62196509250964095409053615260524051954053105210) = box27768_6_gram50_run0 :=
  box27768_6_gram50_run0_eq

def box27768_6_gram50 : Tree 12 := .close 28 0x409898b6847686a5859376218490965086b996b898b686a584a5859390539832a62196509250964095409053615260524051954053105210
private theorem box27768_6_gram50_checked : box27768_6_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram50_run (by decide +kernel)

def box27768_6_gram46 : Tree 12 := .split 10 0x8672a45276427081a27142517321802152103210 0 5 (126813200085218) box27768_6_gram47 box27768_6_gram50
private theorem box27768_6_gram46_checked : box27768_6_gram46.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram44_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram46_run box27768_6_gram46_left_eq box27768_6_gram46_right_eq box27768_6_gram47_checked box27768_6_gram50_checked

def box27768_6_gram44 : Tree 12 := .split 7 0xb593925395404051325053105210 1 2 (36520399124409) box27768_6_gram45 box27768_6_gram46
private theorem box27768_6_gram44_checked : box27768_6_gram44.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram44_run box27768_6_gram44_left_eq box27768_6_gram44_right_eq box27768_6_gram45_checked box27768_6_gram46_checked

private def box27768_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram43_right.bind (run row27768Orientation.signs 32 0x509490535341403160214390615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140316021439095405310431050949053534140314390954053104310905350435341403143909540431090535043534140314390954043109053504353414031439095404310905350435341403143909540904343904310905340514350615095405310))).map Grid.toRows)
private def box27768_6_gram51_run0 : Option (Grid 12) := box27768_6_gram51_run0Rows.map Grid.ofRows
private theorem box27768_6_gram51_run0_eq : (box27768_6_gram43_right.bind (run row27768Orientation.signs 32 0x509490535341403160214390615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140316021439095405310431050949053534140314390954053104310905350435341403143909540431090535043534140314390954043109053504353414031439095404310905350435341403143909540904343904310905340514350615095405310)) = box27768_6_gram51_run0 := by decide +kernel

private def box27768_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram51_run0.bind (run row27768Orientation.signs 32 0x5094905353414031602143906150954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043109053504353414031))).map Grid.toRows)
private def box27768_6_gram51_run32 : Option (Grid 12) := box27768_6_gram51_run32Rows.map Grid.ofRows
private theorem box27768_6_gram51_run32_eq : (box27768_6_gram51_run0.bind (run row27768Orientation.signs 32 0x5094905353414031602143906150954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043109053504353414031)) = box27768_6_gram51_run32 := by decide +kernel

private def box27768_6_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram51_run32.bind (run row27768Orientation.signs 23 0x50949053534140316021439061509540531043105094905353414031439095405310431050949053534140314390))).map Grid.toRows)
private def box27768_6_gram51_run64 : Option (Grid 12) := box27768_6_gram51_run64Rows.map Grid.ofRows
private theorem box27768_6_gram51_run64_eq : (box27768_6_gram51_run32.bind (run row27768Orientation.signs 23 0x50949053534140316021439061509540531043105094905353414031439095405310431050949053534140314390)) = box27768_6_gram51_run64 := by decide +kernel

private theorem box27768_6_gram51_run : box27768_6_gram43_right.bind (run row27768Orientation.signs 87 0x509490535341403160214390615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140316021439095405310431050949053534140314390954053104310905350435341403143909540431090535043534140314390954043109053504353414031439095404310905350435341403143909540904343904310905340514350615095405310) = box27768_6_gram51_run64 :=
  run_from_eq row27768Orientation.signs 32 55 0x509490535341403160214390615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140316021439095405310431050949053534140314390954053104310905350435341403143909540431090535043534140314390954043109053504353414031439095404310905350435341403143909540904343904310905340514350615095405310 box27768_6_gram51_run0_eq (run_from_eq row27768Orientation.signs 32 23 0x5094905353414031602143906150954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403160214390954053104310509490535341403143909540531043109053504353414031 box27768_6_gram51_run32_eq (box27768_6_gram51_run64_eq))

private def box27768_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram51_run64 0 0 1 2 (36520399124409) false).map Grid.toRows)
private def box27768_6_gram51_left : Option (Grid 12) := box27768_6_gram51_leftRows.map Grid.ofRows
private theorem box27768_6_gram51_left_eq : splitChild? row27768Orientation.signs box27768_6_gram51_run64 0 0 1 2 (36520399124409) false = box27768_6_gram51_left := by decide +kernel

private def box27768_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram51_run64 0 0 1 2 (36520399124409) true).map Grid.toRows)
private def box27768_6_gram51_right : Option (Grid 12) := box27768_6_gram51_rightRows.map Grid.ofRows
private theorem box27768_6_gram51_right_eq : splitChild? row27768Orientation.signs box27768_6_gram51_run64 0 0 1 2 (36520399124409) true = box27768_6_gram51_right := by decide +kernel

private def box27768_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram51_left.bind (run row27768Orientation.signs 32 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b996b850949053984361826072605298328432813282a132817081a271827140515341843140318621802143909650925095406120531043108210521042103210))).map Grid.toRows)
private def box27768_6_gram52_run0 : Option (Grid 12) := box27768_6_gram52_run0Rows.map Grid.ofRows
private theorem box27768_6_gram52_run0_eq : (box27768_6_gram51_left.bind (run row27768Orientation.signs 32 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b996b850949053984361826072605298328432813282a132817081a271827140515341843140318621802143909650925095406120531043108210521042103210)) = box27768_6_gram52_run0 := by decide +kernel

private def box27768_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram52_run0.bind (run row27768Orientation.signs 18 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b9))).map Grid.toRows)
private def box27768_6_gram52_run32 : Option (Grid 12) := box27768_6_gram52_run32Rows.map Grid.ofRows
private theorem box27768_6_gram52_run32_eq : (box27768_6_gram52_run0.bind (run row27768Orientation.signs 18 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b9)) = box27768_6_gram52_run32 := by decide +kernel

private theorem box27768_6_gram52_run : box27768_6_gram51_left.bind (run row27768Orientation.signs 50 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b996b850949053984361826072605298328432813282a132817081a271827140515341843140318621802143909650925095406120531043108210521042103210) = box27768_6_gram52_run32 :=
  run_from_eq row27768Orientation.signs 32 18 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b996b850949053984361826072605298328432813282a132817081a271827140515341843140318621802143909650925095406120531043108210521042103210 box27768_6_gram52_run0_eq (box27768_6_gram52_run32_eq)

def box27768_6_gram52 : Tree 12 := .close 50 0x86b996b898b686a585939843843232815341a621439096506150964053104310421086b996b850949053984361826072605298328432813282a132817081a271827140515341843140318621802143909650925095406120531043108210521042103210
private theorem box27768_6_gram52_checked : box27768_6_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram52_run (by decide +kernel)

private def box27768_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram51_right.bind (run row27768Orientation.signs 32 0xa09898b686a5a095a6858593984380435341a62198a084a04390a9809650a0955094a954a983a083a95390538043a4526152605298328432843142314031a32160214390925095405310431052103210))).map Grid.toRows)
private def box27768_6_gram53_run0 : Option (Grid 12) := box27768_6_gram53_run0Rows.map Grid.ofRows
private theorem box27768_6_gram53_run0_eq : (box27768_6_gram51_right.bind (run row27768Orientation.signs 32 0xa09898b686a5a095a6858593984380435341a62198a084a04390a9809650a0955094a954a983a083a95390538043a4526152605298328432843142314031a32160214390925095405310431052103210)) = box27768_6_gram53_run0 := by decide +kernel

private def box27768_6_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram53_run0.bind (run row27768Orientation.signs 8 0xa09898b686a5a095a685859398438043))).map Grid.toRows)
private def box27768_6_gram53_run32 : Option (Grid 12) := box27768_6_gram53_run32Rows.map Grid.ofRows
private theorem box27768_6_gram53_run32_eq : (box27768_6_gram53_run0.bind (run row27768Orientation.signs 8 0xa09898b686a5a095a685859398438043)) = box27768_6_gram53_run32 := by decide +kernel

private theorem box27768_6_gram53_run : box27768_6_gram51_right.bind (run row27768Orientation.signs 40 0xa09898b686a5a095a6858593984380435341a62198a084a04390a9809650a0955094a954a983a083a95390538043a4526152605298328432843142314031a32160214390925095405310431052103210) = box27768_6_gram53_run32 :=
  run_from_eq row27768Orientation.signs 32 8 0xa09898b686a5a095a6858593984380435341a62198a084a04390a9809650a0955094a954a983a083a95390538043a4526152605298328432843142314031a32160214390925095405310431052103210 box27768_6_gram53_run0_eq (box27768_6_gram53_run32_eq)

def box27768_6_gram53 : Tree 12 := .close 40 0xa09898b686a5a095a6858593984380435341a62198a084a04390a9809650a0955094a954a983a083a95390538043a4526152605298328432843142314031a32160214390925095405310431052103210
private theorem box27768_6_gram53_checked : box27768_6_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram53_run (by decide +kernel)

def box27768_6_gram51 : Tree 12 := .split 87 0x509490535341403160214390615095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140316021439095405310431050949053534140314390954053104310905350435341403143909540431090535043534140314390954043109053504353414031439095404310905350435341403143909540904343904310905340514350615095405310 1 2 (36520399124409) box27768_6_gram52 box27768_6_gram53
private theorem box27768_6_gram51_checked : box27768_6_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram51_run box27768_6_gram51_left_eq box27768_6_gram51_right_eq box27768_6_gram52_checked box27768_6_gram53_checked

def box27768_6_gram43 : Tree 12 := .split 4 0x738282a182a7a271 0 5 (138179019285479) box27768_6_gram44 box27768_6_gram51
private theorem box27768_6_gram43_checked : box27768_6_gram43.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram43_run box27768_6_gram43_left_eq box27768_6_gram43_right_eq box27768_6_gram44_checked box27768_6_gram51_checked

private def box27768_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram42_right.bind (run row27768Orientation.signs 13 0xa4757532732173a2a32182a7764252a1a271a251632052103210))).map Grid.toRows)
private def box27768_6_gram54_run0 : Option (Grid 12) := box27768_6_gram54_run0Rows.map Grid.ofRows
private theorem box27768_6_gram54_run0_eq : (box27768_6_gram42_right.bind (run row27768Orientation.signs 13 0xa4757532732173a2a32182a7764252a1a271a251632052103210)) = box27768_6_gram54_run0 := by decide +kernel

private theorem box27768_6_gram54_run : box27768_6_gram42_right.bind (run row27768Orientation.signs 13 0xa4757532732173a2a32182a7764252a1a271a251632052103210) = box27768_6_gram54_run0 :=
  box27768_6_gram54_run0_eq

private def box27768_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram54_run0 0 0 0 5 (138179019285479) false).map Grid.toRows)
private def box27768_6_gram54_left : Option (Grid 12) := box27768_6_gram54_leftRows.map Grid.ofRows
private theorem box27768_6_gram54_left_eq : splitChild? row27768Orientation.signs box27768_6_gram54_run0 0 0 0 5 (138179019285479) false = box27768_6_gram54_left := by decide +kernel

private def box27768_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram54_run0 0 0 0 5 (138179019285479) true).map Grid.toRows)
private def box27768_6_gram54_right : Option (Grid 12) := box27768_6_gram54_rightRows.map Grid.ofRows
private theorem box27768_6_gram54_right_eq : splitChild? row27768Orientation.signs box27768_6_gram54_run0 0 0 0 5 (138179019285479) true = box27768_6_gram54_right := by decide +kernel

private def box27768_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram54_left.bind (run row27768Orientation.signs 10 0x9154905395409053954063404051435091505310))).map Grid.toRows)
private def box27768_6_gram55_run0 : Option (Grid 12) := box27768_6_gram55_run0Rows.map Grid.ofRows
private theorem box27768_6_gram55_run0_eq : (box27768_6_gram54_left.bind (run row27768Orientation.signs 10 0x9154905395409053954063404051435091505310)) = box27768_6_gram55_run0 := by decide +kernel

private theorem box27768_6_gram55_run : box27768_6_gram54_left.bind (run row27768Orientation.signs 10 0x9154905395409053954063404051435091505310) = box27768_6_gram55_run0 :=
  box27768_6_gram55_run0_eq

private def box27768_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram55_run0 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27768_6_gram55_left : Option (Grid 12) := box27768_6_gram55_leftRows.map Grid.ofRows
private theorem box27768_6_gram55_left_eq : splitChild? row27768Orientation.signs box27768_6_gram55_run0 0 0 1 2 (69432981201273) false = box27768_6_gram55_left := by decide +kernel

private def box27768_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram55_run0 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27768_6_gram55_right : Option (Grid 12) := box27768_6_gram55_rightRows.map Grid.ofRows
private theorem box27768_6_gram55_right_eq : splitChild? row27768Orientation.signs box27768_6_gram55_run0 0 0 1 2 (69432981201273) true = box27768_6_gram55_right := by decide +kernel

private def box27768_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram55_left.bind (run row27768Orientation.signs 32 0x96b898b696b898b696b898b696b898b6862196b898b682b6862196b898b696b898b682b6862196b898b696b898b682b6862196509640b3a882b686717621a3216021b26461526052983282a1a2714251923152103210))).map Grid.toRows)
private def box27768_6_gram56_run0 : Option (Grid 12) := box27768_6_gram56_run0Rows.map Grid.ofRows
private theorem box27768_6_gram56_run0_eq : (box27768_6_gram55_left.bind (run row27768Orientation.signs 32 0x96b898b696b898b696b898b696b898b6862196b898b682b6862196b898b696b898b682b6862196b898b696b898b682b6862196509640b3a882b686717621a3216021b26461526052983282a1a2714251923152103210)) = box27768_6_gram56_run0 := by decide +kernel

private def box27768_6_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram56_run0.bind (run row27768Orientation.signs 11 0x96b898b696b898b696b898b696b898b6862196b898b6))).map Grid.toRows)
private def box27768_6_gram56_run32 : Option (Grid 12) := box27768_6_gram56_run32Rows.map Grid.ofRows
private theorem box27768_6_gram56_run32_eq : (box27768_6_gram56_run0.bind (run row27768Orientation.signs 11 0x96b898b696b898b696b898b696b898b6862196b898b6)) = box27768_6_gram56_run32 := by decide +kernel

private theorem box27768_6_gram56_run : box27768_6_gram55_left.bind (run row27768Orientation.signs 43 0x96b898b696b898b696b898b696b898b6862196b898b682b6862196b898b696b898b682b6862196b898b696b898b682b6862196509640b3a882b686717621a3216021b26461526052983282a1a2714251923152103210) = box27768_6_gram56_run32 :=
  run_from_eq row27768Orientation.signs 32 11 0x96b898b696b898b696b898b696b898b6862196b898b682b6862196b898b696b898b682b6862196b898b696b898b682b6862196509640b3a882b686717621a3216021b26461526052983282a1a2714251923152103210 box27768_6_gram56_run0_eq (box27768_6_gram56_run32_eq)

private def box27768_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram56_run32 0 0 0 5 (126813200085218) false).map Grid.toRows)
private def box27768_6_gram56_left : Option (Grid 12) := box27768_6_gram56_leftRows.map Grid.ofRows
private theorem box27768_6_gram56_left_eq : splitChild? row27768Orientation.signs box27768_6_gram56_run32 0 0 0 5 (126813200085218) false = box27768_6_gram56_left := by decide +kernel

private def box27768_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram56_run32 0 0 0 5 (126813200085218) true).map Grid.toRows)
private def box27768_6_gram56_right : Option (Grid 12) := box27768_6_gram56_rightRows.map Grid.ofRows
private theorem box27768_6_gram56_right_eq : splitChild? row27768Orientation.signs box27768_6_gram56_run32 0 0 0 5 (126813200085218) true = box27768_6_gram56_right := by decide +kernel

private def box27768_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram56_left.bind (run row27768Orientation.signs 17 0x63b996b8b39898b686717621965086b996b898b69053635261526052965053105210))).map Grid.toRows)
private def box27768_6_gram57_run0 : Option (Grid 12) := box27768_6_gram57_run0Rows.map Grid.ofRows
private theorem box27768_6_gram57_run0_eq : (box27768_6_gram56_left.bind (run row27768Orientation.signs 17 0x63b996b8b39898b686717621965086b996b898b69053635261526052965053105210)) = box27768_6_gram57_run0 := by decide +kernel

private theorem box27768_6_gram57_run : box27768_6_gram56_left.bind (run row27768Orientation.signs 17 0x63b996b8b39898b686717621965086b996b898b69053635261526052965053105210) = box27768_6_gram57_run0 :=
  box27768_6_gram57_run0_eq

def box27768_6_gram57 : Tree 12 := .close 17 0x63b996b8b39898b686717621965086b996b898b69053635261526052965053105210
private theorem box27768_6_gram57_checked : box27768_6_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram57_run (by decide +kernel)

private def box27768_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram56_right.bind (run row27768Orientation.signs 17 0x2165618281328261862186b996b898b6615298329231862196509150615095405210))).map Grid.toRows)
private def box27768_6_gram58_run0 : Option (Grid 12) := box27768_6_gram58_run0Rows.map Grid.ofRows
private theorem box27768_6_gram58_run0_eq : (box27768_6_gram56_right.bind (run row27768Orientation.signs 17 0x2165618281328261862186b996b898b6615298329231862196509150615095405210)) = box27768_6_gram58_run0 := by decide +kernel

private theorem box27768_6_gram58_run : box27768_6_gram56_right.bind (run row27768Orientation.signs 17 0x2165618281328261862186b996b898b6615298329231862196509150615095405210) = box27768_6_gram58_run0 :=
  box27768_6_gram58_run0_eq

def box27768_6_gram58 : Tree 12 := .close 17 0x2165618281328261862186b996b898b6615298329231862196509150615095405210
private theorem box27768_6_gram58_checked : box27768_6_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram58_run (by decide +kernel)

def box27768_6_gram56 : Tree 12 := .split 43 0x96b898b696b898b696b898b696b898b6862196b898b682b6862196b898b696b898b682b6862196b898b696b898b682b6862196509640b3a882b686717621a3216021b26461526052983282a1a2714251923152103210 0 5 (126813200085218) box27768_6_gram57 box27768_6_gram58
private theorem box27768_6_gram56_checked : box27768_6_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram55_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram56_run box27768_6_gram56_left_eq box27768_6_gram56_right_eq box27768_6_gram57_checked box27768_6_gram58_checked

private def box27768_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram55_right.bind (run row27768Orientation.signs 30 0x536263b996b8b39898b6983286717621964086b996b898b671548273983275a1867182717621732160219640715461526052753252a1923152103210))).map Grid.toRows)
private def box27768_6_gram59_run0 : Option (Grid 12) := box27768_6_gram59_run0Rows.map Grid.ofRows
private theorem box27768_6_gram59_run0_eq : (box27768_6_gram55_right.bind (run row27768Orientation.signs 30 0x536263b996b8b39898b6983286717621964086b996b898b671548273983275a1867182717621732160219640715461526052753252a1923152103210)) = box27768_6_gram59_run0 := by decide +kernel

private theorem box27768_6_gram59_run : box27768_6_gram55_right.bind (run row27768Orientation.signs 30 0x536263b996b8b39898b6983286717621964086b996b898b671548273983275a1867182717621732160219640715461526052753252a1923152103210) = box27768_6_gram59_run0 :=
  box27768_6_gram59_run0_eq

def box27768_6_gram59 : Tree 12 := .close 30 0x536263b996b8b39898b6983286717621964086b996b898b671548273983275a1867182717621732160219640715461526052753252a1923152103210
private theorem box27768_6_gram59_checked : box27768_6_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram55_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram59_run (by decide +kernel)

def box27768_6_gram55 : Tree 12 := .split 10 0x9154905395409053954063404051435091505310 1 2 (69432981201273) box27768_6_gram56 box27768_6_gram59
private theorem box27768_6_gram55_checked : box27768_6_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram54_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram55_run box27768_6_gram55_left_eq box27768_6_gram55_right_eq box27768_6_gram56_checked box27768_6_gram59_checked

private def box27768_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram54_right.bind (run row27768Orientation.signs 32 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640954084a5a475735471549143904387a175a18571a0214390a940634043107154a054a953905361526052a0427532a032a2514251605140514350954053105210))).map Grid.toRows)
private def box27768_6_gram60_run0 : Option (Grid 12) := box27768_6_gram60_run0Rows.map Grid.ofRows
private theorem box27768_6_gram60_run0_eq : (box27768_6_gram54_right.bind (run row27768Orientation.signs 32 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640954084a5a475735471549143904387a175a18571a0214390a940634043107154a054a953905361526052a0427532a032a2514251605140514350954053105210)) = box27768_6_gram60_run0 := by decide +kernel

private def box27768_6_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram60_run0.bind (run row27768Orientation.signs 32 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640))).map Grid.toRows)
private def box27768_6_gram60_run32 : Option (Grid 12) := box27768_6_gram60_run32Rows.map Grid.ofRows
private theorem box27768_6_gram60_run32_eq : (box27768_6_gram60_run0.bind (run row27768Orientation.signs 32 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640)) = box27768_6_gram60_run32 := by decide +kernel

private def box27768_6_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram60_run32.bind (run row27768Orientation.signs 32 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671))).map Grid.toRows)
private def box27768_6_gram60_run64 : Option (Grid 12) := box27768_6_gram60_run64Rows.map Grid.ofRows
private theorem box27768_6_gram60_run64_eq : (box27768_6_gram60_run32.bind (run row27768Orientation.signs 32 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671)) = box27768_6_gram60_run64 := by decide +kernel

private def box27768_6_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram60_run64.bind (run row27768Orientation.signs 6 0x806464838043607270626352))).map Grid.toRows)
private def box27768_6_gram60_run96 : Option (Grid 12) := box27768_6_gram60_run96Rows.map Grid.ofRows
private theorem box27768_6_gram60_run96_eq : (box27768_6_gram60_run64.bind (run row27768Orientation.signs 6 0x806464838043607270626352)) = box27768_6_gram60_run96 := by decide +kernel

private theorem box27768_6_gram60_run : box27768_6_gram54_right.bind (run row27768Orientation.signs 102 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640954084a5a475735471549143904387a175a18571a0214390a940634043107154a054a953905361526052a0427532a032a2514251605140514350954053105210) = box27768_6_gram60_run96 :=
  run_from_eq row27768Orientation.signs 32 70 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640954084a5a475735471549143904387a175a18571a0214390a940634043107154a054a953905361526052a0427532a032a2514251605140514350954053105210 box27768_6_gram60_run0_eq (run_from_eq row27768Orientation.signs 32 38 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640 box27768_6_gram60_run32_eq (run_from_eq row27768Orientation.signs 32 6 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671 box27768_6_gram60_run64_eq (box27768_6_gram60_run96_eq)))

def box27768_6_gram60 : Tree 12 := .close 102 0x806464838043607270626352843252a17681a28182615341403184a0439061508640431086b996b898b682b6a09570946084b26497547154849381934253905380435043605287a175a18671534142314031762198a084a04390a980984096409540431098b6a095a9547154905380435043a9527532803287a175a186718271534192314031762143909640954084a5a475735471549143904387a175a18571a0214390a940634043107154a054a953905361526052a0427532a032a2514251605140514350954053105210
private theorem box27768_6_gram60_checked : box27768_6_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram54_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram60_run (by decide +kernel)

def box27768_6_gram54 : Tree 12 := .split 13 0xa4757532732173a2a32182a7764252a1a271a251632052103210 0 5 (138179019285479) box27768_6_gram55 box27768_6_gram60
private theorem box27768_6_gram54_checked : box27768_6_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram54_run box27768_6_gram54_left_eq box27768_6_gram54_right_eq box27768_6_gram55_checked box27768_6_gram60_checked

def box27768_6_gram42 : Tree 12 := .split 1 0x4051 1 2 (52976690162841) box27768_6_gram43 box27768_6_gram54
private theorem box27768_6_gram42_checked : box27768_6_gram42.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram42_run box27768_6_gram42_left_eq box27768_6_gram42_right_eq box27768_6_gram43_checked box27768_6_gram54_checked

private def box27768_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram41_right.bind (run row27768Orientation.signs 6 0x4390a271a251a05140515210))).map Grid.toRows)
private def box27768_6_gram61_run0 : Option (Grid 12) := box27768_6_gram61_run0Rows.map Grid.ofRows
private theorem box27768_6_gram61_run0_eq : (box27768_6_gram41_right.bind (run row27768Orientation.signs 6 0x4390a271a251a05140515210)) = box27768_6_gram61_run0 := by decide +kernel

private theorem box27768_6_gram61_run : box27768_6_gram41_right.bind (run row27768Orientation.signs 6 0x4390a271a251a05140515210) = box27768_6_gram61_run0 :=
  box27768_6_gram61_run0_eq

private def box27768_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram61_run0 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box27768_6_gram61_left : Option (Grid 12) := box27768_6_gram61_leftRows.map Grid.ofRows
private theorem box27768_6_gram61_left_eq : splitChild? row27768Orientation.signs box27768_6_gram61_run0 0 0 1 2 (52976690162841) false = box27768_6_gram61_left := by decide +kernel

private def box27768_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram61_run0 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box27768_6_gram61_right : Option (Grid 12) := box27768_6_gram61_rightRows.map Grid.ofRows
private theorem box27768_6_gram61_right_eq : splitChild? row27768Orientation.signs box27768_6_gram61_run0 0 0 1 2 (52976690162841) true = box27768_6_gram61_right := by decide +kernel

private theorem box27768_6_gram62_run : box27768_6_gram61_left.bind (run row27768Orientation.signs 0 0x0) = box27768_6_gram61_left :=
  run_from_zero row27768Orientation.signs 0 box27768_6_gram61_left

private def box27768_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram61_left 0 0 0 5 (183642296086521) false).map Grid.toRows)
private def box27768_6_gram62_left : Option (Grid 12) := box27768_6_gram62_leftRows.map Grid.ofRows
private theorem box27768_6_gram62_left_eq : splitChild? row27768Orientation.signs box27768_6_gram61_left 0 0 0 5 (183642296086521) false = box27768_6_gram62_left := by decide +kernel

private def box27768_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_6_gram61_left 0 0 0 5 (183642296086521) true).map Grid.toRows)
private def box27768_6_gram62_right : Option (Grid 12) := box27768_6_gram62_rightRows.map Grid.ofRows
private theorem box27768_6_gram62_right_eq : splitChild? row27768Orientation.signs box27768_6_gram61_left 0 0 0 5 (183642296086521) true = box27768_6_gram62_right := by decide +kernel

private def box27768_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram62_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_6_gram63_run0 : Option (Grid 12) := box27768_6_gram63_run0Rows.map Grid.ofRows
private theorem box27768_6_gram63_run0_eq : (box27768_6_gram62_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_6_gram63_run0 := by decide +kernel

private theorem box27768_6_gram63_run : box27768_6_gram62_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_6_gram63_run0 :=
  box27768_6_gram63_run0_eq

def box27768_6_gram63 : Tree 12 := .close 3 0x304143505310
private theorem box27768_6_gram63_checked : box27768_6_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram62_left = true :=
  Tree.checkToFrom_close_eq box27768_6_gram63_run (by decide +kernel)

private def box27768_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram62_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_6_gram64_run0 : Option (Grid 12) := box27768_6_gram64_run0Rows.map Grid.ofRows
private theorem box27768_6_gram64_run0_eq : (box27768_6_gram62_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_6_gram64_run0 := by decide +kernel

private theorem box27768_6_gram64_run : box27768_6_gram62_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_6_gram64_run0 :=
  box27768_6_gram64_run0_eq

def box27768_6_gram64 : Tree 12 := .close 3 0x543143505310
private theorem box27768_6_gram64_checked : box27768_6_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram64_run (by decide +kernel)

def box27768_6_gram62 : Tree 12 := .split 0 0x0 0 5 (183642296086521) box27768_6_gram63 box27768_6_gram64
private theorem box27768_6_gram62_checked : box27768_6_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram61_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram62_run box27768_6_gram62_left_eq box27768_6_gram62_right_eq box27768_6_gram63_checked box27768_6_gram64_checked

private def box27768_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram61_right.bind (run row27768Orientation.signs 10 0xa52121a0a120a210521021a5a032a32152103210))).map Grid.toRows)
private def box27768_6_gram65_run0 : Option (Grid 12) := box27768_6_gram65_run0Rows.map Grid.ofRows
private theorem box27768_6_gram65_run0_eq : (box27768_6_gram61_right.bind (run row27768Orientation.signs 10 0xa52121a0a120a210521021a5a032a32152103210)) = box27768_6_gram65_run0 := by decide +kernel

private theorem box27768_6_gram65_run : box27768_6_gram61_right.bind (run row27768Orientation.signs 10 0xa52121a0a120a210521021a5a032a32152103210) = box27768_6_gram65_run0 :=
  box27768_6_gram65_run0_eq

def box27768_6_gram65 : Tree 12 := .close 10 0xa52121a0a120a210521021a5a032a32152103210
private theorem box27768_6_gram65_checked : box27768_6_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram65_run (by decide +kernel)

def box27768_6_gram61 : Tree 12 := .split 6 0x4390a271a251a05140515210 1 2 (52976690162841) box27768_6_gram62 box27768_6_gram65
private theorem box27768_6_gram61_checked : box27768_6_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram61_run box27768_6_gram61_left_eq box27768_6_gram61_right_eq box27768_6_gram62_checked box27768_6_gram65_checked

def box27768_6_gram41 : Tree 12 := .split 0 0x0 0 5 (160910657686000) box27768_6_gram42 box27768_6_gram61
private theorem box27768_6_gram41_checked : box27768_6_gram41.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box27768_6_gram41_run box27768_6_gram41_left_eq box27768_6_gram41_right_eq box27768_6_gram42_checked box27768_6_gram61_checked

private def box27768_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram40_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b66352983282a152a18671a251762153219640213052103210a1757154925361526042753252a142514051732153215021213063205210321082a773a252a1a25150219230213052103210))).map Grid.toRows)
private def box27768_6_gram66_run0 : Option (Grid 12) := box27768_6_gram66_run0Rows.map Grid.ofRows
private theorem box27768_6_gram66_run0_eq : (box27768_6_gram40_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b66352983282a152a18671a251762153219640213052103210a1757154925361526042753252a142514051732153215021213063205210321082a773a252a1a25150219230213052103210)) = box27768_6_gram66_run0 := by decide +kernel

private def box27768_6_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_6_gram66_run0.bind (run row27768Orientation.signs 9 0x63b996b8b39898b66352983282a152a18671))).map Grid.toRows)
private def box27768_6_gram66_run32 : Option (Grid 12) := box27768_6_gram66_run32Rows.map Grid.ofRows
private theorem box27768_6_gram66_run32_eq : (box27768_6_gram66_run0.bind (run row27768Orientation.signs 9 0x63b996b8b39898b66352983282a152a18671)) = box27768_6_gram66_run32 := by decide +kernel

private theorem box27768_6_gram66_run : box27768_6_gram40_right.bind (run row27768Orientation.signs 41 0x63b996b8b39898b66352983282a152a18671a251762153219640213052103210a1757154925361526042753252a142514051732153215021213063205210321082a773a252a1a25150219230213052103210) = box27768_6_gram66_run32 :=
  run_from_eq row27768Orientation.signs 32 9 0x63b996b8b39898b66352983282a152a18671a251762153219640213052103210a1757154925361526042753252a142514051732153215021213063205210321082a773a252a1a25150219230213052103210 box27768_6_gram66_run0_eq (box27768_6_gram66_run32_eq)

def box27768_6_gram66 : Tree 12 := .close 41 0x63b996b8b39898b66352983282a152a18671a251762153219640213052103210a1757154925361526042753252a142514051732153215021213063205210321082a773a252a1a25150219230213052103210
private theorem box27768_6_gram66_checked : box27768_6_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box27768_6_gram66_run (by decide +kernel)

def box27768_6_gram40 : Tree 12 := .split 0 0x0 1 2 (85889272239705) box27768_6_gram41 box27768_6_gram66
theorem box27768_6_gram40_checked : box27768_6_gram40.checkToFrom row27768Orientation.signs (fun _ => false) box27768_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_6_gram40_run box27768_6_gram40_left_eq box27768_6_gram40_right_eq box27768_6_gram41_checked box27768_6_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
