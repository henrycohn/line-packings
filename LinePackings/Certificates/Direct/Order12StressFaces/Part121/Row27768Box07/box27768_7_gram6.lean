module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box07.Bounds

/-! # Gram checks for row 27768 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_7_gram6_run : box27768_7_gram2_right.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram2_right :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram2_right

private def box27768_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram2_right 0 0 1 2 (53924485936099) false).map Grid.toRows)
private def box27768_7_gram6_left : Option (Grid 12) := box27768_7_gram6_leftRows.map Grid.ofRows
private theorem box27768_7_gram6_left_eq : splitChild? row27768Orientation.signs box27768_7_gram2_right 0 0 1 2 (53924485936099) false = box27768_7_gram6_left := by decide +kernel

private def box27768_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram2_right 0 0 1 2 (53924485936099) true).map Grid.toRows)
private def box27768_7_gram6_right : Option (Grid 12) := box27768_7_gram6_rightRows.map Grid.ofRows
private theorem box27768_7_gram6_right_eq : splitChild? row27768Orientation.signs box27768_7_gram2_right 0 0 1 2 (53924485936099) true = box27768_7_gram6_right := by decide +kernel

private def box27768_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram6_left.bind (run row27768Orientation.signs 8 0x82a773a27642a2714051502132505210))).map Grid.toRows)
private def box27768_7_gram7_run0 : Option (Grid 12) := box27768_7_gram7_run0Rows.map Grid.ofRows
private theorem box27768_7_gram7_run0_eq : (box27768_7_gram6_left.bind (run row27768Orientation.signs 8 0x82a773a27642a2714051502132505210)) = box27768_7_gram7_run0 := by decide +kernel

private theorem box27768_7_gram7_run : box27768_7_gram6_left.bind (run row27768Orientation.signs 8 0x82a773a27642a2714051502132505210) = box27768_7_gram7_run0 :=
  box27768_7_gram7_run0_eq

private def box27768_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram7_run0 0 0 0 5 (94536419763198) false).map Grid.toRows)
private def box27768_7_gram7_left : Option (Grid 12) := box27768_7_gram7_leftRows.map Grid.ofRows
private theorem box27768_7_gram7_left_eq : splitChild? row27768Orientation.signs box27768_7_gram7_run0 0 0 0 5 (94536419763198) false = box27768_7_gram7_left := by decide +kernel

private def box27768_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram7_run0 0 0 0 5 (94536419763198) true).map Grid.toRows)
private def box27768_7_gram7_right : Option (Grid 12) := box27768_7_gram7_rightRows.map Grid.ofRows
private theorem box27768_7_gram7_right_eq : splitChild? row27768Orientation.signs box27768_7_gram7_run0 0 0 0 5 (94536419763198) true = box27768_7_gram7_right := by decide +kernel

private def box27768_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram7_left.bind (run row27768Orientation.signs 32 0xb085b065b59385939583b0839853805385a26072b36263528052a27153215021325021509540b3a882b686a5b264715470548593a65390536372a352a152605276429832753282a1a271425140517521a32173215321502192503250215095405210))).map Grid.toRows)
private def box27768_7_gram8_run0 : Option (Grid 12) := box27768_7_gram8_run0Rows.map Grid.ofRows
private theorem box27768_7_gram8_run0_eq : (box27768_7_gram7_left.bind (run row27768Orientation.signs 32 0xb085b065b59385939583b0839853805385a26072b36263528052a27153215021325021509540b3a882b686a5b264715470548593a65390536372a352a152605276429832753282a1a271425140517521a32173215321502192503250215095405210)) = box27768_7_gram8_run0 := by decide +kernel

private def box27768_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram8_run0.bind (run row27768Orientation.signs 17 0xb085b065b59385939583b0839853805385a26072b36263528052a271532150213250))).map Grid.toRows)
private def box27768_7_gram8_run32 : Option (Grid 12) := box27768_7_gram8_run32Rows.map Grid.ofRows
private theorem box27768_7_gram8_run32_eq : (box27768_7_gram8_run0.bind (run row27768Orientation.signs 17 0xb085b065b59385939583b0839853805385a26072b36263528052a271532150213250)) = box27768_7_gram8_run32 := by decide +kernel

private theorem box27768_7_gram8_run : box27768_7_gram7_left.bind (run row27768Orientation.signs 49 0xb085b065b59385939583b0839853805385a26072b36263528052a27153215021325021509540b3a882b686a5b264715470548593a65390536372a352a152605276429832753282a1a271425140517521a32173215321502192503250215095405210) = box27768_7_gram8_run32 :=
  run_from_eq row27768Orientation.signs 32 17 0xb085b065b59385939583b0839853805385a26072b36263528052a27153215021325021509540b3a882b686a5b264715470548593a65390536372a352a152605276429832753282a1a271425140517521a32173215321502192503250215095405210 box27768_7_gram8_run0_eq (box27768_7_gram8_run32_eq)

def box27768_7_gram8 : Tree 12 := .close 49 0xb085b065b59385939583b0839853805385a26072b36263528052a27153215021325021509540b3a882b686a5b264715470548593a65390536372a352a152605276429832753282a1a271425140517521a32173215321502192503250215095405210
private theorem box27768_7_gram8_checked : box27768_7_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram8_run (by decide +kernel)

private theorem box27768_7_gram9_run : box27768_7_gram7_right.bind (run row27768Orientation.signs 0 0x0) = box27768_7_gram7_right :=
  run_from_zero row27768Orientation.signs 0 box27768_7_gram7_right

private def box27768_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram7_right 0 0 1 2 (37535543704439) false).map Grid.toRows)
private def box27768_7_gram9_left : Option (Grid 12) := box27768_7_gram9_leftRows.map Grid.ofRows
private theorem box27768_7_gram9_left_eq : splitChild? row27768Orientation.signs box27768_7_gram7_right 0 0 1 2 (37535543704439) false = box27768_7_gram9_left := by decide +kernel

private def box27768_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram7_right 0 0 1 2 (37535543704439) true).map Grid.toRows)
private def box27768_7_gram9_right : Option (Grid 12) := box27768_7_gram9_rightRows.map Grid.ofRows
private theorem box27768_7_gram9_right_eq : splitChild? row27768Orientation.signs box27768_7_gram7_right 0 0 1 2 (37535543704439) true = box27768_7_gram9_right := by decide +kernel

private def box27768_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27768_7_gram10_run0 : Option (Grid 12) := box27768_7_gram10_run0Rows.map Grid.ofRows
private theorem box27768_7_gram10_run0_eq : (box27768_7_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210)) = box27768_7_gram10_run0 := by decide +kernel

private theorem box27768_7_gram10_run : box27768_7_gram9_left.bind (run row27768Orientation.signs 3 0x647242515210) = box27768_7_gram10_run0 :=
  box27768_7_gram10_run0_eq

def box27768_7_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27768_7_gram10_checked : box27768_7_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram10_run (by decide +kernel)

private def box27768_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram9_right.bind (run row27768Orientation.signs 13 0xa9839832b26492539053637282a1a2714251a321732153213210))).map Grid.toRows)
private def box27768_7_gram11_run0 : Option (Grid 12) := box27768_7_gram11_run0Rows.map Grid.ofRows
private theorem box27768_7_gram11_run0_eq : (box27768_7_gram9_right.bind (run row27768Orientation.signs 13 0xa9839832b26492539053637282a1a2714251a321732153213210)) = box27768_7_gram11_run0 := by decide +kernel

private theorem box27768_7_gram11_run : box27768_7_gram9_right.bind (run row27768Orientation.signs 13 0xa9839832b26492539053637282a1a2714251a321732153213210) = box27768_7_gram11_run0 :=
  box27768_7_gram11_run0_eq

private def box27768_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram11_run0 0 0 0 5 (105338106321096) false).map Grid.toRows)
private def box27768_7_gram11_left : Option (Grid 12) := box27768_7_gram11_leftRows.map Grid.ofRows
private theorem box27768_7_gram11_left_eq : splitChild? row27768Orientation.signs box27768_7_gram11_run0 0 0 0 5 (105338106321096) false = box27768_7_gram11_left := by decide +kernel

private def box27768_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram11_run0 0 0 0 5 (105338106321096) true).map Grid.toRows)
private def box27768_7_gram11_right : Option (Grid 12) := box27768_7_gram11_rightRows.map Grid.ofRows
private theorem box27768_7_gram11_right_eq : splitChild? row27768Orientation.signs box27768_7_gram11_run0 0 0 0 5 (105338106321096) true = box27768_7_gram11_right := by decide +kernel

private def box27768_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram11_left.bind (run row27768Orientation.signs 32 0xb56363727632b5327321b3a87154b593ba92a952a352a27175219540b3a8b2647154a983925390536372a3526352a1527532425140517521a3215321325095405210))).map Grid.toRows)
private def box27768_7_gram12_run0 : Option (Grid 12) := box27768_7_gram12_run0Rows.map Grid.ofRows
private theorem box27768_7_gram12_run0_eq : (box27768_7_gram11_left.bind (run row27768Orientation.signs 32 0xb56363727632b5327321b3a87154b593ba92a952a352a27175219540b3a8b2647154a983925390536372a3526352a1527532425140517521a3215321325095405210)) = box27768_7_gram12_run0 := by decide +kernel

private def box27768_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram12_run0.bind (run row27768Orientation.signs 1 0xb563))).map Grid.toRows)
private def box27768_7_gram12_run32 : Option (Grid 12) := box27768_7_gram12_run32Rows.map Grid.ofRows
private theorem box27768_7_gram12_run32_eq : (box27768_7_gram12_run0.bind (run row27768Orientation.signs 1 0xb563)) = box27768_7_gram12_run32 := by decide +kernel

private theorem box27768_7_gram12_run : box27768_7_gram11_left.bind (run row27768Orientation.signs 33 0xb56363727632b5327321b3a87154b593ba92a952a352a27175219540b3a8b2647154a983925390536372a3526352a1527532425140517521a3215321325095405210) = box27768_7_gram12_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0xb56363727632b5327321b3a87154b593ba92a952a352a27175219540b3a8b2647154a983925390536372a3526352a1527532425140517521a3215321325095405210 box27768_7_gram12_run0_eq (box27768_7_gram12_run32_eq)

def box27768_7_gram12 : Tree 12 := .close 33 0xb56363727632b5327321b3a87154b593ba92a952a352a27175219540b3a8b2647154a983925390536372a3526352a1527532425140517521a3215321325095405210
private theorem box27768_7_gram12_checked : box27768_7_gram12.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram12_run (by decide +kernel)

private def box27768_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram11_right.bind (run row27768Orientation.signs 7 0x9154954090536352405191505310))).map Grid.toRows)
private def box27768_7_gram13_run0 : Option (Grid 12) := box27768_7_gram13_run0Rows.map Grid.ofRows
private theorem box27768_7_gram13_run0_eq : (box27768_7_gram11_right.bind (run row27768Orientation.signs 7 0x9154954090536352405191505310)) = box27768_7_gram13_run0 := by decide +kernel

private theorem box27768_7_gram13_run : box27768_7_gram11_right.bind (run row27768Orientation.signs 7 0x9154954090536352405191505310) = box27768_7_gram13_run0 :=
  box27768_7_gram13_run0_eq

private def box27768_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram13_run0 0 0 1 2 (45730014820269) false).map Grid.toRows)
private def box27768_7_gram13_left : Option (Grid 12) := box27768_7_gram13_leftRows.map Grid.ofRows
private theorem box27768_7_gram13_left_eq : splitChild? row27768Orientation.signs box27768_7_gram13_run0 0 0 1 2 (45730014820269) false = box27768_7_gram13_left := by decide +kernel

private def box27768_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram13_run0 0 0 1 2 (45730014820269) true).map Grid.toRows)
private def box27768_7_gram13_right : Option (Grid 12) := box27768_7_gram13_rightRows.map Grid.ofRows
private theorem box27768_7_gram13_right_eq : splitChild? row27768Orientation.signs box27768_7_gram13_run0 0 0 1 2 (45730014820269) true = box27768_7_gram13_right := by decide +kernel

private def box27768_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram13_left.bind (run row27768Orientation.signs 32 0xb193b182b362b162813282a1b281a27163b9b3a882b6b264965471546154b1939653ba92867264726372b362a952a3526352a1527632753282a1a271425192317321532152103210))).map Grid.toRows)
private def box27768_7_gram14_run0 : Option (Grid 12) := box27768_7_gram14_run0Rows.map Grid.ofRows
private theorem box27768_7_gram14_run0_eq : (box27768_7_gram13_left.bind (run row27768Orientation.signs 32 0xb193b182b362b162813282a1b281a27163b9b3a882b6b264965471546154b1939653ba92867264726372b362a952a3526352a1527632753282a1a271425192317321532152103210)) = box27768_7_gram14_run0 := by decide +kernel

private def box27768_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram14_run0.bind (run row27768Orientation.signs 4 0xb193b182b362b162))).map Grid.toRows)
private def box27768_7_gram14_run32 : Option (Grid 12) := box27768_7_gram14_run32Rows.map Grid.ofRows
private theorem box27768_7_gram14_run32_eq : (box27768_7_gram14_run0.bind (run row27768Orientation.signs 4 0xb193b182b362b162)) = box27768_7_gram14_run32 := by decide +kernel

private theorem box27768_7_gram14_run : box27768_7_gram13_left.bind (run row27768Orientation.signs 36 0xb193b182b362b162813282a1b281a27163b9b3a882b6b264965471546154b1939653ba92867264726372b362a952a3526352a1527632753282a1a271425192317321532152103210) = box27768_7_gram14_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0xb193b182b362b162813282a1b281a27163b9b3a882b6b264965471546154b1939653ba92867264726372b362a952a3526352a1527632753282a1a271425192317321532152103210 box27768_7_gram14_run0_eq (box27768_7_gram14_run32_eq)

def box27768_7_gram14 : Tree 12 := .close 36 0xb193b182b362b162813282a1b281a27163b9b3a882b6b264965471546154b1939653ba92867264726372b362a952a3526352a1527632753282a1a271425192317321532152103210
private theorem box27768_7_gram14_checked : box27768_7_gram14.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram14_run (by decide +kernel)

private def box27768_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram13_right.bind (run row27768Orientation.signs 29 0x82b686a5b285b265b59385a2b36282a1b281a2718271a62163219540b3a882b686a571548593a6539053b162635261527532a321732152103210))).map Grid.toRows)
private def box27768_7_gram15_run0 : Option (Grid 12) := box27768_7_gram15_run0Rows.map Grid.ofRows
private theorem box27768_7_gram15_run0_eq : (box27768_7_gram13_right.bind (run row27768Orientation.signs 29 0x82b686a5b285b265b59385a2b36282a1b281a2718271a62163219540b3a882b686a571548593a6539053b162635261527532a321732152103210)) = box27768_7_gram15_run0 := by decide +kernel

private theorem box27768_7_gram15_run : box27768_7_gram13_right.bind (run row27768Orientation.signs 29 0x82b686a5b285b265b59385a2b36282a1b281a2718271a62163219540b3a882b686a571548593a6539053b162635261527532a321732152103210) = box27768_7_gram15_run0 :=
  box27768_7_gram15_run0_eq

def box27768_7_gram15 : Tree 12 := .close 29 0x82b686a5b285b265b59385a2b36282a1b281a2718271a62163219540b3a882b686a571548593a6539053b162635261527532a321732152103210
private theorem box27768_7_gram15_checked : box27768_7_gram15.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram15_run (by decide +kernel)

def box27768_7_gram13 : Tree 12 := .split 7 0x9154954090536352405191505310 1 2 (45730014820269) box27768_7_gram14 box27768_7_gram15
private theorem box27768_7_gram13_checked : box27768_7_gram13.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram13_run box27768_7_gram13_left_eq box27768_7_gram13_right_eq box27768_7_gram14_checked box27768_7_gram15_checked

def box27768_7_gram11 : Tree 12 := .split 13 0xa9839832b26492539053637282a1a2714251a321732153213210 0 5 (105338106321096) box27768_7_gram12 box27768_7_gram13
private theorem box27768_7_gram11_checked : box27768_7_gram11.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram11_run box27768_7_gram11_left_eq box27768_7_gram11_right_eq box27768_7_gram12_checked box27768_7_gram13_checked

def box27768_7_gram9 : Tree 12 := .split 0 0x0 1 2 (37535543704439) box27768_7_gram10 box27768_7_gram11
private theorem box27768_7_gram9_checked : box27768_7_gram9.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram9_run box27768_7_gram9_left_eq box27768_7_gram9_right_eq box27768_7_gram10_checked box27768_7_gram11_checked

def box27768_7_gram7 : Tree 12 := .split 8 0x82a773a27642a2714051502132505210 0 5 (94536419763198) box27768_7_gram8 box27768_7_gram9
private theorem box27768_7_gram7_checked : box27768_7_gram7.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram7_run box27768_7_gram7_left_eq box27768_7_gram7_right_eq box27768_7_gram8_checked box27768_7_gram9_checked

private def box27768_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram6_right.bind (run row27768Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27768_7_gram16_run0 : Option (Grid 12) := box27768_7_gram16_run0Rows.map Grid.ofRows
private theorem box27768_7_gram16_run0_eq : (box27768_7_gram6_right.bind (run row27768Orientation.signs 1 0x3210)) = box27768_7_gram16_run0 := by decide +kernel

private theorem box27768_7_gram16_run : box27768_7_gram6_right.bind (run row27768Orientation.signs 1 0x3210) = box27768_7_gram16_run0 :=
  box27768_7_gram16_run0_eq

private def box27768_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram16_run0 0 0 0 5 (93488898500248) false).map Grid.toRows)
private def box27768_7_gram16_left : Option (Grid 12) := box27768_7_gram16_leftRows.map Grid.ofRows
private theorem box27768_7_gram16_left_eq : splitChild? row27768Orientation.signs box27768_7_gram16_run0 0 0 0 5 (93488898500248) false = box27768_7_gram16_left := by decide +kernel

private def box27768_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram16_run0 0 0 0 5 (93488898500248) true).map Grid.toRows)
private def box27768_7_gram16_right : Option (Grid 12) := box27768_7_gram16_rightRows.map Grid.ofRows
private theorem box27768_7_gram16_right_eq : splitChild? row27768Orientation.signs box27768_7_gram16_run0 0 0 0 5 (93488898500248) true = box27768_7_gram16_right := by decide +kernel

private def box27768_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram16_left.bind (run row27768Orientation.signs 8 0x91549540b26490534051423143505310))).map Grid.toRows)
private def box27768_7_gram17_run0 : Option (Grid 12) := box27768_7_gram17_run0Rows.map Grid.ofRows
private theorem box27768_7_gram17_run0_eq : (box27768_7_gram16_left.bind (run row27768Orientation.signs 8 0x91549540b26490534051423143505310)) = box27768_7_gram17_run0 := by decide +kernel

private theorem box27768_7_gram17_run : box27768_7_gram16_left.bind (run row27768Orientation.signs 8 0x91549540b26490534051423143505310) = box27768_7_gram17_run0 :=
  box27768_7_gram17_run0_eq

private def box27768_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram17_run0 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27768_7_gram17_left : Option (Grid 12) := box27768_7_gram17_leftRows.map Grid.ofRows
private theorem box27768_7_gram17_left_eq : splitChild? row27768Orientation.signs box27768_7_gram17_run0 0 0 1 2 (70313428167759) false = box27768_7_gram17_left := by decide +kernel

private def box27768_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram17_run0 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27768_7_gram17_right : Option (Grid 12) := box27768_7_gram17_rightRows.map Grid.ofRows
private theorem box27768_7_gram17_right_eq : splitChild? row27768Orientation.signs box27768_7_gram17_run0 0 0 1 2 (70313428167759) true = box27768_7_gram17_right := by decide +kernel

private def box27768_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram17_left.bind (run row27768Orientation.signs 32 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154849381939253905360729832753282a1a32173217021435091509540b264705482739253905373a26472635276426042a2714251423175217321532152103210))).map Grid.toRows)
private def box27768_7_gram18_run0 : Option (Grid 12) := box27768_7_gram18_run0Rows.map Grid.ofRows
private theorem box27768_7_gram18_run0_eq : (box27768_7_gram17_left.bind (run row27768Orientation.signs 32 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154849381939253905360729832753282a1a32173217021435091509540b264705482739253905373a26472635276426042a2714251423175217321532152103210)) = box27768_7_gram18_run0 := by decide +kernel

private def box27768_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram18_run0.bind (run row27768Orientation.signs 32 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154))).map Grid.toRows)
private def box27768_7_gram18_run32 : Option (Grid 12) := box27768_7_gram18_run32Rows.map Grid.ofRows
private theorem box27768_7_gram18_run32_eq : (box27768_7_gram18_run0.bind (run row27768Orientation.signs 32 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154)) = box27768_7_gram18_run32 := by decide +kernel

private def box27768_7_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram18_run32.bind (run row27768Orientation.signs 32 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a321))).map Grid.toRows)
private def box27768_7_gram18_run64 : Option (Grid 12) := box27768_7_gram18_run64Rows.map Grid.ofRows
private theorem box27768_7_gram18_run64_eq : (box27768_7_gram18_run32.bind (run row27768Orientation.signs 32 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a321)) = box27768_7_gram18_run64 := by decide +kernel

private def box27768_7_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram18_run64.bind (run row27768Orientation.signs 25 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372))).map Grid.toRows)
private def box27768_7_gram18_run96 : Option (Grid 12) := box27768_7_gram18_run96Rows.map Grid.ofRows
private theorem box27768_7_gram18_run96_eq : (box27768_7_gram18_run64.bind (run row27768Orientation.signs 25 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372)) = box27768_7_gram18_run96 := by decide +kernel

private theorem box27768_7_gram18_run : box27768_7_gram17_left.bind (run row27768Orientation.signs 121 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154849381939253905360729832753282a1a32173217021435091509540b264705482739253905373a26472635276426042a2714251423175217321532152103210) = box27768_7_gram18_run96 :=
  run_from_eq row27768Orientation.signs 32 89 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154849381939253905360729832753282a1a32173217021435091509540b264705482739253905373a26472635276426042a2714251423175217321532152103210 box27768_7_gram18_run0_eq (run_from_eq row27768Orientation.signs 32 57 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154 box27768_7_gram18_run32_eq (run_from_eq row27768Orientation.signs 32 25 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a321 box27768_7_gram18_run64_eq (box27768_7_gram18_run96_eq)))

def box27768_7_gram18 : Tree 12 := .close 121 0x21b8b187b176b285b165b764b5938593b193b7836182b362763261328271b49086b996b8b3a8638782b6b0839053ba926372b0629832763287a1a2718271a3217321802196408640954086b9b3a896b471548193a98392539053ba9263726072a952983275328432803287a1a2718271a32173217021b49091509640954082b9915471548193a983b08392539053b4926072b062a35298327532803287a182a1a271732170219150954082b9b3a891547154849381939253905360729832753282a1a32173217021435091509540b264705482739253905373a26472635276426042a2714251423175217321532152103210
private theorem box27768_7_gram18_checked : box27768_7_gram18.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram18_run (by decide +kernel)

private def box27768_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram17_right.bind (run row27768Orientation.signs 32 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193925390539832753287a173219540709497549154715481938273983275328271732191508273925390539540905373a2a352a271a25142517321532152103210))).map Grid.toRows)
private def box27768_7_gram19_run0 : Option (Grid 12) := box27768_7_gram19_run0Rows.map Grid.ofRows
private theorem box27768_7_gram19_run0_eq : (box27768_7_gram17_right.bind (run row27768Orientation.signs 32 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193925390539832753287a173219540709497549154715481938273983275328271732191508273925390539540905373a2a352a271a25142517321532152103210)) = box27768_7_gram19_run0 := by decide +kernel

private def box27768_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram19_run0.bind (run row27768Orientation.signs 28 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193))).map Grid.toRows)
private def box27768_7_gram19_run32 : Option (Grid 12) := box27768_7_gram19_run32Rows.map Grid.ofRows
private theorem box27768_7_gram19_run32_eq : (box27768_7_gram19_run0.bind (run row27768Orientation.signs 28 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193)) = box27768_7_gram19_run32 := by decide +kernel

private theorem box27768_7_gram19_run : box27768_7_gram17_right.bind (run row27768Orientation.signs 60 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193925390539832753287a173219540709497549154715481938273983275328271732191508273925390539540905373a2a352a271a25142517321532152103210) = box27768_7_gram19_run32 :=
  run_from_eq row27768Orientation.signs 32 28 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193925390539832753287a173219540709497549154715481938273983275328271732191508273925390539540905373a2a352a271a25142517321532152103210 box27768_7_gram19_run0_eq (box27768_7_gram19_run32_eq)

private def box27768_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram19_run32 0 0 0 5 (82163451310875) false).map Grid.toRows)
private def box27768_7_gram19_left : Option (Grid 12) := box27768_7_gram19_leftRows.map Grid.ofRows
private theorem box27768_7_gram19_left_eq : splitChild? row27768Orientation.signs box27768_7_gram19_run32 0 0 0 5 (82163451310875) false = box27768_7_gram19_left := by decide +kernel

private def box27768_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram19_run32 0 0 0 5 (82163451310875) true).map Grid.toRows)
private def box27768_7_gram19_right : Option (Grid 12) := box27768_7_gram19_rightRows.map Grid.ofRows
private theorem box27768_7_gram19_right_eq : splitChild? row27768Orientation.signs box27768_7_gram19_run32 0 0 0 5 (82163451310875) true = box27768_7_gram19_right := by decide +kernel

private def box27768_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram19_left.bind (run row27768Orientation.signs 32 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432803287a18271732196504350925091509640954082b9b264715470548193925390536072605270429832753287a1827140514231435092509150954053105210))).map Grid.toRows)
private def box27768_7_gram20_run0 : Option (Grid 12) := box27768_7_gram20_run0Rows.map Grid.ofRows
private theorem box27768_7_gram20_run0_eq : (box27768_7_gram19_left.bind (run row27768Orientation.signs 32 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432803287a18271732196504350925091509640954082b9b264715470548193925390536072605270429832753287a1827140514231435092509150954053105210)) = box27768_7_gram20_run0 := by decide +kernel

private def box27768_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram20_run0.bind (run row27768Orientation.signs 31 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432))).map Grid.toRows)
private def box27768_7_gram20_run32 : Option (Grid 12) := box27768_7_gram20_run32Rows.map Grid.ofRows
private theorem box27768_7_gram20_run32_eq : (box27768_7_gram20_run0.bind (run row27768Orientation.signs 31 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432)) = box27768_7_gram20_run32 := by decide +kernel

private theorem box27768_7_gram20_run : box27768_7_gram19_left.bind (run row27768Orientation.signs 63 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432803287a18271732196504350925091509640954082b9b264715470548193925390536072605270429832753287a1827140514231435092509150954053105210) = box27768_7_gram20_run32 :=
  run_from_eq row27768Orientation.signs 32 31 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432803287a18271732196504350925091509640954082b9b264715470548193925390536072605270429832753287a1827140514231435092509150954053105210 box27768_7_gram20_run0_eq (box27768_7_gram20_run32_eq)

def box27768_7_gram20 : Tree 12 := .close 63 0x864086b996b898b696b4608460729832843280328271b490965092508640954086b982b971547054849381938093b0839053b4926072b062983275328432803287a18271732196504350925091509640954082b9b264715470548193925390536072605270429832753287a1827140514231435092509150954053105210
private theorem box27768_7_gram20_checked : box27768_7_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram20_run (by decide +kernel)

private def box27768_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram19_right.bind (run row27768Orientation.signs 32 0x428784b682b6b29696b4b2839253b342843287a1867182717621b49096506450954082b686a5715485938193b083a6539053b0626352615260527642604298327532803287a1827142514051423143509150954053105210))).map Grid.toRows)
private def box27768_7_gram21_run0 : Option (Grid 12) := box27768_7_gram21_run0Rows.map Grid.ofRows
private theorem box27768_7_gram21_run0_eq : (box27768_7_gram19_right.bind (run row27768Orientation.signs 32 0x428784b682b6b29696b4b2839253b342843287a1867182717621b49096506450954082b686a5715485938193b083a6539053b0626352615260527642604298327532803287a1827142514051423143509150954053105210)) = box27768_7_gram21_run0 := by decide +kernel

private def box27768_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram21_run0.bind (run row27768Orientation.signs 12 0x428784b682b6b29696b4b2839253b342843287a186718271))).map Grid.toRows)
private def box27768_7_gram21_run32 : Option (Grid 12) := box27768_7_gram21_run32Rows.map Grid.ofRows
private theorem box27768_7_gram21_run32_eq : (box27768_7_gram21_run0.bind (run row27768Orientation.signs 12 0x428784b682b6b29696b4b2839253b342843287a186718271)) = box27768_7_gram21_run32 := by decide +kernel

private theorem box27768_7_gram21_run : box27768_7_gram19_right.bind (run row27768Orientation.signs 44 0x428784b682b6b29696b4b2839253b342843287a1867182717621b49096506450954082b686a5715485938193b083a6539053b0626352615260527642604298327532803287a1827142514051423143509150954053105210) = box27768_7_gram21_run32 :=
  run_from_eq row27768Orientation.signs 32 12 0x428784b682b6b29696b4b2839253b342843287a1867182717621b49096506450954082b686a5715485938193b083a6539053b0626352615260527642604298327532803287a1827142514051423143509150954053105210 box27768_7_gram21_run0_eq (box27768_7_gram21_run32_eq)

def box27768_7_gram21 : Tree 12 := .close 44 0x428784b682b6b29696b4b2839253b342843287a1867182717621b49096506450954082b686a5715485938193b083a6539053b0626352615260527642604298327532803287a1827142514051423143509150954053105210
private theorem box27768_7_gram21_checked : box27768_7_gram21.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram21_run (by decide +kernel)

def box27768_7_gram19 : Tree 12 := .split 60 0x8193983287a182718193983287a182718193983287a182718193983287a18271a321819392536372983287a1827173219150954071548193925390539832753287a173219540709497549154715481938273983275328271732191508273925390539540905373a2a352a271a25142517321532152103210 0 5 (82163451310875) box27768_7_gram20 box27768_7_gram21
private theorem box27768_7_gram19_checked : box27768_7_gram19.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram19_run box27768_7_gram19_left_eq box27768_7_gram19_right_eq box27768_7_gram20_checked box27768_7_gram21_checked

def box27768_7_gram17 : Tree 12 := .split 8 0x91549540b26490534051423143505310 1 2 (70313428167759) box27768_7_gram18 box27768_7_gram19
private theorem box27768_7_gram17_checked : box27768_7_gram17.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram17_run box27768_7_gram17_left_eq box27768_7_gram17_right_eq box27768_7_gram18_checked box27768_7_gram19_checked

private def box27768_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram16_right.bind (run row27768Orientation.signs 7 0x73a2a32182a7a271a25140515210))).map Grid.toRows)
private def box27768_7_gram22_run0 : Option (Grid 12) := box27768_7_gram22_run0Rows.map Grid.ofRows
private theorem box27768_7_gram22_run0_eq : (box27768_7_gram16_right.bind (run row27768Orientation.signs 7 0x73a2a32182a7a271a25140515210)) = box27768_7_gram22_run0 := by decide +kernel

private theorem box27768_7_gram22_run : box27768_7_gram16_right.bind (run row27768Orientation.signs 7 0x73a2a32182a7a271a25140515210) = box27768_7_gram22_run0 :=
  box27768_7_gram22_run0_eq

private def box27768_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram22_run0 0 0 1 2 (70313428167759) false).map Grid.toRows)
private def box27768_7_gram22_left : Option (Grid 12) := box27768_7_gram22_leftRows.map Grid.ofRows
private theorem box27768_7_gram22_left_eq : splitChild? row27768Orientation.signs box27768_7_gram22_run0 0 0 1 2 (70313428167759) false = box27768_7_gram22_left := by decide +kernel

private def box27768_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram22_run0 0 0 1 2 (70313428167759) true).map Grid.toRows)
private def box27768_7_gram22_right : Option (Grid 12) := box27768_7_gram22_rightRows.map Grid.ofRows
private theorem box27768_7_gram22_right_eq : splitChild? row27768Orientation.signs box27768_7_gram22_run0 0 0 1 2 (70313428167759) true = box27768_7_gram22_right := by decide +kernel

private def box27768_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram22_left.bind (run row27768Orientation.signs 11 0x9832a32192539053637282a1a2717321532152103210))).map Grid.toRows)
private def box27768_7_gram23_run0 : Option (Grid 12) := box27768_7_gram23_run0Rows.map Grid.ofRows
private theorem box27768_7_gram23_run0_eq : (box27768_7_gram22_left.bind (run row27768Orientation.signs 11 0x9832a32192539053637282a1a2717321532152103210)) = box27768_7_gram23_run0 := by decide +kernel

private theorem box27768_7_gram23_run : box27768_7_gram22_left.bind (run row27768Orientation.signs 11 0x9832a32192539053637282a1a2717321532152103210) = box27768_7_gram23_run0 :=
  box27768_7_gram23_run0_eq

private def box27768_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram23_run0 0 0 0 5 (104814345689621) false).map Grid.toRows)
private def box27768_7_gram23_left : Option (Grid 12) := box27768_7_gram23_leftRows.map Grid.ofRows
private theorem box27768_7_gram23_left_eq : splitChild? row27768Orientation.signs box27768_7_gram23_run0 0 0 0 5 (104814345689621) false = box27768_7_gram23_left := by decide +kernel

private def box27768_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram23_run0 0 0 0 5 (104814345689621) true).map Grid.toRows)
private def box27768_7_gram23_right : Option (Grid 12) := box27768_7_gram23_rightRows.map Grid.ofRows
private theorem box27768_7_gram23_right_eq : splitChild? row27768Orientation.signs box27768_7_gram23_run0 0 0 0 5 (104814345689621) true = box27768_7_gram23_right := by decide +kernel

private def box27768_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram23_left.bind (run row27768Orientation.signs 32 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a59154859381939053983282a1a271a621965092509640954091547154819390539832753282a1a271732192509540b2649154715490536152605275324051423143509150954053105210))).map Grid.toRows)
private def box27768_7_gram24_run0 : Option (Grid 12) := box27768_7_gram24_run0Rows.map Grid.ofRows
private theorem box27768_7_gram24_run0_eq : (box27768_7_gram23_left.bind (run row27768Orientation.signs 32 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a59154859381939053983282a1a271a621965092509640954091547154819390539832753282a1a271732192509540b2649154715490536152605275324051423143509150954053105210)) = box27768_7_gram24_run0 := by decide +kernel

private def box27768_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram24_run0.bind (run row27768Orientation.signs 24 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a591548593819390539832))).map Grid.toRows)
private def box27768_7_gram24_run32 : Option (Grid 12) := box27768_7_gram24_run32Rows.map Grid.ofRows
private theorem box27768_7_gram24_run32_eq : (box27768_7_gram24_run0.bind (run row27768Orientation.signs 24 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a591548593819390539832)) = box27768_7_gram24_run32 := by decide +kernel

private theorem box27768_7_gram24_run : box27768_7_gram23_left.bind (run row27768Orientation.signs 56 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a59154859381939053983282a1a271a621965092509640954091547154819390539832753282a1a271732192509540b2649154715490536152605275324051423143509150954053105210) = box27768_7_gram24_run32 :=
  run_from_eq row27768Orientation.signs 32 24 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a59154859381939053983282a1a271a621965092509640954091547154819390539832753282a1a271732192509540b2649154715490536152605275324051423143509150954053105210 box27768_7_gram24_run0_eq (box27768_7_gram24_run32_eq)

def box27768_7_gram24 : Tree 12 := .close 56 0x826186b996b898b686a5859381936182983282a1a62196509250954086b996b898b682b686a59154859381939053983282a1a271a621965092509640954091547154819390539832753282a1a271732192509540b2649154715490536152605275324051423143509150954053105210
private theorem box27768_7_gram24_checked : box27768_7_gram24.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram24_run (by decide +kernel)

private def box27768_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram23_right.bind (run row27768Orientation.signs 32 0x409898b686a58593804396828472986282a1826186b996b8618798b682b68493819398328621965092509640954086b998b682b690539832a6218621762196504350925091509640954082b686a5b2648593a65392539053635261526052764242514051954053105210))).map Grid.toRows)
private def box27768_7_gram25_run0 : Option (Grid 12) := box27768_7_gram25_run0Rows.map Grid.ofRows
private theorem box27768_7_gram25_run0_eq : (box27768_7_gram23_right.bind (run row27768Orientation.signs 32 0x409898b686a58593804396828472986282a1826186b996b8618798b682b68493819398328621965092509640954086b998b682b690539832a6218621762196504350925091509640954082b686a5b2648593a65392539053635261526052764242514051954053105210)) = box27768_7_gram25_run0 := by decide +kernel

private def box27768_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram25_run0.bind (run row27768Orientation.signs 21 0x409898b686a58593804396828472986282a1826186b996b8618798b682b6849381939832862196509250))).map Grid.toRows)
private def box27768_7_gram25_run32 : Option (Grid 12) := box27768_7_gram25_run32Rows.map Grid.ofRows
private theorem box27768_7_gram25_run32_eq : (box27768_7_gram25_run0.bind (run row27768Orientation.signs 21 0x409898b686a58593804396828472986282a1826186b996b8618798b682b6849381939832862196509250)) = box27768_7_gram25_run32 := by decide +kernel

private theorem box27768_7_gram25_run : box27768_7_gram23_right.bind (run row27768Orientation.signs 53 0x409898b686a58593804396828472986282a1826186b996b8618798b682b68493819398328621965092509640954086b998b682b690539832a6218621762196504350925091509640954082b686a5b2648593a65392539053635261526052764242514051954053105210) = box27768_7_gram25_run32 :=
  run_from_eq row27768Orientation.signs 32 21 0x409898b686a58593804396828472986282a1826186b996b8618798b682b68493819398328621965092509640954086b998b682b690539832a6218621762196504350925091509640954082b686a5b2648593a65392539053635261526052764242514051954053105210 box27768_7_gram25_run0_eq (box27768_7_gram25_run32_eq)

def box27768_7_gram25 : Tree 12 := .close 53 0x409898b686a58593804396828472986282a1826186b996b8618798b682b68493819398328621965092509640954086b998b682b690539832a6218621762196504350925091509640954082b686a5b2648593a65392539053635261526052764242514051954053105210
private theorem box27768_7_gram25_checked : box27768_7_gram25.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram25_run (by decide +kernel)

def box27768_7_gram23 : Tree 12 := .split 11 0x9832a32192539053637282a1a2717321532152103210 0 5 (104814345689621) box27768_7_gram24 box27768_7_gram25
private theorem box27768_7_gram23_checked : box27768_7_gram23.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27768_7_gram23_run box27768_7_gram23_left_eq box27768_7_gram23_right_eq box27768_7_gram24_checked box27768_7_gram25_checked

private def box27768_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram22_right.bind (run row27768Orientation.signs 4 0x8273764273213210))).map Grid.toRows)
private def box27768_7_gram26_run0 : Option (Grid 12) := box27768_7_gram26_run0Rows.map Grid.ofRows
private theorem box27768_7_gram26_run0_eq : (box27768_7_gram22_right.bind (run row27768Orientation.signs 4 0x8273764273213210)) = box27768_7_gram26_run0 := by decide +kernel

private theorem box27768_7_gram26_run : box27768_7_gram22_right.bind (run row27768Orientation.signs 4 0x8273764273213210) = box27768_7_gram26_run0 :=
  box27768_7_gram26_run0_eq

private def box27768_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram26_run0 0 0 0 5 (104814345689621) false).map Grid.toRows)
private def box27768_7_gram26_left : Option (Grid 12) := box27768_7_gram26_leftRows.map Grid.ofRows
private theorem box27768_7_gram26_left_eq : splitChild? row27768Orientation.signs box27768_7_gram26_run0 0 0 0 5 (104814345689621) false = box27768_7_gram26_left := by decide +kernel

private def box27768_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_7_gram26_run0 0 0 0 5 (104814345689621) true).map Grid.toRows)
private def box27768_7_gram26_right : Option (Grid 12) := box27768_7_gram26_rightRows.map Grid.ofRows
private theorem box27768_7_gram26_right_eq : splitChild? row27768Orientation.signs box27768_7_gram26_run0 0 0 0 5 (104814345689621) true = box27768_7_gram26_right := by decide +kernel

private def box27768_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram26_left.bind (run row27768Orientation.signs 26 0x862186b982b996b898b6b29682739253983286718271762173219650964095407154925390536152605275324051954053105210))).map Grid.toRows)
private def box27768_7_gram27_run0 : Option (Grid 12) := box27768_7_gram27_run0Rows.map Grid.ofRows
private theorem box27768_7_gram27_run0_eq : (box27768_7_gram26_left.bind (run row27768Orientation.signs 26 0x862186b982b996b898b6b29682739253983286718271762173219650964095407154925390536152605275324051954053105210)) = box27768_7_gram27_run0 := by decide +kernel

private theorem box27768_7_gram27_run : box27768_7_gram26_left.bind (run row27768Orientation.signs 26 0x862186b982b996b898b6b29682739253983286718271762173219650964095407154925390536152605275324051954053105210) = box27768_7_gram27_run0 :=
  box27768_7_gram27_run0_eq

def box27768_7_gram27 : Tree 12 := .close 26 0x862186b982b996b898b6b29682739253983286718271762173219650964095407154925390536152605275324051954053105210
private theorem box27768_7_gram27_checked : box27768_7_gram27.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box27768_7_gram27_run (by decide +kernel)

private def box27768_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_7_gram26_right.bind (run row27768Orientation.signs 22 0x81628132826186b996b898b682b6983286717621965096409540b26492539053615260524251405153105210))).map Grid.toRows)
private def box27768_7_gram28_run0 : Option (Grid 12) := box27768_7_gram28_run0Rows.map Grid.ofRows
private theorem box27768_7_gram28_run0_eq : (box27768_7_gram26_right.bind (run row27768Orientation.signs 22 0x81628132826186b996b898b682b6983286717621965096409540b26492539053615260524251405153105210)) = box27768_7_gram28_run0 := by decide +kernel

private theorem box27768_7_gram28_run : box27768_7_gram26_right.bind (run row27768Orientation.signs 22 0x81628132826186b996b898b682b6983286717621965096409540b26492539053615260524251405153105210) = box27768_7_gram28_run0 :=
  box27768_7_gram28_run0_eq

def box27768_7_gram28 : Tree 12 := .close 22 0x81628132826186b996b898b682b6983286717621965096409540b26492539053615260524251405153105210
private theorem box27768_7_gram28_checked : box27768_7_gram28.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box27768_7_gram28_run (by decide +kernel)

def box27768_7_gram26 : Tree 12 := .split 4 0x8273764273213210 0 5 (104814345689621) box27768_7_gram27 box27768_7_gram28
private theorem box27768_7_gram26_checked : box27768_7_gram26.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram26_run box27768_7_gram26_left_eq box27768_7_gram26_right_eq box27768_7_gram27_checked box27768_7_gram28_checked

def box27768_7_gram22 : Tree 12 := .split 7 0x73a2a32182a7a271a25140515210 1 2 (70313428167759) box27768_7_gram23 box27768_7_gram26
private theorem box27768_7_gram22_checked : box27768_7_gram22.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram22_run box27768_7_gram22_left_eq box27768_7_gram22_right_eq box27768_7_gram23_checked box27768_7_gram26_checked

def box27768_7_gram16 : Tree 12 := .split 1 0x3210 0 5 (93488898500248) box27768_7_gram17 box27768_7_gram22
private theorem box27768_7_gram16_checked : box27768_7_gram16.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram16_run box27768_7_gram16_left_eq box27768_7_gram16_right_eq box27768_7_gram17_checked box27768_7_gram22_checked

def box27768_7_gram6 : Tree 12 := .split 0 0x0 1 2 (53924485936099) box27768_7_gram7 box27768_7_gram16
theorem box27768_7_gram6_checked : box27768_7_gram6.checkToFrom row27768Orientation.signs (fun _ => false) box27768_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_7_gram6_run box27768_7_gram6_left_eq box27768_7_gram6_right_eq box27768_7_gram7_checked box27768_7_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
