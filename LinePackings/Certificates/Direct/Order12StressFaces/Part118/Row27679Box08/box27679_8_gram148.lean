module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box08.Bounds

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram130_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_8_gram148_run0 : Option (Grid 12) := box27679_8_gram148_run0Rows.map Grid.ofRows
private theorem box27679_8_gram148_run0_eq : (box27679_8_gram130_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_8_gram148_run0 := by decide +kernel

private theorem box27679_8_gram148_run : box27679_8_gram130_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_8_gram148_run0 :=
  box27679_8_gram148_run0_eq

private def box27679_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram148_run0 0 0 3 4 (157007243995578) false).map Grid.toRows)
private def box27679_8_gram148_left : Option (Grid 12) := box27679_8_gram148_leftRows.map Grid.ofRows
private theorem box27679_8_gram148_left_eq : splitChild? row27679Orientation.signs box27679_8_gram148_run0 0 0 3 4 (157007243995578) false = box27679_8_gram148_left := by decide +kernel

private def box27679_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram148_run0 0 0 3 4 (157007243995578) true).map Grid.toRows)
private def box27679_8_gram148_right : Option (Grid 12) := box27679_8_gram148_rightRows.map Grid.ofRows
private theorem box27679_8_gram148_right_eq : splitChild? row27679Orientation.signs box27679_8_gram148_run0 0 0 3 4 (157007243995578) true = box27679_8_gram148_right := by decide +kernel

private def box27679_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram148_left.bind (run row27679Orientation.signs 5 0xb741b193765391434031))).map Grid.toRows)
private def box27679_8_gram149_run0 : Option (Grid 12) := box27679_8_gram149_run0Rows.map Grid.ofRows
private theorem box27679_8_gram149_run0_eq : (box27679_8_gram148_left.bind (run row27679Orientation.signs 5 0xb741b193765391434031)) = box27679_8_gram149_run0 := by decide +kernel

private theorem box27679_8_gram149_run : box27679_8_gram148_left.bind (run row27679Orientation.signs 5 0xb741b193765391434031) = box27679_8_gram149_run0 :=
  box27679_8_gram149_run0_eq

private def box27679_8_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram149_run0 0 0 1 7 (-70551621262255) false).map Grid.toRows)
private def box27679_8_gram149_left : Option (Grid 12) := box27679_8_gram149_leftRows.map Grid.ofRows
private theorem box27679_8_gram149_left_eq : splitChild? row27679Orientation.signs box27679_8_gram149_run0 0 0 1 7 (-70551621262255) false = box27679_8_gram149_left := by decide +kernel

private def box27679_8_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram149_run0 0 0 1 7 (-70551621262255) true).map Grid.toRows)
private def box27679_8_gram149_right : Option (Grid 12) := box27679_8_gram149_rightRows.map Grid.ofRows
private theorem box27679_8_gram149_right_eq : splitChild? row27679Orientation.signs box27679_8_gram149_run0 0 0 1 7 (-70551621262255) true = box27679_8_gram149_right := by decide +kernel

private def box27679_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram149_left.bind (run row27679Orientation.signs 3 0xa89798719741))).map Grid.toRows)
private def box27679_8_gram150_run0 : Option (Grid 12) := box27679_8_gram150_run0Rows.map Grid.ofRows
private theorem box27679_8_gram150_run0_eq : (box27679_8_gram149_left.bind (run row27679Orientation.signs 3 0xa89798719741)) = box27679_8_gram150_run0 := by decide +kernel

private theorem box27679_8_gram150_run : box27679_8_gram149_left.bind (run row27679Orientation.signs 3 0xa89798719741) = box27679_8_gram150_run0 :=
  box27679_8_gram150_run0_eq

private def box27679_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram150_run0 0 0 3 4 (151996687765045) false).map Grid.toRows)
private def box27679_8_gram150_left : Option (Grid 12) := box27679_8_gram150_leftRows.map Grid.ofRows
private theorem box27679_8_gram150_left_eq : splitChild? row27679Orientation.signs box27679_8_gram150_run0 0 0 3 4 (151996687765045) false = box27679_8_gram150_left := by decide +kernel

private def box27679_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram150_run0 0 0 3 4 (151996687765045) true).map Grid.toRows)
private def box27679_8_gram150_right : Option (Grid 12) := box27679_8_gram150_rightRows.map Grid.ofRows
private theorem box27679_8_gram150_right_eq : splitChild? row27679Orientation.signs box27679_8_gram150_run0 0 0 3 4 (151996687765045) true = box27679_8_gram150_right := by decide +kernel

private def box27679_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram150_left.bind (run row27679Orientation.signs 32 0x10636072769160919761603161a5a673a371a387a187a895a165a6739571857185a7a897a3976197a17575a3a97375637632987197413270a397a3878173984391439043734170414031))).map Grid.toRows)
private def box27679_8_gram151_run0 : Option (Grid 12) := box27679_8_gram151_run0Rows.map Grid.ofRows
private theorem box27679_8_gram151_run0_eq : (box27679_8_gram150_left.bind (run row27679Orientation.signs 32 0x10636072769160919761603161a5a673a371a387a187a895a165a6739571857185a7a897a3976197a17575a3a97375637632987197413270a397a3878173984391439043734170414031)) = box27679_8_gram151_run0 := by decide +kernel

private def box27679_8_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram151_run0.bind (run row27679Orientation.signs 5 0x10636072769160919761))).map Grid.toRows)
private def box27679_8_gram151_run32 : Option (Grid 12) := box27679_8_gram151_run32Rows.map Grid.ofRows
private theorem box27679_8_gram151_run32_eq : (box27679_8_gram151_run0.bind (run row27679Orientation.signs 5 0x10636072769160919761)) = box27679_8_gram151_run32 := by decide +kernel

private theorem box27679_8_gram151_run : box27679_8_gram150_left.bind (run row27679Orientation.signs 37 0x10636072769160919761603161a5a673a371a387a187a895a165a6739571857185a7a897a3976197a17575a3a97375637632987197413270a397a3878173984391439043734170414031) = box27679_8_gram151_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x10636072769160919761603161a5a673a371a387a187a895a165a6739571857185a7a897a3976197a17575a3a97375637632987197413270a397a3878173984391439043734170414031 box27679_8_gram151_run0_eq (box27679_8_gram151_run32_eq)

def box27679_8_gram151 : Tree 12 := .close 37 0x10636072769160919761603161a5a673a371a387a187a895a165a6739571857185a7a897a3976197a17575a3a97375637632987197413270a397a3878173984391439043734170414031
private theorem box27679_8_gram151_checked : box27679_8_gram151.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram150_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram151_run (by decide +kernel)

private def box27679_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram150_right.bind (run row27679Orientation.signs 27 0x7062769160919761603161a5a673a371a387a187a165a673a132a897a397619721737632987197413270a38791439043734170414031))).map Grid.toRows)
private def box27679_8_gram152_run0 : Option (Grid 12) := box27679_8_gram152_run0Rows.map Grid.ofRows
private theorem box27679_8_gram152_run0_eq : (box27679_8_gram150_right.bind (run row27679Orientation.signs 27 0x7062769160919761603161a5a673a371a387a187a165a673a132a897a397619721737632987197413270a38791439043734170414031)) = box27679_8_gram152_run0 := by decide +kernel

private theorem box27679_8_gram152_run : box27679_8_gram150_right.bind (run row27679Orientation.signs 27 0x7062769160919761603161a5a673a371a387a187a165a673a132a897a397619721737632987197413270a38791439043734170414031) = box27679_8_gram152_run0 :=
  box27679_8_gram152_run0_eq

def box27679_8_gram152 : Tree 12 := .close 27 0x7062769160919761603161a5a673a371a387a187a165a673a132a897a397619721737632987197413270a38791439043734170414031
private theorem box27679_8_gram152_checked : box27679_8_gram152.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram150_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram152_run (by decide +kernel)

def box27679_8_gram150 : Tree 12 := .split 3 0xa89798719741 3 4 (151996687765045) box27679_8_gram151 box27679_8_gram152
private theorem box27679_8_gram150_checked : box27679_8_gram150.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram149_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram150_run box27679_8_gram150_left_eq box27679_8_gram150_right_eq box27679_8_gram151_checked box27679_8_gram152_checked

private def box27679_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram149_right.bind (run row27679Orientation.signs 26 0x547175a3756353415471756353415471756353415471756353415471a3877563763253413270a8b7a397b7815471974173417041))).map Grid.toRows)
private def box27679_8_gram153_run0 : Option (Grid 12) := box27679_8_gram153_run0Rows.map Grid.ofRows
private theorem box27679_8_gram153_run0_eq : (box27679_8_gram149_right.bind (run row27679Orientation.signs 26 0x547175a3756353415471756353415471756353415471756353415471a3877563763253413270a8b7a397b7815471974173417041)) = box27679_8_gram153_run0 := by decide +kernel

private theorem box27679_8_gram153_run : box27679_8_gram149_right.bind (run row27679Orientation.signs 26 0x547175a3756353415471756353415471756353415471756353415471a3877563763253413270a8b7a397b7815471974173417041) = box27679_8_gram153_run0 :=
  box27679_8_gram153_run0_eq

private def box27679_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram153_run0 0 0 3 4 (151996687765045) false).map Grid.toRows)
private def box27679_8_gram153_left : Option (Grid 12) := box27679_8_gram153_leftRows.map Grid.ofRows
private theorem box27679_8_gram153_left_eq : splitChild? row27679Orientation.signs box27679_8_gram153_run0 0 0 3 4 (151996687765045) false = box27679_8_gram153_left := by decide +kernel

private def box27679_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram153_run0 0 0 3 4 (151996687765045) true).map Grid.toRows)
private def box27679_8_gram153_right : Option (Grid 12) := box27679_8_gram153_rightRows.map Grid.ofRows
private theorem box27679_8_gram153_right_eq : splitChild? row27679Orientation.signs box27679_8_gram153_run0 0 0 3 4 (151996687765045) true = box27679_8_gram153_right := by decide +kernel

private def box27679_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram153_left.bind (run row27679Orientation.signs 32 0x917676a561a5a675976576a375a37563a6539571a3715341a387a187a895a16575a3a973a67395718571547185a76197a387a365a673756376329741534198313270a39798439143734170414031))).map Grid.toRows)
private def box27679_8_gram154_run0 : Option (Grid 12) := box27679_8_gram154_run0Rows.map Grid.ofRows
private theorem box27679_8_gram154_run0_eq : (box27679_8_gram153_left.bind (run row27679Orientation.signs 32 0x917676a561a5a675976576a375a37563a6539571a3715341a387a187a895a16575a3a973a67395718571547185a76197a387a365a673756376329741534198313270a39798439143734170414031)) = box27679_8_gram154_run0 := by decide +kernel

private def box27679_8_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram154_run0.bind (run row27679Orientation.signs 7 0x917676a561a5a675976576a375a3))).map Grid.toRows)
private def box27679_8_gram154_run32 : Option (Grid 12) := box27679_8_gram154_run32Rows.map Grid.ofRows
private theorem box27679_8_gram154_run32_eq : (box27679_8_gram154_run0.bind (run row27679Orientation.signs 7 0x917676a561a5a675976576a375a3)) = box27679_8_gram154_run32 := by decide +kernel

private theorem box27679_8_gram154_run : box27679_8_gram153_left.bind (run row27679Orientation.signs 39 0x917676a561a5a675976576a375a37563a6539571a3715341a387a187a895a16575a3a973a67395718571547185a76197a387a365a673756376329741534198313270a39798439143734170414031) = box27679_8_gram154_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x917676a561a5a675976576a375a37563a6539571a3715341a387a187a895a16575a3a973a67395718571547185a76197a387a365a673756376329741534198313270a39798439143734170414031 box27679_8_gram154_run0_eq (box27679_8_gram154_run32_eq)

def box27679_8_gram154 : Tree 12 := .close 39 0x917676a561a5a675976576a375a37563a6539571a3715341a387a187a895a16575a3a973a67395718571547185a76197a387a365a673756376329741534198313270a39798439143734170414031
private theorem box27679_8_gram154_checked : box27679_8_gram154.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram153_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram154_run (by decide +kernel)

private def box27679_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram153_right.bind (run row27679Orientation.signs 32 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a371534192706197a387a187a895a17575a3a97321737563763298719571857154719741327085a7a387a36575a38193a673756398439143904376327341534170414031))).map Grid.toRows)
private def box27679_8_gram155_run0 : Option (Grid 12) := box27679_8_gram155_run0Rows.map Grid.ofRows
private theorem box27679_8_gram155_run0_eq : (box27679_8_gram153_right.bind (run row27679Orientation.signs 32 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a371534192706197a387a187a895a17575a3a97321737563763298719571857154719741327085a7a387a36575a38193a673756398439143904376327341534170414031)) = box27679_8_gram155_run0 := by decide +kernel

private def box27679_8_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram155_run0.bind (run row27679Orientation.signs 17 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a3715341))).map Grid.toRows)
private def box27679_8_gram155_run32 : Option (Grid 12) := box27679_8_gram155_run32Rows.map Grid.ofRows
private theorem box27679_8_gram155_run32_eq : (box27679_8_gram155_run0.bind (run row27679Orientation.signs 17 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a3715341)) = box27679_8_gram155_run32 := by decide +kernel

private theorem box27679_8_gram155_run : box27679_8_gram153_right.bind (run row27679Orientation.signs 49 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a371534192706197a387a187a895a17575a3a97321737563763298719571857154719741327085a7a387a36575a38193a673756398439143904376327341534170414031) = box27679_8_gram155_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a371534192706197a387a187a895a17575a3a97321737563763298719571857154719741327085a7a387a36575a38193a673756398439143904376327341534170414031 box27679_8_gram155_run0_eq (box27679_8_gram155_run32_eq)

def box27679_8_gram155 : Tree 12 := .close 49 0x21969276217676a561a521a5a675a17575a3a673a273527375635263a653a371534192706197a387a187a895a17575a3a97321737563763298719571857154719741327085a7a387a36575a38193a673756398439143904376327341534170414031
private theorem box27679_8_gram155_checked : box27679_8_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram153_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram155_run (by decide +kernel)

def box27679_8_gram153 : Tree 12 := .split 26 0x547175a3756353415471756353415471756353415471756353415471a3877563763253413270a8b7a397b7815471974173417041 3 4 (151996687765045) box27679_8_gram154 box27679_8_gram155
private theorem box27679_8_gram153_checked : box27679_8_gram153.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram149_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram153_run box27679_8_gram153_left_eq box27679_8_gram153_right_eq box27679_8_gram154_checked box27679_8_gram155_checked

def box27679_8_gram149 : Tree 12 := .split 5 0xb741b193765391434031 1 7 (-70551621262255) box27679_8_gram150 box27679_8_gram153
private theorem box27679_8_gram149_checked : box27679_8_gram149.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram148_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram149_run box27679_8_gram149_left_eq box27679_8_gram149_right_eq box27679_8_gram150_checked box27679_8_gram153_checked

private def box27679_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram148_right.bind (run row27679Orientation.signs 15 0xa8b7b781b193b7409140b384b184b0848193984391439043804370414031))).map Grid.toRows)
private def box27679_8_gram156_run0 : Option (Grid 12) := box27679_8_gram156_run0Rows.map Grid.ofRows
private theorem box27679_8_gram156_run0_eq : (box27679_8_gram148_right.bind (run row27679Orientation.signs 15 0xa8b7b781b193b7409140b384b184b0848193984391439043804370414031)) = box27679_8_gram156_run0 := by decide +kernel

private theorem box27679_8_gram156_run : box27679_8_gram148_right.bind (run row27679Orientation.signs 15 0xa8b7b781b193b7409140b384b184b0848193984391439043804370414031) = box27679_8_gram156_run0 :=
  box27679_8_gram156_run0_eq

private def box27679_8_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram156_run0 0 0 1 7 (-70551621262255) false).map Grid.toRows)
private def box27679_8_gram156_left : Option (Grid 12) := box27679_8_gram156_leftRows.map Grid.ofRows
private theorem box27679_8_gram156_left_eq : splitChild? row27679Orientation.signs box27679_8_gram156_run0 0 0 1 7 (-70551621262255) false = box27679_8_gram156_left := by decide +kernel

private def box27679_8_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram156_run0 0 0 1 7 (-70551621262255) true).map Grid.toRows)
private def box27679_8_gram156_right : Option (Grid 12) := box27679_8_gram156_rightRows.map Grid.ofRows
private theorem box27679_8_gram156_right_eq : splitChild? row27679Orientation.signs box27679_8_gram156_run0 0 0 1 7 (-70551621262255) true = box27679_8_gram156_right := by decide +kernel

private def box27679_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram156_left.bind (run row27679Orientation.signs 2 0xa3979741))).map Grid.toRows)
private def box27679_8_gram157_run0 : Option (Grid 12) := box27679_8_gram157_run0Rows.map Grid.ofRows
private theorem box27679_8_gram157_run0_eq : (box27679_8_gram156_left.bind (run row27679Orientation.signs 2 0xa3979741)) = box27679_8_gram157_run0 := by decide +kernel

private theorem box27679_8_gram157_run : box27679_8_gram156_left.bind (run row27679Orientation.signs 2 0xa3979741) = box27679_8_gram157_run0 :=
  box27679_8_gram157_run0_eq

private def box27679_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram157_run0 0 0 3 4 (162017800226111) false).map Grid.toRows)
private def box27679_8_gram157_left : Option (Grid 12) := box27679_8_gram157_leftRows.map Grid.ofRows
private theorem box27679_8_gram157_left_eq : splitChild? row27679Orientation.signs box27679_8_gram157_run0 0 0 3 4 (162017800226111) false = box27679_8_gram157_left := by decide +kernel

private def box27679_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram157_run0 0 0 3 4 (162017800226111) true).map Grid.toRows)
private def box27679_8_gram157_right : Option (Grid 12) := box27679_8_gram157_rightRows.map Grid.ofRows
private theorem box27679_8_gram157_right_eq : splitChild? row27679Orientation.signs box27679_8_gram157_run0 0 0 3 4 (162017800226111) true = box27679_8_gram157_right := by decide +kernel

private def box27679_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram157_left.bind (run row27679Orientation.signs 32 0x976161a5a673a371a387a187a895a165a673a1329571857185a7a8976197a36575a3a973a673217375637632974198313270a397a387819398439143734170414031))).map Grid.toRows)
private def box27679_8_gram158_run0 : Option (Grid 12) := box27679_8_gram158_run0Rows.map Grid.ofRows
private theorem box27679_8_gram158_run0_eq : (box27679_8_gram157_left.bind (run row27679Orientation.signs 32 0x976161a5a673a371a387a187a895a165a673a1329571857185a7a8976197a36575a3a973a673217375637632974198313270a397a387819398439143734170414031)) = box27679_8_gram158_run0 := by decide +kernel

private def box27679_8_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram158_run0.bind (run row27679Orientation.signs 1 0x9761))).map Grid.toRows)
private def box27679_8_gram158_run32 : Option (Grid 12) := box27679_8_gram158_run32Rows.map Grid.ofRows
private theorem box27679_8_gram158_run32_eq : (box27679_8_gram158_run0.bind (run row27679Orientation.signs 1 0x9761)) = box27679_8_gram158_run32 := by decide +kernel

private theorem box27679_8_gram158_run : box27679_8_gram157_left.bind (run row27679Orientation.signs 33 0x976161a5a673a371a387a187a895a165a673a1329571857185a7a8976197a36575a3a973a673217375637632974198313270a397a387819398439143734170414031) = box27679_8_gram158_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x976161a5a673a371a387a187a895a165a673a1329571857185a7a8976197a36575a3a973a673217375637632974198313270a397a387819398439143734170414031 box27679_8_gram158_run0_eq (box27679_8_gram158_run32_eq)

def box27679_8_gram158 : Tree 12 := .close 33 0x976161a5a673a371a387a187a895a165a673a1329571857185a7a8976197a36575a3a973a673217375637632974198313270a397a387819398439143734170414031
private theorem box27679_8_gram158_checked : box27679_8_gram158.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram157_left = true :=
  Tree.checkToFrom_close_eq box27679_8_gram158_run (by decide +kernel)

private def box27679_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram157_right.bind (run row27679Orientation.signs 25 0x976161a5a673a371a341a470a187a087a165a673a8976197a365a6737632974198313270a387819398439143734170414031))).map Grid.toRows)
private def box27679_8_gram159_run0 : Option (Grid 12) := box27679_8_gram159_run0Rows.map Grid.ofRows
private theorem box27679_8_gram159_run0_eq : (box27679_8_gram157_right.bind (run row27679Orientation.signs 25 0x976161a5a673a371a341a470a187a087a165a673a8976197a365a6737632974198313270a387819398439143734170414031)) = box27679_8_gram159_run0 := by decide +kernel

private theorem box27679_8_gram159_run : box27679_8_gram157_right.bind (run row27679Orientation.signs 25 0x976161a5a673a371a341a470a187a087a165a673a8976197a365a6737632974198313270a387819398439143734170414031) = box27679_8_gram159_run0 :=
  box27679_8_gram159_run0_eq

def box27679_8_gram159 : Tree 12 := .close 25 0x976161a5a673a371a341a470a187a087a165a673a8976197a365a6737632974198313270a387819398439143734170414031
private theorem box27679_8_gram159_checked : box27679_8_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram157_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram159_run (by decide +kernel)

def box27679_8_gram157 : Tree 12 := .split 2 0xa3979741 3 4 (162017800226111) box27679_8_gram158 box27679_8_gram159
private theorem box27679_8_gram157_checked : box27679_8_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram156_left = true :=
  Tree.checkToFrom_split_eq box27679_8_gram157_run box27679_8_gram157_left_eq box27679_8_gram157_right_eq box27679_8_gram158_checked box27679_8_gram159_checked

private def box27679_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram156_right.bind (run row27679Orientation.signs 32 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341a16575a3a6735471a371a341a165a6737563a471a3415341a165a673a4715471a341a470a187a08761737563763253413270a8b7a397b7815471974173417041))).map Grid.toRows)
private def box27679_8_gram160_run0 : Option (Grid 12) := box27679_8_gram160_run0Rows.map Grid.ofRows
private theorem box27679_8_gram160_run0_eq : (box27679_8_gram156_right.bind (run row27679Orientation.signs 32 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341a16575a3a6735471a371a341a165a6737563a471a3415341a165a673a4715471a341a470a187a08761737563763253413270a8b7a397b7815471974173417041)) = box27679_8_gram160_run0 := by decide +kernel

private def box27679_8_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram160_run0.bind (run row27679Orientation.signs 32 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341))).map Grid.toRows)
private def box27679_8_gram160_run32 : Option (Grid 12) := box27679_8_gram160_run32Rows.map Grid.ofRows
private theorem box27679_8_gram160_run32_eq : (box27679_8_gram160_run0.bind (run row27679Orientation.signs 32 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341)) = box27679_8_gram160_run32 := by decide +kernel

private def box27679_8_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram160_run32.bind (run row27679Orientation.signs 20 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971))).map Grid.toRows)
private def box27679_8_gram160_run64 : Option (Grid 12) := box27679_8_gram160_run64Rows.map Grid.ofRows
private theorem box27679_8_gram160_run64_eq : (box27679_8_gram160_run32.bind (run row27679Orientation.signs 20 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971)) = box27679_8_gram160_run64 := by decide +kernel

private theorem box27679_8_gram160_run : box27679_8_gram156_right.bind (run row27679Orientation.signs 84 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341a16575a3a6735471a371a341a165a6737563a471a3415341a165a673a4715471a341a470a187a08761737563763253413270a8b7a397b7815471974173417041) = box27679_8_gram160_run64 :=
  run_from_eq row27679Orientation.signs 32 52 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341a16575a3a6735471a371a341a165a6737563a471a3415341a165a673a4715471a341a470a187a08761737563763253413270a8b7a397b7815471974173417041 box27679_8_gram160_run0_eq (run_from_eq row27679Orientation.signs 32 20 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341 box27679_8_gram160_run32_eq (box27679_8_gram160_run64_eq))

def box27679_8_gram160 : Tree 12 := .close 84 0x706276917631603161a5a673a3b8a187a365a673a8715341a8b7a187a895a365a165a673b781a971a34185a7b1a5a365a16575a3a6737563b571957185715471a3415341a365a16575a3a67375635471a371a3415341a16575a3a6737563a4715471a371a3415341a16575a3a6735471a371a341a165a6737563a471a3415341a165a673a4715471a341a470a187a08761737563763253413270a8b7a397b7815471974173417041
private theorem box27679_8_gram160_checked : box27679_8_gram160.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram156_right = true :=
  Tree.checkToFrom_close_eq box27679_8_gram160_run (by decide +kernel)

def box27679_8_gram156 : Tree 12 := .split 15 0xa8b7b781b193b7409140b384b184b0848193984391439043804370414031 1 7 (-70551621262255) box27679_8_gram157 box27679_8_gram160
private theorem box27679_8_gram156_checked : box27679_8_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram148_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram156_run box27679_8_gram156_left_eq box27679_8_gram156_right_eq box27679_8_gram157_checked box27679_8_gram160_checked

def box27679_8_gram148 : Tree 12 := .split 2 0x70317341 3 4 (157007243995578) box27679_8_gram149 box27679_8_gram156
theorem box27679_8_gram148_checked : box27679_8_gram148.checkToFrom row27679Orientation.signs (fun _ => false) box27679_8_gram130_right = true :=
  Tree.checkToFrom_split_eq box27679_8_gram148_run box27679_8_gram148_left_eq box27679_8_gram148_right_eq box27679_8_gram149_checked box27679_8_gram156_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
