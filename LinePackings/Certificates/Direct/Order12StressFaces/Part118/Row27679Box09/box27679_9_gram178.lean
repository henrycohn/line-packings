module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram156_right.bind (run row27679Orientation.signs 3 0x7031b7417341))).map Grid.toRows)
private def box27679_9_gram178_run0 : Option (Grid 12) := box27679_9_gram178_run0Rows.map Grid.ofRows
private theorem box27679_9_gram178_run0_eq : (box27679_9_gram156_right.bind (run row27679Orientation.signs 3 0x7031b7417341)) = box27679_9_gram178_run0 := by decide +kernel

private theorem box27679_9_gram178_run : box27679_9_gram156_right.bind (run row27679Orientation.signs 3 0x7031b7417341) = box27679_9_gram178_run0 :=
  box27679_9_gram178_run0_eq

private def box27679_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram178_run0 0 0 3 4 (156774339299916) false).map Grid.toRows)
private def box27679_9_gram178_left : Option (Grid 12) := box27679_9_gram178_leftRows.map Grid.ofRows
private theorem box27679_9_gram178_left_eq : splitChild? row27679Orientation.signs box27679_9_gram178_run0 0 0 3 4 (156774339299916) false = box27679_9_gram178_left := by decide +kernel

private def box27679_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram178_run0 0 0 3 4 (156774339299916) true).map Grid.toRows)
private def box27679_9_gram178_right : Option (Grid 12) := box27679_9_gram178_rightRows.map Grid.ofRows
private theorem box27679_9_gram178_right_eq : splitChild? row27679Orientation.signs box27679_9_gram178_run0 0 0 3 4 (156774339299916) true = box27679_9_gram178_right := by decide +kernel

private def box27679_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram178_left.bind (run row27679Orientation.signs 4 0xb193765391434031))).map Grid.toRows)
private def box27679_9_gram179_run0 : Option (Grid 12) := box27679_9_gram179_run0Rows.map Grid.ofRows
private theorem box27679_9_gram179_run0_eq : (box27679_9_gram178_left.bind (run row27679Orientation.signs 4 0xb193765391434031)) = box27679_9_gram179_run0 := by decide +kernel

private theorem box27679_9_gram179_run : box27679_9_gram178_left.bind (run row27679Orientation.signs 4 0xb193765391434031) = box27679_9_gram179_run0 :=
  box27679_9_gram179_run0_eq

private def box27679_9_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram179_run0 0 0 1 7 (-70684718173560) false).map Grid.toRows)
private def box27679_9_gram179_left : Option (Grid 12) := box27679_9_gram179_leftRows.map Grid.ofRows
private theorem box27679_9_gram179_left_eq : splitChild? row27679Orientation.signs box27679_9_gram179_run0 0 0 1 7 (-70684718173560) false = box27679_9_gram179_left := by decide +kernel

private def box27679_9_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram179_run0 0 0 1 7 (-70684718173560) true).map Grid.toRows)
private def box27679_9_gram179_right : Option (Grid 12) := box27679_9_gram179_rightRows.map Grid.ofRows
private theorem box27679_9_gram179_right_eq : splitChild? row27679Orientation.signs box27679_9_gram179_run0 0 0 1 7 (-70684718173560) true = box27679_9_gram179_right := by decide +kernel

private def box27679_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram179_left.bind (run row27679Orientation.signs 7 0x867276323270a897987197417041))).map Grid.toRows)
private def box27679_9_gram180_run0 : Option (Grid 12) := box27679_9_gram180_run0Rows.map Grid.ofRows
private theorem box27679_9_gram180_run0_eq : (box27679_9_gram179_left.bind (run row27679Orientation.signs 7 0x867276323270a897987197417041)) = box27679_9_gram180_run0 := by decide +kernel

private theorem box27679_9_gram180_run : box27679_9_gram179_left.bind (run row27679Orientation.signs 7 0x867276323270a897987197417041) = box27679_9_gram180_run0 :=
  box27679_9_gram180_run0_eq

private def box27679_9_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram180_run0 0 0 3 4 (151809042441708) false).map Grid.toRows)
private def box27679_9_gram180_left : Option (Grid 12) := box27679_9_gram180_leftRows.map Grid.ofRows
private theorem box27679_9_gram180_left_eq : splitChild? row27679Orientation.signs box27679_9_gram180_run0 0 0 3 4 (151809042441708) false = box27679_9_gram180_left := by decide +kernel

private def box27679_9_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram180_run0 0 0 3 4 (151809042441708) true).map Grid.toRows)
private def box27679_9_gram180_right : Option (Grid 12) := box27679_9_gram180_rightRows.map Grid.ofRows
private theorem box27679_9_gram180_right_eq : splitChild? row27679Orientation.signs box27679_9_gram180_run0 0 0 3 4 (151809042441708) true = box27679_9_gram180_right := by decide +kernel

private def box27679_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram180_left.bind (run row27679Orientation.signs 32 0x706276916091603161a5a673a371a387a187a165a673a863a6538671a37186b961a5a165a673b671a371a387a187a165a673a132a897a39761977632b781987197413270a38781732173984391439043734170414031))).map Grid.toRows)
private def box27679_9_gram181_run0 : Option (Grid 12) := box27679_9_gram181_run0Rows.map Grid.ofRows
private theorem box27679_9_gram181_run0_eq : (box27679_9_gram180_left.bind (run row27679Orientation.signs 32 0x706276916091603161a5a673a371a387a187a165a673a863a6538671a37186b961a5a165a673b671a371a387a187a165a673a132a897a39761977632b781987197413270a38781732173984391439043734170414031)) = box27679_9_gram181_run0 := by decide +kernel

private def box27679_9_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram181_run0.bind (run row27679Orientation.signs 11 0x706276916091603161a5a673a371a387a187a165a673))).map Grid.toRows)
private def box27679_9_gram181_run32 : Option (Grid 12) := box27679_9_gram181_run32Rows.map Grid.ofRows
private theorem box27679_9_gram181_run32_eq : (box27679_9_gram181_run0.bind (run row27679Orientation.signs 11 0x706276916091603161a5a673a371a387a187a165a673)) = box27679_9_gram181_run32 := by decide +kernel

private theorem box27679_9_gram181_run : box27679_9_gram180_left.bind (run row27679Orientation.signs 43 0x706276916091603161a5a673a371a387a187a165a673a863a6538671a37186b961a5a165a673b671a371a387a187a165a673a132a897a39761977632b781987197413270a38781732173984391439043734170414031) = box27679_9_gram181_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x706276916091603161a5a673a371a387a187a165a673a863a6538671a37186b961a5a165a673b671a371a387a187a165a673a132a897a39761977632b781987197413270a38781732173984391439043734170414031 box27679_9_gram181_run0_eq (box27679_9_gram181_run32_eq)

def box27679_9_gram181 : Tree 12 := .close 43 0x706276916091603161a5a673a371a387a187a165a673a863a6538671a37186b961a5a165a673b671a371a387a187a165a673a132a897a39761977632b781987197413270a38781732173984391439043734170414031
private theorem box27679_9_gram181_checked : box27679_9_gram181.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram180_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram181_run (by decide +kernel)

private def box27679_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram180_right.bind (run row27679Orientation.signs 32 0x106360727691603161a5a673a371a387a187a165a673a863a6538671a371534186b9a38761a5a165a673a173a132b6715471a897a397619775637632b781987197413270a387b1938193217398439143734170414031))).map Grid.toRows)
private def box27679_9_gram182_run0 : Option (Grid 12) := box27679_9_gram182_run0Rows.map Grid.ofRows
private theorem box27679_9_gram182_run0_eq : (box27679_9_gram180_right.bind (run row27679Orientation.signs 32 0x106360727691603161a5a673a371a387a187a165a673a863a6538671a371534186b9a38761a5a165a673a173a132b6715471a897a397619775637632b781987197413270a387b1938193217398439143734170414031)) = box27679_9_gram182_run0 := by decide +kernel

private def box27679_9_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram182_run0.bind (run row27679Orientation.signs 11 0x106360727691603161a5a673a371a387a187a165a673))).map Grid.toRows)
private def box27679_9_gram182_run32 : Option (Grid 12) := box27679_9_gram182_run32Rows.map Grid.ofRows
private theorem box27679_9_gram182_run32_eq : (box27679_9_gram182_run0.bind (run row27679Orientation.signs 11 0x106360727691603161a5a673a371a387a187a165a673)) = box27679_9_gram182_run32 := by decide +kernel

private theorem box27679_9_gram182_run : box27679_9_gram180_right.bind (run row27679Orientation.signs 43 0x106360727691603161a5a673a371a387a187a165a673a863a6538671a371534186b9a38761a5a165a673a173a132b6715471a897a397619775637632b781987197413270a387b1938193217398439143734170414031) = box27679_9_gram182_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x106360727691603161a5a673a371a387a187a165a673a863a6538671a371534186b9a38761a5a165a673a173a132b6715471a897a397619775637632b781987197413270a387b1938193217398439143734170414031 box27679_9_gram182_run0_eq (box27679_9_gram182_run32_eq)

def box27679_9_gram182 : Tree 12 := .close 43 0x106360727691603161a5a673a371a387a187a165a673a863a6538671a371534186b9a38761a5a165a673a173a132b6715471a897a397619775637632b781987197413270a387b1938193217398439143734170414031
private theorem box27679_9_gram182_checked : box27679_9_gram182.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram180_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram182_run (by decide +kernel)

def box27679_9_gram180 : Tree 12 := .split 7 0x867276323270a897987197417041 3 4 (151809042441708) box27679_9_gram181 box27679_9_gram182
private theorem box27679_9_gram180_checked : box27679_9_gram180.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram179_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram180_run box27679_9_gram180_left_eq box27679_9_gram180_right_eq box27679_9_gram181_checked box27679_9_gram182_checked

private def box27679_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram179_right.bind (run row27679Orientation.signs 5 0x5341a8b7b78154719741))).map Grid.toRows)
private def box27679_9_gram183_run0 : Option (Grid 12) := box27679_9_gram183_run0Rows.map Grid.ofRows
private theorem box27679_9_gram183_run0_eq : (box27679_9_gram179_right.bind (run row27679Orientation.signs 5 0x5341a8b7b78154719741)) = box27679_9_gram183_run0 := by decide +kernel

private theorem box27679_9_gram183_run : box27679_9_gram179_right.bind (run row27679Orientation.signs 5 0x5341a8b7b78154719741) = box27679_9_gram183_run0 :=
  box27679_9_gram183_run0_eq

private def box27679_9_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram183_run0 0 0 3 4 (151809042441708) false).map Grid.toRows)
private def box27679_9_gram183_left : Option (Grid 12) := box27679_9_gram183_leftRows.map Grid.ofRows
private theorem box27679_9_gram183_left_eq : splitChild? row27679Orientation.signs box27679_9_gram183_run0 0 0 3 4 (151809042441708) false = box27679_9_gram183_left := by decide +kernel

private def box27679_9_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram183_run0 0 0 3 4 (151809042441708) true).map Grid.toRows)
private def box27679_9_gram183_right : Option (Grid 12) := box27679_9_gram183_rightRows.map Grid.ofRows
private theorem box27679_9_gram183_right_eq : splitChild? row27679Orientation.signs box27679_9_gram183_run0 0 0 3 4 (151809042441708) true = box27679_9_gram183_right := by decide +kernel

private def box27679_9_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram183_left.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a187a365a673a871a3715341a387a187a895a165a973a67395718571547185a7a397619775a375637632974132709840a397a387914390438043734170414031))).map Grid.toRows)
private def box27679_9_gram184_run0 : Option (Grid 12) := box27679_9_gram184_run0Rows.map Grid.ofRows
private theorem box27679_9_gram184_run0_eq : (box27679_9_gram183_left.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a187a365a673a871a3715341a387a187a895a165a973a67395718571547185a7a397619775a375637632974132709840a397a387914390438043734170414031)) = box27679_9_gram184_run0 := by decide +kernel

private def box27679_9_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram184_run0.bind (run row27679Orientation.signs 5 0x719661a576a3a673a653))).map Grid.toRows)
private def box27679_9_gram184_run32 : Option (Grid 12) := box27679_9_gram184_run32Rows.map Grid.ofRows
private theorem box27679_9_gram184_run32_eq : (box27679_9_gram184_run0.bind (run row27679Orientation.signs 5 0x719661a576a3a673a653)) = box27679_9_gram184_run32 := by decide +kernel

private theorem box27679_9_gram184_run : box27679_9_gram183_left.bind (run row27679Orientation.signs 37 0x719661a576a3a673a653a187a365a673a871a3715341a387a187a895a165a973a67395718571547185a7a397619775a375637632974132709840a397a387914390438043734170414031) = box27679_9_gram184_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x719661a576a3a673a653a187a365a673a871a3715341a387a187a895a165a973a67395718571547185a7a397619775a375637632974132709840a397a387914390438043734170414031 box27679_9_gram184_run0_eq (box27679_9_gram184_run32_eq)

def box27679_9_gram184 : Tree 12 := .close 37 0x719661a576a3a673a653a187a365a673a871a3715341a387a187a895a165a973a67395718571547185a7a397619775a375637632974132709840a397a387914390438043734170414031
private theorem box27679_9_gram184_checked : box27679_9_gram184.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram183_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram184_run (by decide +kernel)

private def box27679_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram183_right.bind (run row27679Orientation.signs 28 0x719661a5a673a187a895a365a165a6739571857185a7a36575a3a973a67361737563763297413270a397a387984391437341534170414031))).map Grid.toRows)
private def box27679_9_gram185_run0 : Option (Grid 12) := box27679_9_gram185_run0Rows.map Grid.ofRows
private theorem box27679_9_gram185_run0_eq : (box27679_9_gram183_right.bind (run row27679Orientation.signs 28 0x719661a5a673a187a895a365a165a6739571857185a7a36575a3a973a67361737563763297413270a397a387984391437341534170414031)) = box27679_9_gram185_run0 := by decide +kernel

private theorem box27679_9_gram185_run : box27679_9_gram183_right.bind (run row27679Orientation.signs 28 0x719661a5a673a187a895a365a165a6739571857185a7a36575a3a973a67361737563763297413270a397a387984391437341534170414031) = box27679_9_gram185_run0 :=
  box27679_9_gram185_run0_eq

def box27679_9_gram185 : Tree 12 := .close 28 0x719661a5a673a187a895a365a165a6739571857185a7a36575a3a973a67361737563763297413270a397a387984391437341534170414031
private theorem box27679_9_gram185_checked : box27679_9_gram185.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram183_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram185_run (by decide +kernel)

def box27679_9_gram183 : Tree 12 := .split 5 0x5341a8b7b78154719741 3 4 (151809042441708) box27679_9_gram184 box27679_9_gram185
private theorem box27679_9_gram183_checked : box27679_9_gram183.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram179_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram183_run box27679_9_gram183_left_eq box27679_9_gram183_right_eq box27679_9_gram184_checked box27679_9_gram185_checked

def box27679_9_gram179 : Tree 12 := .split 4 0xb193765391434031 1 7 (-70684718173560) box27679_9_gram180 box27679_9_gram183
private theorem box27679_9_gram179_checked : box27679_9_gram179.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram178_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram179_run box27679_9_gram179_left_eq box27679_9_gram179_right_eq box27679_9_gram180_checked box27679_9_gram183_checked

private def box27679_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram178_right.bind (run row27679Orientation.signs 9 0x98319140b184b19381939843914390434031))).map Grid.toRows)
private def box27679_9_gram186_run0 : Option (Grid 12) := box27679_9_gram186_run0Rows.map Grid.ofRows
private theorem box27679_9_gram186_run0_eq : (box27679_9_gram178_right.bind (run row27679Orientation.signs 9 0x98319140b184b19381939843914390434031)) = box27679_9_gram186_run0 := by decide +kernel

private theorem box27679_9_gram186_run : box27679_9_gram178_right.bind (run row27679Orientation.signs 9 0x98319140b184b19381939843914390434031) = box27679_9_gram186_run0 :=
  box27679_9_gram186_run0_eq

private def box27679_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram186_run0 0 0 1 7 (-70684718173560) false).map Grid.toRows)
private def box27679_9_gram186_left : Option (Grid 12) := box27679_9_gram186_leftRows.map Grid.ofRows
private theorem box27679_9_gram186_left_eq : splitChild? row27679Orientation.signs box27679_9_gram186_run0 0 0 1 7 (-70684718173560) false = box27679_9_gram186_left := by decide +kernel

private def box27679_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram186_run0 0 0 1 7 (-70684718173560) true).map Grid.toRows)
private def box27679_9_gram186_right : Option (Grid 12) := box27679_9_gram186_rightRows.map Grid.ofRows
private theorem box27679_9_gram186_right_eq : splitChild? row27679Orientation.signs box27679_9_gram186_run0 0 0 1 7 (-70684718173560) true = box27679_9_gram186_right := by decide +kernel

private def box27679_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram186_left.bind (run row27679Orientation.signs 4 0x3270a89797417041))).map Grid.toRows)
private def box27679_9_gram187_run0 : Option (Grid 12) := box27679_9_gram187_run0Rows.map Grid.ofRows
private theorem box27679_9_gram187_run0_eq : (box27679_9_gram186_left.bind (run row27679Orientation.signs 4 0x3270a89797417041)) = box27679_9_gram187_run0 := by decide +kernel

private theorem box27679_9_gram187_run : box27679_9_gram186_left.bind (run row27679Orientation.signs 4 0x3270a89797417041) = box27679_9_gram187_run0 :=
  box27679_9_gram187_run0_eq

private def box27679_9_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram187_run0 0 0 3 4 (161739636158124) false).map Grid.toRows)
private def box27679_9_gram187_left : Option (Grid 12) := box27679_9_gram187_leftRows.map Grid.ofRows
private theorem box27679_9_gram187_left_eq : splitChild? row27679Orientation.signs box27679_9_gram187_run0 0 0 3 4 (161739636158124) false = box27679_9_gram187_left := by decide +kernel

private def box27679_9_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram187_run0 0 0 3 4 (161739636158124) true).map Grid.toRows)
private def box27679_9_gram187_right : Option (Grid 12) := box27679_9_gram187_rightRows.map Grid.ofRows
private theorem box27679_9_gram187_right_eq : splitChild? row27679Orientation.signs box27679_9_gram187_run0 0 0 3 4 (161739636158124) true = box27679_9_gram187_right := by decide +kernel

private def box27679_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram187_left.bind (run row27679Orientation.signs 32 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a38761a5a165b673a673a173b7815471a1b8a897a3976197b18475a3607375637632a13284719741983186313270a3976197a3878193217398439143734170414031))).map Grid.toRows)
private def box27679_9_gram188_run0 : Option (Grid 12) := box27679_9_gram188_run0Rows.map Grid.ofRows
private theorem box27679_9_gram188_run0_eq : (box27679_9_gram187_left.bind (run row27679Orientation.signs 32 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a38761a5a165b673a673a173b7815471a1b8a897a3976197b18475a3607375637632a13284719741983186313270a3976197a3878193217398439143734170414031)) = box27679_9_gram188_run0 := by decide +kernel

private def box27679_9_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram188_run0.bind (run row27679Orientation.signs 16 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a387))).map Grid.toRows)
private def box27679_9_gram188_run32 : Option (Grid 12) := box27679_9_gram188_run32Rows.map Grid.ofRows
private theorem box27679_9_gram188_run32_eq : (box27679_9_gram188_run0.bind (run row27679Orientation.signs 16 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a387)) = box27679_9_gram188_run32 := by decide +kernel

private theorem box27679_9_gram188_run : box27679_9_gram187_left.bind (run row27679Orientation.signs 48 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a38761a5a165b673a673a173b7815471a1b8a897a3976197b18475a3607375637632a13284719741983186313270a3976197a3878193217398439143734170414031) = box27679_9_gram188_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a38761a5a165b673a673a173b7815471a1b8a897a3976197b18475a3607375637632a13284719741983186313270a3976197a3878193217398439143734170414031 box27679_9_gram188_run0_eq (box27679_9_gram188_run32_eq)

def box27679_9_gram188 : Tree 12 := .close 48 0x10636072769161a5a673a371a187a165a673a863a6538671a371534186b9a38761a5a165b673a673a173b7815471a1b8a897a3976197b18475a3607375637632a13284719741983186313270a3976197a3878193217398439143734170414031
private theorem box27679_9_gram188_checked : box27679_9_gram188.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram187_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram188_run (by decide +kernel)

private def box27679_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram187_right.bind (run row27679Orientation.signs 22 0x719661a5a673a371a3b8a187a871a187a165a673a897a39761977632974198313270a3879143734170414031))).map Grid.toRows)
private def box27679_9_gram189_run0 : Option (Grid 12) := box27679_9_gram189_run0Rows.map Grid.ofRows
private theorem box27679_9_gram189_run0_eq : (box27679_9_gram187_right.bind (run row27679Orientation.signs 22 0x719661a5a673a371a3b8a187a871a187a165a673a897a39761977632974198313270a3879143734170414031)) = box27679_9_gram189_run0 := by decide +kernel

private theorem box27679_9_gram189_run : box27679_9_gram187_right.bind (run row27679Orientation.signs 22 0x719661a5a673a371a3b8a187a871a187a165a673a897a39761977632974198313270a3879143734170414031) = box27679_9_gram189_run0 :=
  box27679_9_gram189_run0_eq

def box27679_9_gram189 : Tree 12 := .close 22 0x719661a5a673a371a3b8a187a871a187a165a673a897a39761977632974198313270a3879143734170414031
private theorem box27679_9_gram189_checked : box27679_9_gram189.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram187_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram189_run (by decide +kernel)

def box27679_9_gram187 : Tree 12 := .split 4 0x3270a89797417041 3 4 (161739636158124) box27679_9_gram188 box27679_9_gram189
private theorem box27679_9_gram187_checked : box27679_9_gram187.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram186_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram187_run box27679_9_gram187_left_eq box27679_9_gram187_right_eq box27679_9_gram188_checked box27679_9_gram189_checked

private def box27679_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram186_right.bind (run row27679Orientation.signs 32 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371a341a17575a37563a3415341a4715471a16575a3a6737563a34153417632a47154713270a187617375637632534170313270a8b7a397b7815471974173417041))).map Grid.toRows)
private def box27679_9_gram190_run0 : Option (Grid 12) := box27679_9_gram190_run0Rows.map Grid.ofRows
private theorem box27679_9_gram190_run0_eq : (box27679_9_gram186_right.bind (run row27679Orientation.signs 32 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371a341a17575a37563a3415341a4715471a16575a3a6737563a34153417632a47154713270a187617375637632534170313270a8b7a397b7815471974173417041)) = box27679_9_gram190_run0 := by decide +kernel

private def box27679_9_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram190_run0.bind (run row27679Orientation.signs 32 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371))).map Grid.toRows)
private def box27679_9_gram190_run32 : Option (Grid 12) := box27679_9_gram190_run32Rows.map Grid.ofRows
private theorem box27679_9_gram190_run32_eq : (box27679_9_gram190_run0.bind (run row27679Orientation.signs 32 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371)) = box27679_9_gram190_run32 := by decide +kernel

private def box27679_9_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram190_run32.bind (run row27679Orientation.signs 7 0x85a7a175a36575a3a6737563a341))).map Grid.toRows)
private def box27679_9_gram190_run64 : Option (Grid 12) := box27679_9_gram190_run64Rows.map Grid.ofRows
private theorem box27679_9_gram190_run64_eq : (box27679_9_gram190_run32.bind (run row27679Orientation.signs 7 0x85a7a175a36575a3a6737563a341)) = box27679_9_gram190_run64 := by decide +kernel

private theorem box27679_9_gram190_run : box27679_9_gram186_right.bind (run row27679Orientation.signs 71 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371a341a17575a37563a3415341a4715471a16575a3a6737563a34153417632a47154713270a187617375637632534170313270a8b7a397b7815471974173417041) = box27679_9_gram190_run64 :=
  run_from_eq row27679Orientation.signs 32 39 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371a341a17575a37563a3415341a4715471a16575a3a6737563a34153417632a47154713270a187617375637632534170313270a8b7a397b7815471974173417041 box27679_9_gram190_run0_eq (run_from_eq row27679Orientation.signs 32 7 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371 box27679_9_gram190_run32_eq (box27679_9_gram190_run64_eq))

private def box27679_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram190_run64 0 0 3 4 (161739636158124) false).map Grid.toRows)
private def box27679_9_gram190_left : Option (Grid 12) := box27679_9_gram190_leftRows.map Grid.ofRows
private theorem box27679_9_gram190_left_eq : splitChild? row27679Orientation.signs box27679_9_gram190_run64 0 0 3 4 (161739636158124) false = box27679_9_gram190_left := by decide +kernel

private def box27679_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram190_run64 0 0 3 4 (161739636158124) true).map Grid.toRows)
private def box27679_9_gram190_right : Option (Grid 12) := box27679_9_gram190_rightRows.map Grid.ofRows
private theorem box27679_9_gram190_right_eq : splitChild? row27679Orientation.signs box27679_9_gram190_run64 0 0 3 4 (161739636158124) true = box27679_9_gram190_right := by decide +kernel

private def box27679_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram190_left.bind (run row27679Orientation.signs 26 0x719661a5a673765375a1a387a187a895a365a165a67361737632a971957185719741a34153419831327098439143734170414031))).map Grid.toRows)
private def box27679_9_gram191_run0 : Option (Grid 12) := box27679_9_gram191_run0Rows.map Grid.ofRows
private theorem box27679_9_gram191_run0_eq : (box27679_9_gram190_left.bind (run row27679Orientation.signs 26 0x719661a5a673765375a1a387a187a895a365a165a67361737632a971957185719741a34153419831327098439143734170414031)) = box27679_9_gram191_run0 := by decide +kernel

private theorem box27679_9_gram191_run : box27679_9_gram190_left.bind (run row27679Orientation.signs 26 0x719661a5a673765375a1a387a187a895a365a165a67361737632a971957185719741a34153419831327098439143734170414031) = box27679_9_gram191_run0 :=
  box27679_9_gram191_run0_eq

def box27679_9_gram191 : Tree 12 := .close 26 0x719661a5a673765375a1a387a187a895a365a165a67361737632a971957185719741a34153419831327098439143734170414031
private theorem box27679_9_gram191_checked : box27679_9_gram191.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram190_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram191_run (by decide +kernel)

private def box27679_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram190_right.bind (run row27679Orientation.signs 24 0x719661a5a67361737632a3719741a3413270a187a895a165a673617398439143a97195718571a471a341734170414031))).map Grid.toRows)
private def box27679_9_gram192_run0 : Option (Grid 12) := box27679_9_gram192_run0Rows.map Grid.ofRows
private theorem box27679_9_gram192_run0_eq : (box27679_9_gram190_right.bind (run row27679Orientation.signs 24 0x719661a5a67361737632a3719741a3413270a187a895a165a673617398439143a97195718571a471a341734170414031)) = box27679_9_gram192_run0 := by decide +kernel

private theorem box27679_9_gram192_run : box27679_9_gram190_right.bind (run row27679Orientation.signs 24 0x719661a5a67361737632a3719741a3413270a187a895a165a673617398439143a97195718571a471a341734170414031) = box27679_9_gram192_run0 :=
  box27679_9_gram192_run0_eq

def box27679_9_gram192 : Tree 12 := .close 24 0x719661a5a67361737632a3719741a3413270a187a895a165a673617398439143a97195718571a471a341734170414031
private theorem box27679_9_gram192_checked : box27679_9_gram192.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram190_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram192_run (by decide +kernel)

def box27679_9_gram190 : Tree 12 := .split 71 0x85a7a175a36575a3a6737563a3415341a365a673a4715471a341a175a36575a3a67375635341a365a673a4715471a371a3415341a17575a37563a4715471a371a3415341a17575a3a4715471a371a341a17575a37563a3415341a4715471a16575a3a6737563a34153417632a47154713270a187617375637632534170313270a8b7a397b7815471974173417041 3 4 (161739636158124) box27679_9_gram191 box27679_9_gram192
private theorem box27679_9_gram190_checked : box27679_9_gram190.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram186_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram190_run box27679_9_gram190_left_eq box27679_9_gram190_right_eq box27679_9_gram191_checked box27679_9_gram192_checked

def box27679_9_gram186 : Tree 12 := .split 9 0x98319140b184b19381939843914390434031 1 7 (-70684718173560) box27679_9_gram187 box27679_9_gram190
private theorem box27679_9_gram186_checked : box27679_9_gram186.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram178_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram186_run box27679_9_gram186_left_eq box27679_9_gram186_right_eq box27679_9_gram187_checked box27679_9_gram190_checked

def box27679_9_gram178 : Tree 12 := .split 3 0x7031b7417341 3 4 (156774339299916) box27679_9_gram179 box27679_9_gram186
theorem box27679_9_gram178_checked : box27679_9_gram178.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram156_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram178_run box27679_9_gram178_left_eq box27679_9_gram178_right_eq box27679_9_gram179_checked box27679_9_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
