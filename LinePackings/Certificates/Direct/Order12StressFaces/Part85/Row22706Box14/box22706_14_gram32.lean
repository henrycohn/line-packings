module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box14.Bounds

/-! # Gram checks for row 22706 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram24_right.bind (run row22706Orientation.signs 3 0xa05121505310))).map Grid.toRows)
private def box22706_14_gram32_run0 : Option (Grid 12) := box22706_14_gram32_run0Rows.map Grid.ofRows
private theorem box22706_14_gram32_run0_eq : (box22706_14_gram24_right.bind (run row22706Orientation.signs 3 0xa05121505310)) = box22706_14_gram32_run0 := by decide +kernel

private theorem box22706_14_gram32_run : box22706_14_gram24_right.bind (run row22706Orientation.signs 3 0xa05121505310) = box22706_14_gram32_run0 :=
  box22706_14_gram32_run0_eq

private def box22706_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram32_run0 0 0 4 5 (87091367712875) false).map Grid.toRows)
private def box22706_14_gram32_left : Option (Grid 12) := box22706_14_gram32_leftRows.map Grid.ofRows
private theorem box22706_14_gram32_left_eq : splitChild? row22706Orientation.signs box22706_14_gram32_run0 0 0 4 5 (87091367712875) false = box22706_14_gram32_left := by decide +kernel

private def box22706_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram32_run0 0 0 4 5 (87091367712875) true).map Grid.toRows)
private def box22706_14_gram32_right : Option (Grid 12) := box22706_14_gram32_rightRows.map Grid.ofRows
private theorem box22706_14_gram32_right_eq : splitChild? row22706Orientation.signs box22706_14_gram32_run0 0 0 4 5 (87091367712875) true = box22706_14_gram32_right := by decide +kernel

private def box22706_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram32_left.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a390a3b9a2a940b29671a4a7547354b9a27532b296735492a390a3a2532153b9a2753232a092a3a253a051a34132a0a940b2a6a354a154a054904343514051a640))).map Grid.toRows)
private def box22706_14_gram33_run0 : Option (Grid 12) := box22706_14_gram33_run0Rows.map Grid.ofRows
private theorem box22706_14_gram33_run0_eq : (box22706_14_gram32_left.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a390a3b9a2a940b29671a4a7547354b9a27532b296735492a390a3a2532153b9a2753232a092a3a253a051a34132a0a940b2a6a354a154a054904343514051a640)) = box22706_14_gram33_run0 := by decide +kernel

private def box22706_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram33_run0.bind (run row22706Orientation.signs 22 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a3))).map Grid.toRows)
private def box22706_14_gram33_run32 : Option (Grid 12) := box22706_14_gram33_run32Rows.map Grid.ofRows
private theorem box22706_14_gram33_run32_eq : (box22706_14_gram33_run0.bind (run row22706Orientation.signs 22 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a3)) = box22706_14_gram33_run32 := by decide +kernel

private theorem box22706_14_gram33_run : box22706_14_gram32_left.bind (run row22706Orientation.signs 54 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a390a3b9a2a940b29671a4a7547354b9a27532b296735492a390a3a2532153b9a2753232a092a3a253a051a34132a0a940b2a6a354a154a054904343514051a640) = box22706_14_gram33_run32 :=
  run_from_eq row22706Orientation.signs 32 22 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a390a3b9a2a940b29671a4a7547354b9a27532b296735492a390a3a2532153b9a2753232a092a3a253a051a34132a0a940b2a6a354a154a054904343514051a640 box22706_14_gram33_run0_eq (box22706_14_gram33_run32_eq)

private def box22706_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram33_run32 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22706_14_gram33_left : Option (Grid 12) := box22706_14_gram33_leftRows.map Grid.ofRows
private theorem box22706_14_gram33_left_eq : splitChild? row22706Orientation.signs box22706_14_gram33_run32 0 0 0 5 (205554801840813) false = box22706_14_gram33_left := by decide +kernel

private def box22706_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram33_run32 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22706_14_gram33_right : Option (Grid 12) := box22706_14_gram33_rightRows.map Grid.ofRows
private theorem box22706_14_gram33_right_eq : splitChild? row22706Orientation.signs box22706_14_gram33_run32 0 0 0 5 (205554801840813) true = box22706_14_gram33_right := by decide +kernel

private def box22706_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram33_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b7818271b721a94082ba73b8b29671a4a75492a390a3a253b9a2b3a2b1a2a832a7327532a9403210b296a05492a390a3a2538271a351a0514051b721325021505310))).map Grid.toRows)
private def box22706_14_gram34_run0 : Option (Grid 12) := box22706_14_gram34_run0Rows.map Grid.ofRows
private theorem box22706_14_gram34_run0_eq : (box22706_14_gram33_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b7818271b721a94082ba73b8b29671a4a75492a390a3a253b9a2b3a2b1a2a832a7327532a9403210b296a05492a390a3a2538271a351a0514051b721325021505310)) = box22706_14_gram34_run0 := by decide +kernel

private def box22706_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram34_run0.bind (run row22706Orientation.signs 24 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b781))).map Grid.toRows)
private def box22706_14_gram34_run32 : Option (Grid 12) := box22706_14_gram34_run32Rows.map Grid.ofRows
private theorem box22706_14_gram34_run32_eq : (box22706_14_gram34_run0.bind (run row22706Orientation.signs 24 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b781)) = box22706_14_gram34_run32 := by decide +kernel

private theorem box22706_14_gram34_run : box22706_14_gram33_left.bind (run row22706Orientation.signs 56 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b7818271b721a94082ba73b8b29671a4a75492a390a3a253b9a2b3a2b1a2a832a7327532a9403210b296a05492a390a3a2538271a351a0514051b721325021505310) = box22706_14_gram34_run32 :=
  run_from_eq row22706Orientation.signs 32 24 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b7818271b721a94082ba73b8b29671a4a75492a390a3a253b9a2b3a2b1a2a832a7327532a9403210b296a05492a390a3a2538271a351a0514051b721325021505310 box22706_14_gram34_run0_eq (box22706_14_gram34_run32_eq)

def box22706_14_gram34 : Tree 12 := .close 56 0x21b8b29692a3a253a3b2b9a2b1a2b38282b1b2718271a940b29671a4a75492a390a381b2b9a2b1a2b182a7327532b7818271b721a94082ba73b8b29671a4a75492a390a3a253b9a2b3a2b1a2a832a7327532a9403210b296a05492a390a3a2538271a351a0514051b721325021505310
private theorem box22706_14_gram34_checked : box22706_14_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram34_run (by decide +kernel)

private def box22706_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram33_right.bind (run row22706Orientation.signs 32 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832a7327532b7818271b721a940321082ba73b8b29671a4a754a05492a390a3a253b9a2b3a2b1a2a832a732753282b18271a3514351a0514051b721325021505310))).map Grid.toRows)
private def box22706_14_gram35_run0 : Option (Grid 12) := box22706_14_gram35_run0Rows.map Grid.ofRows
private theorem box22706_14_gram35_run0_eq : (box22706_14_gram33_right.bind (run row22706Orientation.signs 32 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832a7327532b7818271b721a940321082ba73b8b29671a4a754a05492a390a3a253b9a2b3a2b1a2a832a732753282b18271a3514351a0514051b721325021505310)) = box22706_14_gram35_run0 := by decide +kernel

private def box22706_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram35_run0.bind (run row22706Orientation.signs 32 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832))).map Grid.toRows)
private def box22706_14_gram35_run32 : Option (Grid 12) := box22706_14_gram35_run32Rows.map Grid.ofRows
private theorem box22706_14_gram35_run32_eq : (box22706_14_gram35_run0.bind (run row22706Orientation.signs 32 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832)) = box22706_14_gram35_run32 := by decide +kernel

private def box22706_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram35_run32.bind (run row22706Orientation.signs 15 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8))).map Grid.toRows)
private def box22706_14_gram35_run64 : Option (Grid 12) := box22706_14_gram35_run64Rows.map Grid.ofRows
private theorem box22706_14_gram35_run64_eq : (box22706_14_gram35_run32.bind (run row22706Orientation.signs 15 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8)) = box22706_14_gram35_run64 := by decide +kernel

private theorem box22706_14_gram35_run : box22706_14_gram33_right.bind (run row22706Orientation.signs 79 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832a7327532b7818271b721a940321082ba73b8b29671a4a754a05492a390a3a253b9a2b3a2b1a2a832a732753282b18271a3514351a0514051b721325021505310) = box22706_14_gram35_run64 :=
  run_from_eq row22706Orientation.signs 32 47 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832a7327532b7818271b721a940321082ba73b8b29671a4a754a05492a390a3a253b9a2b3a2b1a2a832a732753282b18271a3514351a0514051b721325021505310 box22706_14_gram35_run0_eq (run_from_eq row22706Orientation.signs 32 15 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832 box22706_14_gram35_run32_eq (box22706_14_gram35_run64_eq))

def box22706_14_gram35 : Tree 12 := .close 79 0xb096b9a390a3b083a3b2b3a2b382807282b1b2718271b721a94032b821b8b29671a470a4a75492a390a381b2b9a2b3a2b1a2b182a7327532b781b2718271b721a94082ba73b8b29671a4a754735492a390a3b283a253b9a2b3a2b1a2a832a7327532b7818271b721a940321082ba73b8b29671a4a754a05492a390a3a253b9a2b3a2b1a2a832a732753282b18271a3514351a0514051b721325021505310
private theorem box22706_14_gram35_checked : box22706_14_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram35_run (by decide +kernel)

def box22706_14_gram33 : Tree 12 := .split 54 0xb296b9a2b1a2b296b9a2a940b29692a390a3b9a2a940b29690a3b9a2a940b29692a390a3b9a2a940b29692a390a3b9a2a940b29671a4a7547354b9a27532b296735492a390a3a2532153b9a2753232a092a3a253a051a34132a0a940b2a6a354a154a054904343514051a640 0 5 (205554801840813) box22706_14_gram34 box22706_14_gram35
private theorem box22706_14_gram33_checked : box22706_14_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box22706_14_gram33_run box22706_14_gram33_left_eq box22706_14_gram33_right_eq box22706_14_gram34_checked box22706_14_gram35_checked

private def box22706_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram32_right.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296b9a2b29692a390a3b9a2a940b296b9a2b29692a390a3b9a232a0a940b2a671a4a75492a390a3a2537532a351a051a34132a0a940a354a154a05443514051a640))).map Grid.toRows)
private def box22706_14_gram36_run0 : Option (Grid 12) := box22706_14_gram36_run0Rows.map Grid.ofRows
private theorem box22706_14_gram36_run0_eq : (box22706_14_gram32_right.bind (run row22706Orientation.signs 32 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296b9a2b29692a390a3b9a2a940b296b9a2b29692a390a3b9a232a0a940b2a671a4a75492a390a3a2537532a351a051a34132a0a940a354a154a05443514051a640)) = box22706_14_gram36_run0 := by decide +kernel

private def box22706_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram36_run0.bind (run row22706Orientation.signs 10 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296))).map Grid.toRows)
private def box22706_14_gram36_run32 : Option (Grid 12) := box22706_14_gram36_run32Rows.map Grid.ofRows
private theorem box22706_14_gram36_run32_eq : (box22706_14_gram36_run0.bind (run row22706Orientation.signs 10 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296)) = box22706_14_gram36_run32 := by decide +kernel

private theorem box22706_14_gram36_run : box22706_14_gram32_right.bind (run row22706Orientation.signs 42 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296b9a2b29692a390a3b9a2a940b296b9a2b29692a390a3b9a232a0a940b2a671a4a75492a390a3a2537532a351a051a34132a0a940a354a154a05443514051a640) = box22706_14_gram36_run32 :=
  run_from_eq row22706Orientation.signs 32 10 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296b9a2b29692a390a3b9a2a940b296b9a2b29692a390a3b9a232a0a940b2a671a4a75492a390a3a2537532a351a051a34132a0a940a354a154a05443514051a640 box22706_14_gram36_run0_eq (box22706_14_gram36_run32_eq)

private def box22706_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram36_run32 0 0 0 5 (205554801840813) false).map Grid.toRows)
private def box22706_14_gram36_left : Option (Grid 12) := box22706_14_gram36_leftRows.map Grid.ofRows
private theorem box22706_14_gram36_left_eq : splitChild? row22706Orientation.signs box22706_14_gram36_run32 0 0 0 5 (205554801840813) false = box22706_14_gram36_left := by decide +kernel

private def box22706_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_14_gram36_run32 0 0 0 5 (205554801840813) true).map Grid.toRows)
private def box22706_14_gram36_right : Option (Grid 12) := box22706_14_gram36_rightRows.map Grid.ofRows
private theorem box22706_14_gram36_right_eq : splitChild? row22706Orientation.signs box22706_14_gram36_run32 0 0 0 5 (205554801840813) true = box22706_14_gram36_right := by decide +kernel

private def box22706_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram36_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3b9a2b1a2b2718271b721a940b29671a4a75492a390a3a253b9a2b1a27532b781a940321092a390a3a253b1a2a3517351a0514051325021505310))).map Grid.toRows)
private def box22706_14_gram37_run0 : Option (Grid 12) := box22706_14_gram37_run0Rows.map Grid.ofRows
private theorem box22706_14_gram37_run0_eq : (box22706_14_gram36_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3b9a2b1a2b2718271b721a940b29671a4a75492a390a3a253b9a2b1a27532b781a940321092a390a3a253b1a2a3517351a0514051325021505310)) = box22706_14_gram37_run0 := by decide +kernel

private theorem box22706_14_gram37_run : box22706_14_gram36_left.bind (run row22706Orientation.signs 32 0x21b8b29692a3b9a2b1a2b2718271b721a940b29671a4a75492a390a3a253b9a2b1a27532b781a940321092a390a3a253b1a2a3517351a0514051325021505310) = box22706_14_gram37_run0 :=
  box22706_14_gram37_run0_eq

def box22706_14_gram37 : Tree 12 := .close 32 0x21b8b29692a3b9a2b1a2b2718271b721a940b29671a4a75492a390a3a253b9a2b1a27532b781a940321092a390a3a253b1a2a3517351a0514051325021505310
private theorem box22706_14_gram37_checked : box22706_14_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box22706_14_gram37_run (by decide +kernel)

private def box22706_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram36_right.bind (run row22706Orientation.signs 32 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532b781b2718271a940321082ba73b8b29671a4a754a05492a390a3a2539043b9a2b3a2b1a2a8327532b781b2718271a3514351a0514051b7217321325021505310))).map Grid.toRows)
private def box22706_14_gram38_run0 : Option (Grid 12) := box22706_14_gram38_run0Rows.map Grid.ofRows
private theorem box22706_14_gram38_run0_eq : (box22706_14_gram36_right.bind (run row22706Orientation.signs 32 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532b781b2718271a940321082ba73b8b29671a4a754a05492a390a3a2539043b9a2b3a2b1a2a8327532b781b2718271a3514351a0514051b7217321325021505310)) = box22706_14_gram38_run0 := by decide +kernel

private def box22706_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_14_gram38_run0.bind (run row22706Orientation.signs 17 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532))).map Grid.toRows)
private def box22706_14_gram38_run32 : Option (Grid 12) := box22706_14_gram38_run32Rows.map Grid.ofRows
private theorem box22706_14_gram38_run32_eq : (box22706_14_gram38_run0.bind (run row22706Orientation.signs 17 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532)) = box22706_14_gram38_run32 := by decide +kernel

private theorem box22706_14_gram38_run : box22706_14_gram36_right.bind (run row22706Orientation.signs 49 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532b781b2718271a940321082ba73b8b29671a4a754a05492a390a3a2539043b9a2b3a2b1a2a8327532b781b2718271a3514351a0514051b7217321325021505310) = box22706_14_gram38_run32 :=
  run_from_eq row22706Orientation.signs 32 17 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532b781b2718271a940321082ba73b8b29671a4a754a05492a390a3a2539043b9a2b3a2b1a2a8327532b781b2718271a3514351a0514051b7217321325021505310 box22706_14_gram38_run0_eq (box22706_14_gram38_run32_eq)

def box22706_14_gram38 : Tree 12 := .close 49 0xb182b172b781b2718271b72182ba21b8b29671a4a75492a3a253b9a2b1a2a8327532b781b2718271a940321082ba73b8b29671a4a754a05492a390a3a2539043b9a2b3a2b1a2a8327532b781b2718271a3514351a0514051b7217321325021505310
private theorem box22706_14_gram38_checked : box22706_14_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box22706_14_gram38_run (by decide +kernel)

def box22706_14_gram36 : Tree 12 := .split 42 0xb296b9a2b1a2b781b29692a3b9a2b1a2a940b296b9a2b29692a390a3b9a2a940b296b9a2b29692a390a3b9a232a0a940b2a671a4a75492a390a3a2537532a351a051a34132a0a940a354a154a05443514051a640 0 5 (205554801840813) box22706_14_gram37 box22706_14_gram38
private theorem box22706_14_gram36_checked : box22706_14_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram36_run box22706_14_gram36_left_eq box22706_14_gram36_right_eq box22706_14_gram37_checked box22706_14_gram38_checked

def box22706_14_gram32 : Tree 12 := .split 3 0xa05121505310 4 5 (87091367712875) box22706_14_gram33 box22706_14_gram36
theorem box22706_14_gram32_checked : box22706_14_gram32.checkToFrom row22706Orientation.signs (fun _ => false) box22706_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box22706_14_gram32_run box22706_14_gram32_left_eq box22706_14_gram32_right_eq box22706_14_gram33_checked box22706_14_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
