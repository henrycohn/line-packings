module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram0_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_2_gram1_run0 : Option (Grid 11) := box36653_2_gram1_run0Rows.map Grid.ofRows
private theorem box36653_2_gram1_run0_eq : (box36653_2_gram0_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_2_gram1_run0 := by decide +kernel

private theorem box36653_2_gram1_run : box36653_2_gram0_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_2_gram1_run0 :=
  box36653_2_gram1_run0_eq

private def box36653_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram1_run0 0 0 0 8 (92215466141150) false).map Grid.toRows)
private def box36653_2_gram1_left : Option (Grid 11) := box36653_2_gram1_leftRows.map Grid.ofRows
private theorem box36653_2_gram1_left_eq : splitChild? row36653Orientation.signs box36653_2_gram1_run0 0 0 0 8 (92215466141150) false = box36653_2_gram1_left := by decide +kernel

private def box36653_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram1_run0 0 0 0 8 (92215466141150) true).map Grid.toRows)
private def box36653_2_gram1_right : Option (Grid 11) := box36653_2_gram1_rightRows.map Grid.ofRows
private theorem box36653_2_gram1_right_eq : splitChild? row36653Orientation.signs box36653_2_gram1_run0 0 0 0 8 (92215466141150) true = box36653_2_gram1_right := by decide +kernel

private theorem box36653_2_gram2_run : box36653_2_gram1_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram1_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram1_left

private def box36653_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram1_left 0 0 5 8 (-92215466141151) false).map Grid.toRows)
private def box36653_2_gram2_left : Option (Grid 11) := box36653_2_gram2_leftRows.map Grid.ofRows
private theorem box36653_2_gram2_left_eq : splitChild? row36653Orientation.signs box36653_2_gram1_left 0 0 5 8 (-92215466141151) false = box36653_2_gram2_left := by decide +kernel

private def box36653_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram1_left 0 0 5 8 (-92215466141151) true).map Grid.toRows)
private def box36653_2_gram2_right : Option (Grid 11) := box36653_2_gram2_rightRows.map Grid.ofRows
private theorem box36653_2_gram2_right_eq : splitChild? row36653Orientation.signs box36653_2_gram1_left 0 0 5 8 (-92215466141151) true = box36653_2_gram2_right := by decide +kernel

private theorem box36653_2_gram3_run : box36653_2_gram2_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram2_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram2_left

private def box36653_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram2_left 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram3_left : Option (Grid 11) := box36653_2_gram3_leftRows.map Grid.ofRows
private theorem box36653_2_gram3_left_eq : splitChild? row36653Orientation.signs box36653_2_gram2_left 0 0 0 5 (40569534647557) false = box36653_2_gram3_left := by decide +kernel

private def box36653_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram2_left 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram3_right : Option (Grid 11) := box36653_2_gram3_rightRows.map Grid.ofRows
private theorem box36653_2_gram3_right_eq : splitChild? row36653Orientation.signs box36653_2_gram2_left 0 0 0 5 (40569534647557) true = box36653_2_gram3_right := by decide +kernel

private def box36653_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150))).map Grid.toRows)
private def box36653_2_gram4_run0 : Option (Grid 11) := box36653_2_gram4_run0Rows.map Grid.ofRows
private theorem box36653_2_gram4_run0_eq : (box36653_2_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150)) = box36653_2_gram4_run0 := by decide +kernel

private theorem box36653_2_gram4_run : box36653_2_gram3_left.bind (run row36653Orientation.signs 5 0x50212150a05150212150) = box36653_2_gram4_run0 :=
  box36653_2_gram4_run0_eq

private def box36653_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram4_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram4_left : Option (Grid 11) := box36653_2_gram4_leftRows.map Grid.ofRows
private theorem box36653_2_gram4_left_eq : splitChild? row36653Orientation.signs box36653_2_gram4_run0 0 0 0 8 (40569534647557) false = box36653_2_gram4_left := by decide +kernel

private def box36653_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram4_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram4_right : Option (Grid 11) := box36653_2_gram4_rightRows.map Grid.ofRows
private theorem box36653_2_gram4_right_eq : splitChild? row36653Orientation.signs box36653_2_gram4_run0 0 0 0 8 (40569534647557) true = box36653_2_gram4_right := by decide +kernel

private def box36653_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_2_gram5_run0 : Option (Grid 11) := box36653_2_gram5_run0Rows.map Grid.ofRows
private theorem box36653_2_gram5_run0_eq : (box36653_2_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_2_gram5_run0 := by decide +kernel

private theorem box36653_2_gram5_run : box36653_2_gram4_left.bind (run row36653Orientation.signs 2 0x80a5a083) = box36653_2_gram5_run0 :=
  box36653_2_gram5_run0_eq

def box36653_2_gram5 : Tree 11 := .close 2 0x80a5a083
private theorem box36653_2_gram5_checked : box36653_2_gram5.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram5_run (by decide +kernel)

private def box36653_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram4_right.bind (run row36653Orientation.signs 3 0xa08380a5a083))).map Grid.toRows)
private def box36653_2_gram6_run0 : Option (Grid 11) := box36653_2_gram6_run0Rows.map Grid.ofRows
private theorem box36653_2_gram6_run0_eq : (box36653_2_gram4_right.bind (run row36653Orientation.signs 3 0xa08380a5a083)) = box36653_2_gram6_run0 := by decide +kernel

private theorem box36653_2_gram6_run : box36653_2_gram4_right.bind (run row36653Orientation.signs 3 0xa08380a5a083) = box36653_2_gram6_run0 :=
  box36653_2_gram6_run0_eq

private def box36653_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram6_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram6_left : Option (Grid 11) := box36653_2_gram6_leftRows.map Grid.ofRows
private theorem box36653_2_gram6_left_eq : splitChild? row36653Orientation.signs box36653_2_gram6_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram6_left := by decide +kernel

private def box36653_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram6_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram6_right : Option (Grid 11) := box36653_2_gram6_rightRows.map Grid.ofRows
private theorem box36653_2_gram6_right_eq : splitChild? row36653Orientation.signs box36653_2_gram6_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram6_right := by decide +kernel

private def box36653_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram6_left.bind (run row36653Orientation.signs 8 0x80535380531053a880a585a031808150))).map Grid.toRows)
private def box36653_2_gram7_run0 : Option (Grid 11) := box36653_2_gram7_run0Rows.map Grid.ofRows
private theorem box36653_2_gram7_run0_eq : (box36653_2_gram6_left.bind (run row36653Orientation.signs 8 0x80535380531053a880a585a031808150)) = box36653_2_gram7_run0 := by decide +kernel

private theorem box36653_2_gram7_run : box36653_2_gram6_left.bind (run row36653Orientation.signs 8 0x80535380531053a880a585a031808150) = box36653_2_gram7_run0 :=
  box36653_2_gram7_run0_eq

def box36653_2_gram7 : Tree 11 := .close 8 0x80535380531053a880a585a031808150
private theorem box36653_2_gram7_checked : box36653_2_gram7.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram7_run (by decide +kernel)

private def box36653_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram6_right.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_2_gram8_run0 : Option (Grid 11) := box36653_2_gram8_run0Rows.map Grid.ofRows
private theorem box36653_2_gram8_run0_eq : (box36653_2_gram6_right.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_2_gram8_run0 := by decide +kernel

private theorem box36653_2_gram8_run : box36653_2_gram6_right.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_2_gram8_run0 :=
  box36653_2_gram8_run0_eq

def box36653_2_gram8 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_2_gram8_checked : box36653_2_gram8.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram8_run (by decide +kernel)

def box36653_2_gram6 : Tree 11 := .split 3 0xa08380a5a083 5 8 (-143861397634744) box36653_2_gram7 box36653_2_gram8
private theorem box36653_2_gram6_checked : box36653_2_gram6.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram6_run box36653_2_gram6_left_eq box36653_2_gram6_right_eq box36653_2_gram7_checked box36653_2_gram8_checked

def box36653_2_gram4 : Tree 11 := .split 5 0x50212150a05150212150 0 8 (40569534647557) box36653_2_gram5 box36653_2_gram6
private theorem box36653_2_gram4_checked : box36653_2_gram4.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram4_run box36653_2_gram4_left_eq box36653_2_gram4_right_eq box36653_2_gram5_checked box36653_2_gram6_checked

private def box36653_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram3_right.bind (run row36653Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36653_2_gram9_run0 : Option (Grid 11) := box36653_2_gram9_run0Rows.map Grid.ofRows
private theorem box36653_2_gram9_run0_eq : (box36653_2_gram3_right.bind (run row36653Orientation.signs 1 0x3120)) = box36653_2_gram9_run0 := by decide +kernel

private theorem box36653_2_gram9_run : box36653_2_gram3_right.bind (run row36653Orientation.signs 1 0x3120) = box36653_2_gram9_run0 :=
  box36653_2_gram9_run0_eq

private def box36653_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram9_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram9_left : Option (Grid 11) := box36653_2_gram9_leftRows.map Grid.ofRows
private theorem box36653_2_gram9_left_eq : splitChild? row36653Orientation.signs box36653_2_gram9_run0 0 0 0 8 (40569534647557) false = box36653_2_gram9_left := by decide +kernel

private def box36653_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram9_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram9_right : Option (Grid 11) := box36653_2_gram9_rightRows.map Grid.ofRows
private theorem box36653_2_gram9_right_eq : splitChild? row36653Orientation.signs box36653_2_gram9_run0 0 0 0 8 (40569534647557) true = box36653_2_gram9_right := by decide +kernel

private def box36653_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram9_left.bind (run row36653Orientation.signs 5 0x823053203210a0833180))).map Grid.toRows)
private def box36653_2_gram10_run0 : Option (Grid 11) := box36653_2_gram10_run0Rows.map Grid.ofRows
private theorem box36653_2_gram10_run0_eq : (box36653_2_gram9_left.bind (run row36653Orientation.signs 5 0x823053203210a0833180)) = box36653_2_gram10_run0 := by decide +kernel

private theorem box36653_2_gram10_run : box36653_2_gram9_left.bind (run row36653Orientation.signs 5 0x823053203210a0833180) = box36653_2_gram10_run0 :=
  box36653_2_gram10_run0_eq

private def box36653_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram10_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram10_left : Option (Grid 11) := box36653_2_gram10_leftRows.map Grid.ofRows
private theorem box36653_2_gram10_left_eq : splitChild? row36653Orientation.signs box36653_2_gram10_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram10_left := by decide +kernel

private def box36653_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram10_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram10_right : Option (Grid 11) := box36653_2_gram10_rightRows.map Grid.ofRows
private theorem box36653_2_gram10_right_eq : splitChild? row36653Orientation.signs box36653_2_gram10_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram10_right := by decide +kernel

private def box36653_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram10_left.bind (run row36653Orientation.signs 8 0xa8508520821050a880a5a085a052a2858150))).map Grid.toRows)
private def box36653_2_gram11_run0 : Option (Grid 11) := box36653_2_gram11_run0Rows.map Grid.ofRows
private theorem box36653_2_gram11_run0_eq : (box36653_2_gram10_left.bind (run row36653Orientation.signs 8 0xa8508520821050a880a5a085a052a2858150)) = box36653_2_gram11_run0 := by decide +kernel

private def box36653_2_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram11_run0.bind (run row36653Orientation.signs 1 0xa850))).map Grid.toRows)
private def box36653_2_gram11_run8 : Option (Grid 11) := box36653_2_gram11_run8Rows.map Grid.ofRows
private theorem box36653_2_gram11_run8_eq : (box36653_2_gram11_run0.bind (run row36653Orientation.signs 1 0xa850)) = box36653_2_gram11_run8 := by decide +kernel

private theorem box36653_2_gram11_run : box36653_2_gram10_left.bind (run row36653Orientation.signs 9 0xa8508520821050a880a5a085a052a2858150) = box36653_2_gram11_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa8508520821050a880a5a085a052a2858150 box36653_2_gram11_run0_eq (box36653_2_gram11_run8_eq)

def box36653_2_gram11 : Tree 11 := .close 9 0xa8508520821050a880a5a085a052a2858150
private theorem box36653_2_gram11_checked : box36653_2_gram11.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram11_run (by decide +kernel)

private def box36653_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram10_right.bind (run row36653Orientation.signs 8 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8a0526532612053a8a285608565828250))).map Grid.toRows)
private def box36653_2_gram12_run0 : Option (Grid 11) := box36653_2_gram12_run0Rows.map Grid.ofRows
private theorem box36653_2_gram12_run0_eq : (box36653_2_gram10_right.bind (run row36653Orientation.signs 8 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8a0526532612053a8a285608565828250)) = box36653_2_gram12_run0 := by decide +kernel

private def box36653_2_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram12_run0.bind (run row36653Orientation.signs 8 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8))).map Grid.toRows)
private def box36653_2_gram12_run8 : Option (Grid 11) := box36653_2_gram12_run8Rows.map Grid.ofRows
private theorem box36653_2_gram12_run8_eq : (box36653_2_gram12_run0.bind (run row36653Orientation.signs 8 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8)) = box36653_2_gram12_run8 := by decide +kernel

private def box36653_2_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram12_run8.bind (run row36653Orientation.signs 8 0x531053a850a880a5a36531656184a083653285a032508150312064a853a8))).map Grid.toRows)
private def box36653_2_gram12_run16 : Option (Grid 11) := box36653_2_gram12_run16Rows.map Grid.ofRows
private theorem box36653_2_gram12_run16_eq : (box36653_2_gram12_run8.bind (run row36653Orientation.signs 8 0x531053a850a880a5a36531656184a083653285a032508150312064a853a8)) = box36653_2_gram12_run16 := by decide +kernel

private def box36653_2_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram12_run16.bind (run row36653Orientation.signs 7 0x531053a850a880a5a36531656184))).map Grid.toRows)
private def box36653_2_gram12_run24 : Option (Grid 11) := box36653_2_gram12_run24Rows.map Grid.ofRows
private theorem box36653_2_gram12_run24_eq : (box36653_2_gram12_run16.bind (run row36653Orientation.signs 7 0x531053a850a880a5a36531656184)) = box36653_2_gram12_run24 := by decide +kernel

private theorem box36653_2_gram12_run : box36653_2_gram10_right.bind (run row36653Orientation.signs 31 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8a0526532612053a8a285608565828250) = box36653_2_gram12_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8a0526532612053a8a285608565828250 box36653_2_gram12_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8 box36653_2_gram12_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x531053a850a880a5a36531656184a083653285a032508150312064a853a8 box36653_2_gram12_run16_eq (box36653_2_gram12_run24_eq)))

def box36653_2_gram12 : Tree 11 := .close 31 0x531053a850a880a5a36531656184a083653285a032508150312064a853a850a8a38680a5a685a08585a0215050a8a0526532612053a8a285608565828250
private theorem box36653_2_gram12_checked : box36653_2_gram12.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram12_run (by decide +kernel)

def box36653_2_gram10 : Tree 11 := .split 5 0x823053203210a0833180 5 8 (-143861397634744) box36653_2_gram11 box36653_2_gram12
private theorem box36653_2_gram10_checked : box36653_2_gram10.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram10_run box36653_2_gram10_left_eq box36653_2_gram10_right_eq box36653_2_gram11_checked box36653_2_gram12_checked

private def box36653_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram9_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram13_run0 : Option (Grid 11) := box36653_2_gram13_run0Rows.map Grid.ofRows
private theorem box36653_2_gram13_run0_eq : (box36653_2_gram9_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram13_run0 := by decide +kernel

private theorem box36653_2_gram13_run : box36653_2_gram9_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram13_run0 :=
  box36653_2_gram13_run0_eq

private def box36653_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram13_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram13_left : Option (Grid 11) := box36653_2_gram13_leftRows.map Grid.ofRows
private theorem box36653_2_gram13_left_eq : splitChild? row36653Orientation.signs box36653_2_gram13_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram13_left := by decide +kernel

private def box36653_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram13_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram13_right : Option (Grid 11) := box36653_2_gram13_rightRows.map Grid.ofRows
private theorem box36653_2_gram13_right_eq : splitChild? row36653Orientation.signs box36653_2_gram13_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram13_right := by decide +kernel

private def box36653_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150))).map Grid.toRows)
private def box36653_2_gram14_run0 : Option (Grid 11) := box36653_2_gram14_run0Rows.map Grid.ofRows
private theorem box36653_2_gram14_run0_eq : (box36653_2_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150)) = box36653_2_gram14_run0 := by decide +kernel

private theorem box36653_2_gram14_run : box36653_2_gram13_left.bind (run row36653Orientation.signs 6 0xa685a285821065a854a88150) = box36653_2_gram14_run0 :=
  box36653_2_gram14_run0_eq

private def box36653_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram14_run0 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram14_left : Option (Grid 11) := box36653_2_gram14_leftRows.map Grid.ofRows
private theorem box36653_2_gram14_left_eq : splitChild? row36653Orientation.signs box36653_2_gram14_run0 0 0 0 5 (66392500394353) false = box36653_2_gram14_left := by decide +kernel

private def box36653_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram14_run0 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram14_right : Option (Grid 11) := box36653_2_gram14_rightRows.map Grid.ofRows
private theorem box36653_2_gram14_right_eq : splitChild? row36653Orientation.signs box36653_2_gram14_run0 0 0 0 5 (66392500394353) true = box36653_2_gram14_right := by decide +kernel

private def box36653_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052))).map Grid.toRows)
private def box36653_2_gram15_run0 : Option (Grid 11) := box36653_2_gram15_run0Rows.map Grid.ofRows
private theorem box36653_2_gram15_run0_eq : (box36653_2_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052)) = box36653_2_gram15_run0 := by decide +kernel

private theorem box36653_2_gram15_run : box36653_2_gram14_left.bind (run row36653Orientation.signs 3 0x80a5a085a052) = box36653_2_gram15_run0 :=
  box36653_2_gram15_run0_eq

def box36653_2_gram15 : Tree 11 := .close 3 0x80a5a085a052
private theorem box36653_2_gram15_checked : box36653_2_gram15.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram15_run (by decide +kernel)

private def box36653_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram14_right.bind (run row36653Orientation.signs 8 0xa085a063605285a065a0a680a085a054a052a285821060522150))).map Grid.toRows)
private def box36653_2_gram16_run0 : Option (Grid 11) := box36653_2_gram16_run0Rows.map Grid.ofRows
private theorem box36653_2_gram16_run0_eq : (box36653_2_gram14_right.bind (run row36653Orientation.signs 8 0xa085a063605285a065a0a680a085a054a052a285821060522150)) = box36653_2_gram16_run0 := by decide +kernel

private def box36653_2_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram16_run0.bind (run row36653Orientation.signs 5 0xa085a063605285a065a0))).map Grid.toRows)
private def box36653_2_gram16_run8 : Option (Grid 11) := box36653_2_gram16_run8Rows.map Grid.ofRows
private theorem box36653_2_gram16_run8_eq : (box36653_2_gram16_run0.bind (run row36653Orientation.signs 5 0xa085a063605285a065a0)) = box36653_2_gram16_run8 := by decide +kernel

private theorem box36653_2_gram16_run : box36653_2_gram14_right.bind (run row36653Orientation.signs 13 0xa085a063605285a065a0a680a085a054a052a285821060522150) = box36653_2_gram16_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a063605285a065a0a680a085a054a052a285821060522150 box36653_2_gram16_run0_eq (box36653_2_gram16_run8_eq)

def box36653_2_gram16 : Tree 11 := .close 13 0xa085a063605285a065a0a680a085a054a052a285821060522150
private theorem box36653_2_gram16_checked : box36653_2_gram16.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram16_run (by decide +kernel)

def box36653_2_gram14 : Tree 11 := .split 6 0xa685a285821065a854a88150 0 5 (66392500394353) box36653_2_gram15 box36653_2_gram16
private theorem box36653_2_gram14_checked : box36653_2_gram14.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram14_run box36653_2_gram14_left_eq box36653_2_gram14_right_eq box36653_2_gram15_checked box36653_2_gram16_checked

private def box36653_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram13_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_2_gram17_run0 : Option (Grid 11) := box36653_2_gram17_run0Rows.map Grid.ofRows
private theorem box36653_2_gram17_run0_eq : (box36653_2_gram13_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_2_gram17_run0 := by decide +kernel

private theorem box36653_2_gram17_run : box36653_2_gram13_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_2_gram17_run0 :=
  box36653_2_gram17_run0_eq

private def box36653_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram17_run0 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram17_left : Option (Grid 11) := box36653_2_gram17_leftRows.map Grid.ofRows
private theorem box36653_2_gram17_left_eq : splitChild? row36653Orientation.signs box36653_2_gram17_run0 0 0 0 5 (66392500394353) false = box36653_2_gram17_left := by decide +kernel

private def box36653_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram17_run0 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram17_right : Option (Grid 11) := box36653_2_gram17_rightRows.map Grid.ofRows
private theorem box36653_2_gram17_right_eq : splitChild? row36653Orientation.signs box36653_2_gram17_run0 0 0 0 5 (66392500394353) true = box36653_2_gram17_right := by decide +kernel

private def box36653_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram17_left.bind (run row36653Orientation.signs 3 0xa08585a0a052))).map Grid.toRows)
private def box36653_2_gram18_run0 : Option (Grid 11) := box36653_2_gram18_run0Rows.map Grid.ofRows
private theorem box36653_2_gram18_run0_eq : (box36653_2_gram17_left.bind (run row36653Orientation.signs 3 0xa08585a0a052)) = box36653_2_gram18_run0 := by decide +kernel

private theorem box36653_2_gram18_run : box36653_2_gram17_left.bind (run row36653Orientation.signs 3 0xa08585a0a052) = box36653_2_gram18_run0 :=
  box36653_2_gram18_run0_eq

def box36653_2_gram18 : Tree 11 := .close 3 0xa08585a0a052
private theorem box36653_2_gram18_checked : box36653_2_gram18.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram18_run (by decide +kernel)

private def box36653_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram17_right.bind (run row36653Orientation.signs 5 0xa052a285821081502150))).map Grid.toRows)
private def box36653_2_gram19_run0 : Option (Grid 11) := box36653_2_gram19_run0Rows.map Grid.ofRows
private theorem box36653_2_gram19_run0_eq : (box36653_2_gram17_right.bind (run row36653Orientation.signs 5 0xa052a285821081502150)) = box36653_2_gram19_run0 := by decide +kernel

private theorem box36653_2_gram19_run : box36653_2_gram17_right.bind (run row36653Orientation.signs 5 0xa052a285821081502150) = box36653_2_gram19_run0 :=
  box36653_2_gram19_run0_eq

private def box36653_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram19_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram19_left : Option (Grid 11) := box36653_2_gram19_leftRows.map Grid.ofRows
private theorem box36653_2_gram19_left_eq : splitChild? row36653Orientation.signs box36653_2_gram19_run0 0 0 0 8 (66392500394353) false = box36653_2_gram19_left := by decide +kernel

private def box36653_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram19_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram19_right : Option (Grid 11) := box36653_2_gram19_rightRows.map Grid.ofRows
private theorem box36653_2_gram19_right_eq : splitChild? row36653Orientation.signs box36653_2_gram19_run0 0 0 0 8 (66392500394353) true = box36653_2_gram19_right := by decide +kernel

private def box36653_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram19_left.bind (run row36653Orientation.signs 3 0xa085a08385a0))).map Grid.toRows)
private def box36653_2_gram20_run0 : Option (Grid 11) := box36653_2_gram20_run0Rows.map Grid.ofRows
private theorem box36653_2_gram20_run0_eq : (box36653_2_gram19_left.bind (run row36653Orientation.signs 3 0xa085a08385a0)) = box36653_2_gram20_run0 := by decide +kernel

private theorem box36653_2_gram20_run : box36653_2_gram19_left.bind (run row36653Orientation.signs 3 0xa085a08385a0) = box36653_2_gram20_run0 :=
  box36653_2_gram20_run0_eq

def box36653_2_gram20 : Tree 11 := .close 3 0xa085a08385a0
private theorem box36653_2_gram20_checked : box36653_2_gram20.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram20_run (by decide +kernel)

private def box36653_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram19_right.bind (run row36653Orientation.signs 8 0x80a5a0855083a05253805310a285318081508210))).map Grid.toRows)
private def box36653_2_gram21_run0 : Option (Grid 11) := box36653_2_gram21_run0Rows.map Grid.ofRows
private theorem box36653_2_gram21_run0_eq : (box36653_2_gram19_right.bind (run row36653Orientation.signs 8 0x80a5a0855083a05253805310a285318081508210)) = box36653_2_gram21_run0 := by decide +kernel

private def box36653_2_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram21_run0.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_2_gram21_run8 : Option (Grid 11) := box36653_2_gram21_run8Rows.map Grid.ofRows
private theorem box36653_2_gram21_run8_eq : (box36653_2_gram21_run0.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_2_gram21_run8 := by decide +kernel

private theorem box36653_2_gram21_run : box36653_2_gram19_right.bind (run row36653Orientation.signs 10 0x80a5a0855083a05253805310a285318081508210) = box36653_2_gram21_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a0855083a05253805310a285318081508210 box36653_2_gram21_run0_eq (box36653_2_gram21_run8_eq)

def box36653_2_gram21 : Tree 11 := .close 10 0x80a5a0855083a05253805310a285318081508210
private theorem box36653_2_gram21_checked : box36653_2_gram21.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram21_run (by decide +kernel)

def box36653_2_gram19 : Tree 11 := .split 5 0xa052a285821081502150 0 8 (66392500394353) box36653_2_gram20 box36653_2_gram21
private theorem box36653_2_gram19_checked : box36653_2_gram19.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram19_run box36653_2_gram19_left_eq box36653_2_gram19_right_eq box36653_2_gram20_checked box36653_2_gram21_checked

def box36653_2_gram17 : Tree 11 := .split 2 0x53a8a285 0 5 (66392500394353) box36653_2_gram18 box36653_2_gram19
private theorem box36653_2_gram17_checked : box36653_2_gram17.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram17_run box36653_2_gram17_left_eq box36653_2_gram17_right_eq box36653_2_gram18_checked box36653_2_gram19_checked

def box36653_2_gram13 : Tree 11 := .split 1 0xa083 5 8 (-143861397634744) box36653_2_gram14 box36653_2_gram17
private theorem box36653_2_gram13_checked : box36653_2_gram13.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram13_run box36653_2_gram13_left_eq box36653_2_gram13_right_eq box36653_2_gram14_checked box36653_2_gram17_checked

def box36653_2_gram9 : Tree 11 := .split 1 0x3120 0 8 (40569534647557) box36653_2_gram10 box36653_2_gram13
private theorem box36653_2_gram9_checked : box36653_2_gram9.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram9_run box36653_2_gram9_left_eq box36653_2_gram9_right_eq box36653_2_gram10_checked box36653_2_gram13_checked

def box36653_2_gram3 : Tree 11 := .split 0 0x0 0 5 (40569534647557) box36653_2_gram4 box36653_2_gram9
private theorem box36653_2_gram3_checked : box36653_2_gram3.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram3_run box36653_2_gram3_left_eq box36653_2_gram3_right_eq box36653_2_gram4_checked box36653_2_gram9_checked

private theorem box36653_2_gram22_run : box36653_2_gram2_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram2_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram2_right

private def box36653_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram2_right 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram22_left : Option (Grid 11) := box36653_2_gram22_leftRows.map Grid.ofRows
private theorem box36653_2_gram22_left_eq : splitChild? row36653Orientation.signs box36653_2_gram2_right 0 0 5 8 (-40569534647558) false = box36653_2_gram22_left := by decide +kernel

private def box36653_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram2_right 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram22_right : Option (Grid 11) := box36653_2_gram22_rightRows.map Grid.ofRows
private theorem box36653_2_gram22_right_eq : splitChild? row36653Orientation.signs box36653_2_gram2_right 0 0 5 8 (-40569534647558) true = box36653_2_gram22_right := by decide +kernel

private def box36653_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram22_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram23_run0 : Option (Grid 11) := box36653_2_gram23_run0Rows.map Grid.ofRows
private theorem box36653_2_gram23_run0_eq : (box36653_2_gram22_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram23_run0 := by decide +kernel

private theorem box36653_2_gram23_run : box36653_2_gram22_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_2_gram23_run0 :=
  box36653_2_gram23_run0_eq

private def box36653_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram23_run0 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram23_left : Option (Grid 11) := box36653_2_gram23_leftRows.map Grid.ofRows
private theorem box36653_2_gram23_left_eq : splitChild? row36653Orientation.signs box36653_2_gram23_run0 0 0 0 5 (40569534647557) false = box36653_2_gram23_left := by decide +kernel

private def box36653_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram23_run0 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram23_right : Option (Grid 11) := box36653_2_gram23_rightRows.map Grid.ofRows
private theorem box36653_2_gram23_right_eq : splitChild? row36653Orientation.signs box36653_2_gram23_run0 0 0 0 5 (40569534647557) true = box36653_2_gram23_right := by decide +kernel

private def box36653_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram23_left.bind (run row36653Orientation.signs 8 0x306565836053603253616350653065205320612031206053603232606520605360325021326021505320608550212150))).map Grid.toRows)
private def box36653_2_gram24_run0 : Option (Grid 11) := box36653_2_gram24_run0Rows.map Grid.ofRows
private theorem box36653_2_gram24_run0_eq : (box36653_2_gram23_left.bind (run row36653Orientation.signs 8 0x306565836053603253616350653065205320612031206053603232606520605360325021326021505320608550212150)) = box36653_2_gram24_run0 := by decide +kernel

private def box36653_2_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram24_run0.bind (run row36653Orientation.signs 8 0x3065658360536032536163506530652053206120312060536032326065206053))).map Grid.toRows)
private def box36653_2_gram24_run8 : Option (Grid 11) := box36653_2_gram24_run8Rows.map Grid.ofRows
private theorem box36653_2_gram24_run8_eq : (box36653_2_gram24_run0.bind (run row36653Orientation.signs 8 0x3065658360536032536163506530652053206120312060536032326065206053)) = box36653_2_gram24_run8 := by decide +kernel

private def box36653_2_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram24_run8.bind (run row36653Orientation.signs 8 0x30656583605360325361635065306520))).map Grid.toRows)
private def box36653_2_gram24_run16 : Option (Grid 11) := box36653_2_gram24_run16Rows.map Grid.ofRows
private theorem box36653_2_gram24_run16_eq : (box36653_2_gram24_run8.bind (run row36653Orientation.signs 8 0x30656583605360325361635065306520)) = box36653_2_gram24_run16 := by decide +kernel

private theorem box36653_2_gram24_run : box36653_2_gram23_left.bind (run row36653Orientation.signs 24 0x306565836053603253616350653065205320612031206053603232606520605360325021326021505320608550212150) = box36653_2_gram24_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x306565836053603253616350653065205320612031206053603232606520605360325021326021505320608550212150 box36653_2_gram24_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x3065658360536032536163506530652053206120312060536032326065206053 box36653_2_gram24_run8_eq (box36653_2_gram24_run16_eq))

def box36653_2_gram24 : Tree 11 := .close 24 0x306565836053603253616350653065205320612031206053603232606520605360325021326021505320608550212150
private theorem box36653_2_gram24_checked : box36653_2_gram24.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram24_run (by decide +kernel)

private def box36653_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram23_right.bind (run row36653Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36653_2_gram25_run0 : Option (Grid 11) := box36653_2_gram25_run0Rows.map Grid.ofRows
private theorem box36653_2_gram25_run0_eq : (box36653_2_gram23_right.bind (run row36653Orientation.signs 1 0x3120)) = box36653_2_gram25_run0 := by decide +kernel

private theorem box36653_2_gram25_run : box36653_2_gram23_right.bind (run row36653Orientation.signs 1 0x3120) = box36653_2_gram25_run0 :=
  box36653_2_gram25_run0_eq

private def box36653_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram25_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram25_left : Option (Grid 11) := box36653_2_gram25_leftRows.map Grid.ofRows
private theorem box36653_2_gram25_left_eq : splitChild? row36653Orientation.signs box36653_2_gram25_run0 0 0 0 8 (40569534647557) false = box36653_2_gram25_left := by decide +kernel

private def box36653_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram25_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram25_right : Option (Grid 11) := box36653_2_gram25_rightRows.map Grid.ofRows
private theorem box36653_2_gram25_right_eq : splitChild? row36653Orientation.signs box36653_2_gram25_run0 0 0 0 8 (40569534647557) true = box36653_2_gram25_right := by decide +kernel

private def box36653_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram25_left.bind (run row36653Orientation.signs 8 0x3051503131505320321053a8a36531656580612053a8a386a6856085653260325310321031808150))).map Grid.toRows)
private def box36653_2_gram26_run0 : Option (Grid 11) := box36653_2_gram26_run0Rows.map Grid.ofRows
private theorem box36653_2_gram26_run0_eq : (box36653_2_gram25_left.bind (run row36653Orientation.signs 8 0x3051503131505320321053a8a36531656580612053a8a386a6856085653260325310321031808150)) = box36653_2_gram26_run0 := by decide +kernel

private def box36653_2_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram26_run0.bind (run row36653Orientation.signs 8 0x3051503131505320321053a8a36531656580612053a8a386))).map Grid.toRows)
private def box36653_2_gram26_run8 : Option (Grid 11) := box36653_2_gram26_run8Rows.map Grid.ofRows
private theorem box36653_2_gram26_run8_eq : (box36653_2_gram26_run0.bind (run row36653Orientation.signs 8 0x3051503131505320321053a8a36531656580612053a8a386)) = box36653_2_gram26_run8 := by decide +kernel

private def box36653_2_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram26_run8.bind (run row36653Orientation.signs 4 0x3051503131505320))).map Grid.toRows)
private def box36653_2_gram26_run16 : Option (Grid 11) := box36653_2_gram26_run16Rows.map Grid.ofRows
private theorem box36653_2_gram26_run16_eq : (box36653_2_gram26_run8.bind (run row36653Orientation.signs 4 0x3051503131505320)) = box36653_2_gram26_run16 := by decide +kernel

private theorem box36653_2_gram26_run : box36653_2_gram25_left.bind (run row36653Orientation.signs 20 0x3051503131505320321053a8a36531656580612053a8a386a6856085653260325310321031808150) = box36653_2_gram26_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x3051503131505320321053a8a36531656580612053a8a386a6856085653260325310321031808150 box36653_2_gram26_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x3051503131505320321053a8a36531656580612053a8a386 box36653_2_gram26_run8_eq (box36653_2_gram26_run16_eq))

def box36653_2_gram26 : Tree 11 := .close 20 0x3051503131505320321053a8a36531656580612053a8a386a6856085653260325310321031808150
private theorem box36653_2_gram26_checked : box36653_2_gram26.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram26_run (by decide +kernel)

private theorem box36653_2_gram27_run : box36653_2_gram25_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram25_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram25_right

private def box36653_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram25_right 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram27_left : Option (Grid 11) := box36653_2_gram27_leftRows.map Grid.ofRows
private theorem box36653_2_gram27_left_eq : splitChild? row36653Orientation.signs box36653_2_gram25_right 0 0 0 5 (66392500394353) false = box36653_2_gram27_left := by decide +kernel

private def box36653_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram25_right 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram27_right : Option (Grid 11) := box36653_2_gram27_rightRows.map Grid.ofRows
private theorem box36653_2_gram27_right_eq : splitChild? row36653Orientation.signs box36653_2_gram25_right 0 0 0 5 (66392500394353) true = box36653_2_gram27_right := by decide +kernel

private def box36653_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram27_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053203210a2853180825081502150))).map Grid.toRows)
private def box36653_2_gram28_run0 : Option (Grid 11) := box36653_2_gram28_run0Rows.map Grid.ofRows
private theorem box36653_2_gram28_run0_eq : (box36653_2_gram27_left.bind (run row36653Orientation.signs 8 0x80a5a085a0838053a052853053203210a2853180825081502150)) = box36653_2_gram28_run0 := by decide +kernel

private def box36653_2_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram28_run0.bind (run row36653Orientation.signs 5 0x80a5a085a0838053a052))).map Grid.toRows)
private def box36653_2_gram28_run8 : Option (Grid 11) := box36653_2_gram28_run8Rows.map Grid.ofRows
private theorem box36653_2_gram28_run8_eq : (box36653_2_gram28_run0.bind (run row36653Orientation.signs 5 0x80a5a085a0838053a052)) = box36653_2_gram28_run8 := by decide +kernel

private theorem box36653_2_gram28_run : box36653_2_gram27_left.bind (run row36653Orientation.signs 13 0x80a5a085a0838053a052853053203210a2853180825081502150) = box36653_2_gram28_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a085a0838053a052853053203210a2853180825081502150 box36653_2_gram28_run0_eq (box36653_2_gram28_run8_eq)

def box36653_2_gram28 : Tree 11 := .close 13 0x80a5a085a0838053a052853053203210a2853180825081502150
private theorem box36653_2_gram28_checked : box36653_2_gram28.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram28_run (by decide +kernel)

private def box36653_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram27_right.bind (run row36653Orientation.signs 7 0xa05253805310a285318082508150))).map Grid.toRows)
private def box36653_2_gram29_run0 : Option (Grid 11) := box36653_2_gram29_run0Rows.map Grid.ofRows
private theorem box36653_2_gram29_run0_eq : (box36653_2_gram27_right.bind (run row36653Orientation.signs 7 0xa05253805310a285318082508150)) = box36653_2_gram29_run0 := by decide +kernel

private theorem box36653_2_gram29_run : box36653_2_gram27_right.bind (run row36653Orientation.signs 7 0xa05253805310a285318082508150) = box36653_2_gram29_run0 :=
  box36653_2_gram29_run0_eq

private def box36653_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram29_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram29_left : Option (Grid 11) := box36653_2_gram29_leftRows.map Grid.ofRows
private theorem box36653_2_gram29_left_eq : splitChild? row36653Orientation.signs box36653_2_gram29_run0 0 0 0 8 (66392500394353) false = box36653_2_gram29_left := by decide +kernel

private def box36653_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram29_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram29_right : Option (Grid 11) := box36653_2_gram29_rightRows.map Grid.ofRows
private theorem box36653_2_gram29_right_eq : splitChild? row36653Orientation.signs box36653_2_gram29_run0 0 0 0 8 (66392500394353) true = box36653_2_gram29_right := by decide +kernel

private def box36653_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram29_left.bind (run row36653Orientation.signs 8 0x31a0a380a180315050a880a5a085a083538031808150))).map Grid.toRows)
private def box36653_2_gram30_run0 : Option (Grid 11) := box36653_2_gram30_run0Rows.map Grid.ofRows
private theorem box36653_2_gram30_run0_eq : (box36653_2_gram29_left.bind (run row36653Orientation.signs 8 0x31a0a380a180315050a880a5a085a083538031808150)) = box36653_2_gram30_run0 := by decide +kernel

private def box36653_2_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram30_run0.bind (run row36653Orientation.signs 3 0x31a0a380a180))).map Grid.toRows)
private def box36653_2_gram30_run8 : Option (Grid 11) := box36653_2_gram30_run8Rows.map Grid.ofRows
private theorem box36653_2_gram30_run8_eq : (box36653_2_gram30_run0.bind (run row36653Orientation.signs 3 0x31a0a380a180)) = box36653_2_gram30_run8 := by decide +kernel

private theorem box36653_2_gram30_run : box36653_2_gram29_left.bind (run row36653Orientation.signs 11 0x31a0a380a180315050a880a5a085a083538031808150) = box36653_2_gram30_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x31a0a380a180315050a880a5a085a083538031808150 box36653_2_gram30_run0_eq (box36653_2_gram30_run8_eq)

def box36653_2_gram30 : Tree 11 := .close 11 0x31a0a380a180315050a880a5a085a083538031808150
private theorem box36653_2_gram30_checked : box36653_2_gram30.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram30_run (by decide +kernel)

private def box36653_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram29_right.bind (run row36653Orientation.signs 6 0x80a5a085a083508353808530))).map Grid.toRows)
private def box36653_2_gram31_run0 : Option (Grid 11) := box36653_2_gram31_run0Rows.map Grid.ofRows
private theorem box36653_2_gram31_run0_eq : (box36653_2_gram29_right.bind (run row36653Orientation.signs 6 0x80a5a085a083508353808530)) = box36653_2_gram31_run0 := by decide +kernel

private theorem box36653_2_gram31_run : box36653_2_gram29_right.bind (run row36653Orientation.signs 6 0x80a5a085a083508353808530) = box36653_2_gram31_run0 :=
  box36653_2_gram31_run0_eq

def box36653_2_gram31 : Tree 11 := .close 6 0x80a5a085a083508353808530
private theorem box36653_2_gram31_checked : box36653_2_gram31.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram31_run (by decide +kernel)

def box36653_2_gram29 : Tree 11 := .split 7 0xa05253805310a285318082508150 0 8 (66392500394353) box36653_2_gram30 box36653_2_gram31
private theorem box36653_2_gram29_checked : box36653_2_gram29.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram29_run box36653_2_gram29_left_eq box36653_2_gram29_right_eq box36653_2_gram30_checked box36653_2_gram31_checked

def box36653_2_gram27 : Tree 11 := .split 0 0x0 0 5 (66392500394353) box36653_2_gram28 box36653_2_gram29
private theorem box36653_2_gram27_checked : box36653_2_gram27.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram27_run box36653_2_gram27_left_eq box36653_2_gram27_right_eq box36653_2_gram28_checked box36653_2_gram29_checked

def box36653_2_gram25 : Tree 11 := .split 1 0x3120 0 8 (40569534647557) box36653_2_gram26 box36653_2_gram27
private theorem box36653_2_gram25_checked : box36653_2_gram25.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram25_run box36653_2_gram25_left_eq box36653_2_gram25_right_eq box36653_2_gram26_checked box36653_2_gram27_checked

def box36653_2_gram23 : Tree 11 := .split 1 0x53a8 0 5 (40569534647557) box36653_2_gram24 box36653_2_gram25
private theorem box36653_2_gram23_checked : box36653_2_gram23.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram23_run box36653_2_gram23_left_eq box36653_2_gram23_right_eq box36653_2_gram24_checked box36653_2_gram25_checked

private def box36653_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram22_right.bind (run row36653Orientation.signs 2 0x54a853a8))).map Grid.toRows)
private def box36653_2_gram32_run0 : Option (Grid 11) := box36653_2_gram32_run0Rows.map Grid.ofRows
private theorem box36653_2_gram32_run0_eq : (box36653_2_gram22_right.bind (run row36653Orientation.signs 2 0x54a853a8)) = box36653_2_gram32_run0 := by decide +kernel

private theorem box36653_2_gram32_run : box36653_2_gram22_right.bind (run row36653Orientation.signs 2 0x54a853a8) = box36653_2_gram32_run0 :=
  box36653_2_gram32_run0_eq

private def box36653_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram32_run0 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram32_left : Option (Grid 11) := box36653_2_gram32_leftRows.map Grid.ofRows
private theorem box36653_2_gram32_left_eq : splitChild? row36653Orientation.signs box36653_2_gram32_run0 0 0 0 5 (40569534647557) false = box36653_2_gram32_left := by decide +kernel

private def box36653_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram32_run0 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram32_right : Option (Grid 11) := box36653_2_gram32_rightRows.map Grid.ofRows
private theorem box36653_2_gram32_right_eq : splitChild? row36653Orientation.signs box36653_2_gram32_run0 0 0 0 5 (40569534647557) true = box36653_2_gram32_right := by decide +kernel

private def box36653_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram32_left.bind (run row36653Orientation.signs 8 0x315053203120321031656530652061203120321060536032502131805360815021506520532031203210605365826032502131808250815021505320312050212150))).map Grid.toRows)
private def box36653_2_gram33_run0 : Option (Grid 11) := box36653_2_gram33_run0Rows.map Grid.ofRows
private theorem box36653_2_gram33_run0_eq : (box36653_2_gram32_left.bind (run row36653Orientation.signs 8 0x315053203120321031656530652061203120321060536032502131805360815021506520532031203210605365826032502131808250815021505320312050212150)) = box36653_2_gram33_run0 := by decide +kernel

private def box36653_2_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram33_run0.bind (run row36653Orientation.signs 8 0x3150532031203210316565306520612031203210605360325021318053608150215065205320312032106053658260325021))).map Grid.toRows)
private def box36653_2_gram33_run8 : Option (Grid 11) := box36653_2_gram33_run8Rows.map Grid.ofRows
private theorem box36653_2_gram33_run8_eq : (box36653_2_gram33_run0.bind (run row36653Orientation.signs 8 0x3150532031203210316565306520612031203210605360325021318053608150215065205320312032106053658260325021)) = box36653_2_gram33_run8 := by decide +kernel

private def box36653_2_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram33_run8.bind (run row36653Orientation.signs 8 0x31505320312032103165653065206120312032106053603250213180536081502150))).map Grid.toRows)
private def box36653_2_gram33_run16 : Option (Grid 11) := box36653_2_gram33_run16Rows.map Grid.ofRows
private theorem box36653_2_gram33_run16_eq : (box36653_2_gram33_run8.bind (run row36653Orientation.signs 8 0x31505320312032103165653065206120312032106053603250213180536081502150)) = box36653_2_gram33_run16 := by decide +kernel

private def box36653_2_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram33_run16.bind (run row36653Orientation.signs 8 0x315053203120321031656530652061203120))).map Grid.toRows)
private def box36653_2_gram33_run24 : Option (Grid 11) := box36653_2_gram33_run24Rows.map Grid.ofRows
private theorem box36653_2_gram33_run24_eq : (box36653_2_gram33_run16.bind (run row36653Orientation.signs 8 0x315053203120321031656530652061203120)) = box36653_2_gram33_run24 := by decide +kernel

private def box36653_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram33_run24.bind (run row36653Orientation.signs 1 0x3150))).map Grid.toRows)
private def box36653_2_gram33_run32 : Option (Grid 11) := box36653_2_gram33_run32Rows.map Grid.ofRows
private theorem box36653_2_gram33_run32_eq : (box36653_2_gram33_run24.bind (run row36653Orientation.signs 1 0x3150)) = box36653_2_gram33_run32 := by decide +kernel

private theorem box36653_2_gram33_run : box36653_2_gram32_left.bind (run row36653Orientation.signs 33 0x315053203120321031656530652061203120321060536032502131805360815021506520532031203210605365826032502131808250815021505320312050212150) = box36653_2_gram33_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x315053203120321031656530652061203120321060536032502131805360815021506520532031203210605365826032502131808250815021505320312050212150 box36653_2_gram33_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x3150532031203210316565306520612031203210605360325021318053608150215065205320312032106053658260325021 box36653_2_gram33_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x31505320312032103165653065206120312032106053603250213180536081502150 box36653_2_gram33_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x315053203120321031656530652061203120 box36653_2_gram33_run24_eq (box36653_2_gram33_run32_eq))))

def box36653_2_gram33 : Tree 11 := .close 33 0x315053203120321031656530652061203120321060536032502131805360815021506520532031203210605365826032502131808250815021505320312050212150
private theorem box36653_2_gram33_checked : box36653_2_gram33.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram33_run (by decide +kernel)

private def box36653_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram32_right.bind (run row36653Orientation.signs 8 0x54a1a152a0523120a285405182502150))).map Grid.toRows)
private def box36653_2_gram34_run0 : Option (Grid 11) := box36653_2_gram34_run0Rows.map Grid.ofRows
private theorem box36653_2_gram34_run0_eq : (box36653_2_gram32_right.bind (run row36653Orientation.signs 8 0x54a1a152a0523120a285405182502150)) = box36653_2_gram34_run0 := by decide +kernel

private theorem box36653_2_gram34_run : box36653_2_gram32_right.bind (run row36653Orientation.signs 8 0x54a1a152a0523120a285405182502150) = box36653_2_gram34_run0 :=
  box36653_2_gram34_run0_eq

private def box36653_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram34_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram34_left : Option (Grid 11) := box36653_2_gram34_leftRows.map Grid.ofRows
private theorem box36653_2_gram34_left_eq : splitChild? row36653Orientation.signs box36653_2_gram34_run0 0 0 0 8 (40569534647557) false = box36653_2_gram34_left := by decide +kernel

private def box36653_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram34_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram34_right : Option (Grid 11) := box36653_2_gram34_rightRows.map Grid.ofRows
private theorem box36653_2_gram34_right_eq : splitChild? row36653Orientation.signs box36653_2_gram34_run0 0 0 0 8 (40569534647557) true = box36653_2_gram34_right := by decide +kernel

private def box36653_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram34_left.bind (run row36653Orientation.signs 8 0x6042425140515480426064502150652050866085408580656532603254a1425140515480a1803210408131808150))).map Grid.toRows)
private def box36653_2_gram35_run0 : Option (Grid 11) := box36653_2_gram35_run0Rows.map Grid.ofRows
private theorem box36653_2_gram35_run0_eq : (box36653_2_gram34_left.bind (run row36653Orientation.signs 8 0x6042425140515480426064502150652050866085408580656532603254a1425140515480a1803210408131808150)) = box36653_2_gram35_run0 := by decide +kernel

private def box36653_2_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram35_run0.bind (run row36653Orientation.signs 8 0x6042425140515480426064502150652050866085408580656532603254a1))).map Grid.toRows)
private def box36653_2_gram35_run8 : Option (Grid 11) := box36653_2_gram35_run8Rows.map Grid.ofRows
private theorem box36653_2_gram35_run8_eq : (box36653_2_gram35_run0.bind (run row36653Orientation.signs 8 0x6042425140515480426064502150652050866085408580656532603254a1)) = box36653_2_gram35_run8 := by decide +kernel

private def box36653_2_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram35_run8.bind (run row36653Orientation.signs 7 0x6042425140515480426064502150))).map Grid.toRows)
private def box36653_2_gram35_run16 : Option (Grid 11) := box36653_2_gram35_run16Rows.map Grid.ofRows
private theorem box36653_2_gram35_run16_eq : (box36653_2_gram35_run8.bind (run row36653Orientation.signs 7 0x6042425140515480426064502150)) = box36653_2_gram35_run16 := by decide +kernel

private theorem box36653_2_gram35_run : box36653_2_gram34_left.bind (run row36653Orientation.signs 23 0x6042425140515480426064502150652050866085408580656532603254a1425140515480a1803210408131808150) = box36653_2_gram35_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6042425140515480426064502150652050866085408580656532603254a1425140515480a1803210408131808150 box36653_2_gram35_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6042425140515480426064502150652050866085408580656532603254a1 box36653_2_gram35_run8_eq (box36653_2_gram35_run16_eq))

def box36653_2_gram35 : Tree 11 := .close 23 0x6042425140515480426064502150652050866085408580656532603254a1425140515480a1803210408131808150
private theorem box36653_2_gram35_checked : box36653_2_gram35.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram34_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram35_run (by decide +kernel)

private def box36653_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram34_right.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a08354a1a340a154a054405154804380a08340515480))).map Grid.toRows)
private def box36653_2_gram36_run0 : Option (Grid 11) := box36653_2_gram36_run0Rows.map Grid.ofRows
private theorem box36653_2_gram36_run0_eq : (box36653_2_gram34_right.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a08354a1a340a154a054405154804380a08340515480)) = box36653_2_gram36_run0 := by decide +kernel

private def box36653_2_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram36_run0.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a08354a1a340))).map Grid.toRows)
private def box36653_2_gram36_run8 : Option (Grid 11) := box36653_2_gram36_run8Rows.map Grid.ofRows
private theorem box36653_2_gram36_run8_eq : (box36653_2_gram36_run0.bind (run row36653Orientation.signs 8 0xa45154a0a45040a5a054a08354a1a340)) = box36653_2_gram36_run8 := by decide +kernel

private theorem box36653_2_gram36_run : box36653_2_gram34_right.bind (run row36653Orientation.signs 16 0xa45154a0a45040a5a054a08354a1a340a154a054405154804380a08340515480) = box36653_2_gram36_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa45154a0a45040a5a054a08354a1a340a154a054405154804380a08340515480 box36653_2_gram36_run0_eq (box36653_2_gram36_run8_eq)

def box36653_2_gram36 : Tree 11 := .close 16 0xa45154a0a45040a5a054a08354a1a340a154a054405154804380a08340515480
private theorem box36653_2_gram36_checked : box36653_2_gram36.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram36_run (by decide +kernel)

def box36653_2_gram34 : Tree 11 := .split 8 0x54a1a152a0523120a285405182502150 0 8 (40569534647557) box36653_2_gram35 box36653_2_gram36
private theorem box36653_2_gram34_checked : box36653_2_gram34.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram34_run box36653_2_gram34_left_eq box36653_2_gram34_right_eq box36653_2_gram35_checked box36653_2_gram36_checked

def box36653_2_gram32 : Tree 11 := .split 2 0x54a853a8 0 5 (40569534647557) box36653_2_gram33 box36653_2_gram34
private theorem box36653_2_gram32_checked : box36653_2_gram32.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram32_run box36653_2_gram32_left_eq box36653_2_gram32_right_eq box36653_2_gram33_checked box36653_2_gram34_checked

def box36653_2_gram22 : Tree 11 := .split 0 0x0 5 8 (-40569534647558) box36653_2_gram23 box36653_2_gram32
private theorem box36653_2_gram22_checked : box36653_2_gram22.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram22_run box36653_2_gram22_left_eq box36653_2_gram22_right_eq box36653_2_gram23_checked box36653_2_gram32_checked

def box36653_2_gram2 : Tree 11 := .split 0 0x0 5 8 (-92215466141151) box36653_2_gram3 box36653_2_gram22
private theorem box36653_2_gram2_checked : box36653_2_gram2.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram2_run box36653_2_gram2_left_eq box36653_2_gram2_right_eq box36653_2_gram3_checked box36653_2_gram22_checked

private theorem box36653_2_gram37_run : box36653_2_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram1_right

private def box36653_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram1_right 0 0 5 8 (-92215466141151) false).map Grid.toRows)
private def box36653_2_gram37_left : Option (Grid 11) := box36653_2_gram37_leftRows.map Grid.ofRows
private theorem box36653_2_gram37_left_eq : splitChild? row36653Orientation.signs box36653_2_gram1_right 0 0 5 8 (-92215466141151) false = box36653_2_gram37_left := by decide +kernel

private def box36653_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram1_right 0 0 5 8 (-92215466141151) true).map Grid.toRows)
private def box36653_2_gram37_right : Option (Grid 11) := box36653_2_gram37_rightRows.map Grid.ofRows
private theorem box36653_2_gram37_right_eq : splitChild? row36653Orientation.signs box36653_2_gram1_right 0 0 5 8 (-92215466141151) true = box36653_2_gram37_right := by decide +kernel

private theorem box36653_2_gram38_run : box36653_2_gram37_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram37_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram37_left

private def box36653_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram37_left 0 0 0 8 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram38_left : Option (Grid 11) := box36653_2_gram38_leftRows.map Grid.ofRows
private theorem box36653_2_gram38_left_eq : splitChild? row36653Orientation.signs box36653_2_gram37_left 0 0 0 8 (143861397634743) false = box36653_2_gram38_left := by decide +kernel

private def box36653_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram37_left 0 0 0 8 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram38_right : Option (Grid 11) := box36653_2_gram38_rightRows.map Grid.ofRows
private theorem box36653_2_gram38_right_eq : splitChild? row36653Orientation.signs box36653_2_gram37_left 0 0 0 8 (143861397634743) true = box36653_2_gram38_right := by decide +kernel

private def box36653_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram38_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram39_run0 : Option (Grid 11) := box36653_2_gram39_run0Rows.map Grid.ofRows
private theorem box36653_2_gram39_run0_eq : (box36653_2_gram38_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram39_run0 := by decide +kernel

private theorem box36653_2_gram39_run : box36653_2_gram38_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram39_run0 :=
  box36653_2_gram39_run0_eq

private def box36653_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram39_run0 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram39_left : Option (Grid 11) := box36653_2_gram39_leftRows.map Grid.ofRows
private theorem box36653_2_gram39_left_eq : splitChild? row36653Orientation.signs box36653_2_gram39_run0 0 0 0 5 (40569534647557) false = box36653_2_gram39_left := by decide +kernel

private def box36653_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram39_run0 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram39_right : Option (Grid 11) := box36653_2_gram39_rightRows.map Grid.ofRows
private theorem box36653_2_gram39_right_eq : splitChild? row36653Orientation.signs box36653_2_gram39_run0 0 0 0 5 (40569534647557) true = box36653_2_gram39_right := by decide +kernel

private def box36653_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram39_left.bind (run row36653Orientation.signs 5 0x53103180815050212150))).map Grid.toRows)
private def box36653_2_gram40_run0 : Option (Grid 11) := box36653_2_gram40_run0Rows.map Grid.ofRows
private theorem box36653_2_gram40_run0_eq : (box36653_2_gram39_left.bind (run row36653Orientation.signs 5 0x53103180815050212150)) = box36653_2_gram40_run0 := by decide +kernel

private theorem box36653_2_gram40_run : box36653_2_gram39_left.bind (run row36653Orientation.signs 5 0x53103180815050212150) = box36653_2_gram40_run0 :=
  box36653_2_gram40_run0_eq

private def box36653_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram40_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram40_left : Option (Grid 11) := box36653_2_gram40_leftRows.map Grid.ofRows
private theorem box36653_2_gram40_left_eq : splitChild? row36653Orientation.signs box36653_2_gram40_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram40_left := by decide +kernel

private def box36653_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram40_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram40_right : Option (Grid 11) := box36653_2_gram40_rightRows.map Grid.ofRows
private theorem box36653_2_gram40_right_eq : splitChild? row36653Orientation.signs box36653_2_gram40_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram40_right := by decide +kernel

private def box36653_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram40_left.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285a0528210321054a831808150))).map Grid.toRows)
private def box36653_2_gram41_run0 : Option (Grid 11) := box36653_2_gram41_run0Rows.map Grid.ofRows
private theorem box36653_2_gram41_run0_eq : (box36653_2_gram40_left.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285a0528210321054a831808150)) = box36653_2_gram41_run0 := by decide +kernel

private def box36653_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram41_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243804210))).map Grid.toRows)
private def box36653_2_gram41_run8 : Option (Grid 11) := box36653_2_gram41_run8Rows.map Grid.ofRows
private theorem box36653_2_gram41_run8_eq : (box36653_2_gram41_run0.bind (run row36653Orientation.signs 6 0xa054a083a052a34243804210)) = box36653_2_gram41_run8 := by decide +kernel

private theorem box36653_2_gram41_run : box36653_2_gram40_left.bind (run row36653Orientation.signs 14 0xa054a083a052a3424380421040a5a285a0528210321054a831808150) = box36653_2_gram41_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a083a052a3424380421040a5a285a0528210321054a831808150 box36653_2_gram41_run0_eq (box36653_2_gram41_run8_eq)

def box36653_2_gram41 : Tree 11 := .close 14 0xa054a083a052a3424380421040a5a285a0528210321054a831808150
private theorem box36653_2_gram41_checked : box36653_2_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram41_run (by decide +kernel)

private def box36653_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram40_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_2_gram42_run0 : Option (Grid 11) := box36653_2_gram42_run0Rows.map Grid.ofRows
private theorem box36653_2_gram42_run0_eq : (box36653_2_gram40_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_2_gram42_run0 := by decide +kernel

private theorem box36653_2_gram42_run : box36653_2_gram40_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_2_gram42_run0 :=
  box36653_2_gram42_run0_eq

def box36653_2_gram42 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_2_gram42_checked : box36653_2_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram42_run (by decide +kernel)

def box36653_2_gram40 : Tree 11 := .split 5 0x53103180815050212150 5 8 (-143861397634744) box36653_2_gram41 box36653_2_gram42
private theorem box36653_2_gram40_checked : box36653_2_gram40.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram40_run box36653_2_gram40_left_eq box36653_2_gram40_right_eq box36653_2_gram41_checked box36653_2_gram42_checked

private theorem box36653_2_gram43_run : box36653_2_gram39_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram39_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram39_right

private def box36653_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram39_right 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram43_left : Option (Grid 11) := box36653_2_gram43_leftRows.map Grid.ofRows
private theorem box36653_2_gram43_left_eq : splitChild? row36653Orientation.signs box36653_2_gram39_right 0 0 5 8 (-143861397634744) false = box36653_2_gram43_left := by decide +kernel

private def box36653_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram39_right 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram43_right : Option (Grid 11) := box36653_2_gram43_rightRows.map Grid.ofRows
private theorem box36653_2_gram43_right_eq : splitChild? row36653Orientation.signs box36653_2_gram39_right 0 0 5 8 (-143861397634744) true = box36653_2_gram43_right := by decide +kernel

private def box36653_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram43_left.bind (run row36653Orientation.signs 2 0x65a854a8))).map Grid.toRows)
private def box36653_2_gram44_run0 : Option (Grid 11) := box36653_2_gram44_run0Rows.map Grid.ofRows
private theorem box36653_2_gram44_run0_eq : (box36653_2_gram43_left.bind (run row36653Orientation.signs 2 0x65a854a8)) = box36653_2_gram44_run0 := by decide +kernel

private theorem box36653_2_gram44_run : box36653_2_gram43_left.bind (run row36653Orientation.signs 2 0x65a854a8) = box36653_2_gram44_run0 :=
  box36653_2_gram44_run0_eq

private def box36653_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram44_run0 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram44_left : Option (Grid 11) := box36653_2_gram44_leftRows.map Grid.ofRows
private theorem box36653_2_gram44_left_eq : splitChild? row36653Orientation.signs box36653_2_gram44_run0 0 0 0 5 (66392500394353) false = box36653_2_gram44_left := by decide +kernel

private def box36653_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram44_run0 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram44_right : Option (Grid 11) := box36653_2_gram44_rightRows.map Grid.ofRows
private theorem box36653_2_gram44_right_eq : splitChild? row36653Orientation.signs box36653_2_gram44_run0 0 0 0 5 (66392500394353) true = box36653_2_gram44_right := by decide +kernel

private def box36653_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram44_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_2_gram45_run0 : Option (Grid 11) := box36653_2_gram45_run0Rows.map Grid.ofRows
private theorem box36653_2_gram45_run0_eq : (box36653_2_gram44_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_2_gram45_run0 := by decide +kernel

private theorem box36653_2_gram45_run : box36653_2_gram44_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_2_gram45_run0 :=
  box36653_2_gram45_run0_eq

private def box36653_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram45_run0 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram45_left : Option (Grid 11) := box36653_2_gram45_leftRows.map Grid.ofRows
private theorem box36653_2_gram45_left_eq : splitChild? row36653Orientation.signs box36653_2_gram45_run0 0 0 0 8 (118038431887946) false = box36653_2_gram45_left := by decide +kernel

private def box36653_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram45_run0 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram45_right : Option (Grid 11) := box36653_2_gram45_rightRows.map Grid.ofRows
private theorem box36653_2_gram45_right_eq : splitChild? row36653Orientation.signs box36653_2_gram45_run0 0 0 0 8 (118038431887946) true = box36653_2_gram45_right := by decide +kernel

private def box36653_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram45_left.bind (run row36653Orientation.signs 8 0xa054a083a342438054104210321040a5a0833180))).map Grid.toRows)
private def box36653_2_gram46_run0 : Option (Grid 11) := box36653_2_gram46_run0Rows.map Grid.ofRows
private theorem box36653_2_gram46_run0_eq : (box36653_2_gram45_left.bind (run row36653Orientation.signs 8 0xa054a083a342438054104210321040a5a0833180)) = box36653_2_gram46_run0 := by decide +kernel

private def box36653_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram46_run0.bind (run row36653Orientation.signs 2 0xa054a083))).map Grid.toRows)
private def box36653_2_gram46_run8 : Option (Grid 11) := box36653_2_gram46_run8Rows.map Grid.ofRows
private theorem box36653_2_gram46_run8_eq : (box36653_2_gram46_run0.bind (run row36653Orientation.signs 2 0xa054a083)) = box36653_2_gram46_run8 := by decide +kernel

private theorem box36653_2_gram46_run : box36653_2_gram45_left.bind (run row36653Orientation.signs 10 0xa054a083a342438054104210321040a5a0833180) = box36653_2_gram46_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a083a342438054104210321040a5a0833180 box36653_2_gram46_run0_eq (box36653_2_gram46_run8_eq)

def box36653_2_gram46 : Tree 11 := .close 10 0xa054a083a342438054104210321040a5a0833180
private theorem box36653_2_gram46_checked : box36653_2_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram46_run (by decide +kernel)

private def box36653_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram45_right.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a08331808210))).map Grid.toRows)
private def box36653_2_gram47_run0 : Option (Grid 11) := box36653_2_gram47_run0Rows.map Grid.ofRows
private theorem box36653_2_gram47_run0_eq : (box36653_2_gram45_right.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a08331808210)) = box36653_2_gram47_run0 := by decide +kernel

private def box36653_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram47_run0.bind (run row36653Orientation.signs 4 0xa054a083a052a342))).map Grid.toRows)
private def box36653_2_gram47_run8 : Option (Grid 11) := box36653_2_gram47_run8Rows.map Grid.ofRows
private theorem box36653_2_gram47_run8_eq : (box36653_2_gram47_run0.bind (run row36653Orientation.signs 4 0xa054a083a052a342)) = box36653_2_gram47_run8 := by decide +kernel

private theorem box36653_2_gram47_run : box36653_2_gram45_right.bind (run row36653Orientation.signs 12 0xa054a083a052a34243804210321040a5a285a08331808210) = box36653_2_gram47_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa054a083a052a34243804210321040a5a285a08331808210 box36653_2_gram47_run0_eq (box36653_2_gram47_run8_eq)

def box36653_2_gram47 : Tree 11 := .close 12 0xa054a083a052a34243804210321040a5a285a08331808210
private theorem box36653_2_gram47_checked : box36653_2_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram47_run (by decide +kernel)

def box36653_2_gram45 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (118038431887946) box36653_2_gram46 box36653_2_gram47
private theorem box36653_2_gram45_checked : box36653_2_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram45_run box36653_2_gram45_left_eq box36653_2_gram45_right_eq box36653_2_gram46_checked box36653_2_gram47_checked

private def box36653_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram44_right.bind (run row36653Orientation.signs 8 0xa054a052a2853260531082106052318081502150))).map Grid.toRows)
private def box36653_2_gram48_run0 : Option (Grid 11) := box36653_2_gram48_run0Rows.map Grid.ofRows
private theorem box36653_2_gram48_run0_eq : (box36653_2_gram44_right.bind (run row36653Orientation.signs 8 0xa054a052a2853260531082106052318081502150)) = box36653_2_gram48_run0 := by decide +kernel

private def box36653_2_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram48_run0.bind (run row36653Orientation.signs 2 0xa054a052))).map Grid.toRows)
private def box36653_2_gram48_run8 : Option (Grid 11) := box36653_2_gram48_run8Rows.map Grid.ofRows
private theorem box36653_2_gram48_run8_eq : (box36653_2_gram48_run0.bind (run row36653Orientation.signs 2 0xa054a052)) = box36653_2_gram48_run8 := by decide +kernel

private theorem box36653_2_gram48_run : box36653_2_gram44_right.bind (run row36653Orientation.signs 10 0xa054a052a2853260531082106052318081502150) = box36653_2_gram48_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa054a052a2853260531082106052318081502150 box36653_2_gram48_run0_eq (box36653_2_gram48_run8_eq)

private def box36653_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram48_run8 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram48_left : Option (Grid 11) := box36653_2_gram48_leftRows.map Grid.ofRows
private theorem box36653_2_gram48_left_eq : splitChild? row36653Orientation.signs box36653_2_gram48_run8 0 0 0 8 (118038431887946) false = box36653_2_gram48_left := by decide +kernel

private def box36653_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram48_run8 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram48_right : Option (Grid 11) := box36653_2_gram48_rightRows.map Grid.ofRows
private theorem box36653_2_gram48_right_eq : splitChild? row36653Orientation.signs box36653_2_gram48_run8 0 0 0 8 (118038431887946) true = box36653_2_gram48_right := by decide +kernel

private def box36653_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram48_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram49_run0 : Option (Grid 11) := box36653_2_gram49_run0Rows.map Grid.ofRows
private theorem box36653_2_gram49_run0_eq : (box36653_2_gram48_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram49_run0 := by decide +kernel

private theorem box36653_2_gram49_run : box36653_2_gram48_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram49_run0 :=
  box36653_2_gram49_run0_eq

private def box36653_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram49_run0 0 0 5 8 (-169684363381541) false).map Grid.toRows)
private def box36653_2_gram49_left : Option (Grid 11) := box36653_2_gram49_leftRows.map Grid.ofRows
private theorem box36653_2_gram49_left_eq : splitChild? row36653Orientation.signs box36653_2_gram49_run0 0 0 5 8 (-169684363381541) false = box36653_2_gram49_left := by decide +kernel

private def box36653_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram49_run0 0 0 5 8 (-169684363381541) true).map Grid.toRows)
private def box36653_2_gram49_right : Option (Grid 11) := box36653_2_gram49_rightRows.map Grid.ofRows
private theorem box36653_2_gram49_right_eq : splitChild? row36653Orientation.signs box36653_2_gram49_run0 0 0 5 8 (-169684363381541) true = box36653_2_gram49_right := by decide +kernel

private def box36653_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram49_left.bind (run row36653Orientation.signs 5 0xa054a083a36054a8a685))).map Grid.toRows)
private def box36653_2_gram50_run0 : Option (Grid 11) := box36653_2_gram50_run0Rows.map Grid.ofRows
private theorem box36653_2_gram50_run0_eq : (box36653_2_gram49_left.bind (run row36653Orientation.signs 5 0xa054a083a36054a8a685)) = box36653_2_gram50_run0 := by decide +kernel

private theorem box36653_2_gram50_run : box36653_2_gram49_left.bind (run row36653Orientation.signs 5 0xa054a083a36054a8a685) = box36653_2_gram50_run0 :=
  box36653_2_gram50_run0_eq

def box36653_2_gram50 : Tree 11 := .close 5 0xa054a083a36054a8a685
private theorem box36653_2_gram50_checked : box36653_2_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram50_run (by decide +kernel)

private def box36653_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram49_right.bind (run row36653Orientation.signs 3 0x50a880a5a085))).map Grid.toRows)
private def box36653_2_gram51_run0 : Option (Grid 11) := box36653_2_gram51_run0Rows.map Grid.ofRows
private theorem box36653_2_gram51_run0_eq : (box36653_2_gram49_right.bind (run row36653Orientation.signs 3 0x50a880a5a085)) = box36653_2_gram51_run0 := by decide +kernel

private theorem box36653_2_gram51_run : box36653_2_gram49_right.bind (run row36653Orientation.signs 3 0x50a880a5a085) = box36653_2_gram51_run0 :=
  box36653_2_gram51_run0_eq

def box36653_2_gram51 : Tree 11 := .close 3 0x50a880a5a085
private theorem box36653_2_gram51_checked : box36653_2_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram51_run (by decide +kernel)

def box36653_2_gram49 : Tree 11 := .split 1 0xa083 5 8 (-169684363381541) box36653_2_gram50 box36653_2_gram51
private theorem box36653_2_gram49_checked : box36653_2_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram49_run box36653_2_gram49_left_eq box36653_2_gram49_right_eq box36653_2_gram50_checked box36653_2_gram51_checked

private def box36653_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram48_right.bind (run row36653Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36653_2_gram52_run0 : Option (Grid 11) := box36653_2_gram52_run0Rows.map Grid.ofRows
private theorem box36653_2_gram52_run0_eq : (box36653_2_gram48_right.bind (run row36653Orientation.signs 1 0x8210)) = box36653_2_gram52_run0 := by decide +kernel

private theorem box36653_2_gram52_run : box36653_2_gram48_right.bind (run row36653Orientation.signs 1 0x8210) = box36653_2_gram52_run0 :=
  box36653_2_gram52_run0_eq

private def box36653_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram52_run0 0 0 5 8 (-169684363381541) false).map Grid.toRows)
private def box36653_2_gram52_left : Option (Grid 11) := box36653_2_gram52_leftRows.map Grid.ofRows
private theorem box36653_2_gram52_left_eq : splitChild? row36653Orientation.signs box36653_2_gram52_run0 0 0 5 8 (-169684363381541) false = box36653_2_gram52_left := by decide +kernel

private def box36653_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram52_run0 0 0 5 8 (-169684363381541) true).map Grid.toRows)
private def box36653_2_gram52_right : Option (Grid 11) := box36653_2_gram52_rightRows.map Grid.ofRows
private theorem box36653_2_gram52_right_eq : splitChild? row36653Orientation.signs box36653_2_gram52_run0 0 0 5 8 (-169684363381541) true = box36653_2_gram52_right := by decide +kernel

private def box36653_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram52_left.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a3424380421065a854a8428682a5a2854085))).map Grid.toRows)
private def box36653_2_gram53_run0 : Option (Grid 11) := box36653_2_gram53_run0Rows.map Grid.ofRows
private theorem box36653_2_gram53_run0_eq : (box36653_2_gram52_left.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a3424380421065a854a8428682a5a2854085)) = box36653_2_gram53_run0 := by decide +kernel

private def box36653_2_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram53_run0.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a342))).map Grid.toRows)
private def box36653_2_gram53_run8 : Option (Grid 11) := box36653_2_gram53_run8Rows.map Grid.ofRows
private theorem box36653_2_gram53_run8_eq : (box36653_2_gram53_run0.bind (run row36653Orientation.signs 8 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a342)) = box36653_2_gram53_run8 := by decide +kernel

private def box36653_2_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram53_run8.bind (run row36653Orientation.signs 6 0xa65365a063a0a3605360a650))).map Grid.toRows)
private def box36653_2_gram53_run16 : Option (Grid 11) := box36653_2_gram53_run16Rows.map Grid.ofRows
private theorem box36653_2_gram53_run16_eq : (box36653_2_gram53_run8.bind (run row36653Orientation.signs 6 0xa65365a063a0a3605360a650)) = box36653_2_gram53_run16 := by decide +kernel

private theorem box36653_2_gram53_run : box36653_2_gram52_left.bind (run row36653Orientation.signs 22 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a3424380421065a854a8428682a5a2854085) = box36653_2_gram53_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a3424380421065a854a8428682a5a2854085 box36653_2_gram53_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a342 box36653_2_gram53_run8_eq (box36653_2_gram53_run16_eq))

def box36653_2_gram53 : Tree 11 := .close 22 0xa65365a063a0a3605360a650a63053a8a386a685a054a0836052a3424380421065a854a8428682a5a2854085
private theorem box36653_2_gram53_checked : box36653_2_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram53_run (by decide +kernel)

private def box36653_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram52_right.bind (run row36653Orientation.signs 8 0xa8535380a3605360a650653053a8a386a685a083a3626052653053a8a386a685a285))).map Grid.toRows)
private def box36653_2_gram54_run0 : Option (Grid 11) := box36653_2_gram54_run0Rows.map Grid.ofRows
private theorem box36653_2_gram54_run0_eq : (box36653_2_gram52_right.bind (run row36653Orientation.signs 8 0xa8535380a3605360a650653053a8a386a685a083a3626052653053a8a386a685a285)) = box36653_2_gram54_run0 := by decide +kernel

private def box36653_2_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram54_run0.bind (run row36653Orientation.signs 8 0xa8535380a3605360a650653053a8a386a685))).map Grid.toRows)
private def box36653_2_gram54_run8 : Option (Grid 11) := box36653_2_gram54_run8Rows.map Grid.ofRows
private theorem box36653_2_gram54_run8_eq : (box36653_2_gram54_run0.bind (run row36653Orientation.signs 8 0xa8535380a3605360a650653053a8a386a685)) = box36653_2_gram54_run8 := by decide +kernel

private def box36653_2_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram54_run8.bind (run row36653Orientation.signs 1 0xa853))).map Grid.toRows)
private def box36653_2_gram54_run16 : Option (Grid 11) := box36653_2_gram54_run16Rows.map Grid.ofRows
private theorem box36653_2_gram54_run16_eq : (box36653_2_gram54_run8.bind (run row36653Orientation.signs 1 0xa853)) = box36653_2_gram54_run16 := by decide +kernel

private theorem box36653_2_gram54_run : box36653_2_gram52_right.bind (run row36653Orientation.signs 17 0xa8535380a3605360a650653053a8a386a685a083a3626052653053a8a386a685a285) = box36653_2_gram54_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa8535380a3605360a650653053a8a386a685a083a3626052653053a8a386a685a285 box36653_2_gram54_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa8535380a3605360a650653053a8a386a685 box36653_2_gram54_run8_eq (box36653_2_gram54_run16_eq))

def box36653_2_gram54 : Tree 11 := .close 17 0xa8535380a3605360a650653053a8a386a685a083a3626052653053a8a386a685a285
private theorem box36653_2_gram54_checked : box36653_2_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram52_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram54_run (by decide +kernel)

def box36653_2_gram52 : Tree 11 := .split 1 0x8210 5 8 (-169684363381541) box36653_2_gram53 box36653_2_gram54
private theorem box36653_2_gram52_checked : box36653_2_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram52_run box36653_2_gram52_left_eq box36653_2_gram52_right_eq box36653_2_gram53_checked box36653_2_gram54_checked

def box36653_2_gram48 : Tree 11 := .split 10 0xa054a052a2853260531082106052318081502150 0 8 (118038431887946) box36653_2_gram49 box36653_2_gram52
private theorem box36653_2_gram48_checked : box36653_2_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram48_run box36653_2_gram48_left_eq box36653_2_gram48_right_eq box36653_2_gram49_checked box36653_2_gram52_checked

def box36653_2_gram44 : Tree 11 := .split 2 0x65a854a8 0 5 (66392500394353) box36653_2_gram45 box36653_2_gram48
private theorem box36653_2_gram44_checked : box36653_2_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram43_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram44_run box36653_2_gram44_left_eq box36653_2_gram44_right_eq box36653_2_gram45_checked box36653_2_gram48_checked

private def box36653_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram43_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram55_run0 : Option (Grid 11) := box36653_2_gram55_run0Rows.map Grid.ofRows
private theorem box36653_2_gram55_run0_eq : (box36653_2_gram43_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram55_run0 := by decide +kernel

private theorem box36653_2_gram55_run : box36653_2_gram43_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_2_gram55_run0 :=
  box36653_2_gram55_run0_eq

private def box36653_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram55_run0 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram55_left : Option (Grid 11) := box36653_2_gram55_leftRows.map Grid.ofRows
private theorem box36653_2_gram55_left_eq : splitChild? row36653Orientation.signs box36653_2_gram55_run0 0 0 0 5 (66392500394353) false = box36653_2_gram55_left := by decide +kernel

private def box36653_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram55_run0 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram55_right : Option (Grid 11) := box36653_2_gram55_rightRows.map Grid.ofRows
private theorem box36653_2_gram55_right_eq : splitChild? row36653Orientation.signs box36653_2_gram55_run0 0 0 0 5 (66392500394353) true = box36653_2_gram55_right := by decide +kernel

private theorem box36653_2_gram56_run : box36653_2_gram55_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram55_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram55_left

private def box36653_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram55_left 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram56_left : Option (Grid 11) := box36653_2_gram56_leftRows.map Grid.ofRows
private theorem box36653_2_gram56_left_eq : splitChild? row36653Orientation.signs box36653_2_gram55_left 0 0 0 8 (118038431887946) false = box36653_2_gram56_left := by decide +kernel

private def box36653_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram55_left 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram56_right : Option (Grid 11) := box36653_2_gram56_rightRows.map Grid.ofRows
private theorem box36653_2_gram56_right_eq : splitChild? row36653Orientation.signs box36653_2_gram55_left 0 0 0 8 (118038431887946) true = box36653_2_gram56_right := by decide +kernel

private def box36653_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram56_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_2_gram57_run0 : Option (Grid 11) := box36653_2_gram57_run0Rows.map Grid.ofRows
private theorem box36653_2_gram57_run0_eq : (box36653_2_gram56_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_2_gram57_run0 := by decide +kernel

private theorem box36653_2_gram57_run : box36653_2_gram56_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_2_gram57_run0 :=
  box36653_2_gram57_run0_eq

def box36653_2_gram57 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_2_gram57_checked : box36653_2_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram57_run (by decide +kernel)

private def box36653_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram56_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_2_gram58_run0 : Option (Grid 11) := box36653_2_gram58_run0Rows.map Grid.ofRows
private theorem box36653_2_gram58_run0_eq : (box36653_2_gram56_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_2_gram58_run0 := by decide +kernel

private theorem box36653_2_gram58_run : box36653_2_gram56_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_2_gram58_run0 :=
  box36653_2_gram58_run0_eq

def box36653_2_gram58 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_2_gram58_checked : box36653_2_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram58_run (by decide +kernel)

def box36653_2_gram56 : Tree 11 := .split 0 0x0 0 8 (118038431887946) box36653_2_gram57 box36653_2_gram58
private theorem box36653_2_gram56_checked : box36653_2_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram56_run box36653_2_gram56_left_eq box36653_2_gram56_right_eq box36653_2_gram57_checked box36653_2_gram58_checked

private theorem box36653_2_gram59_run : box36653_2_gram55_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram55_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram55_right

private def box36653_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram55_right 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram59_left : Option (Grid 11) := box36653_2_gram59_leftRows.map Grid.ofRows
private theorem box36653_2_gram59_left_eq : splitChild? row36653Orientation.signs box36653_2_gram55_right 0 0 0 8 (118038431887946) false = box36653_2_gram59_left := by decide +kernel

private def box36653_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram55_right 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram59_right : Option (Grid 11) := box36653_2_gram59_rightRows.map Grid.ofRows
private theorem box36653_2_gram59_right_eq : splitChild? row36653Orientation.signs box36653_2_gram55_right 0 0 0 8 (118038431887946) true = box36653_2_gram59_right := by decide +kernel

private def box36653_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram59_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_2_gram60_run0 : Option (Grid 11) := box36653_2_gram60_run0Rows.map Grid.ofRows
private theorem box36653_2_gram60_run0_eq : (box36653_2_gram59_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_2_gram60_run0 := by decide +kernel

private theorem box36653_2_gram60_run : box36653_2_gram59_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_2_gram60_run0 :=
  box36653_2_gram60_run0_eq

private def box36653_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram60_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram60_left : Option (Grid 11) := box36653_2_gram60_leftRows.map Grid.ofRows
private theorem box36653_2_gram60_left_eq : splitChild? row36653Orientation.signs box36653_2_gram60_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram60_left := by decide +kernel

private def box36653_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram60_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram60_right : Option (Grid 11) := box36653_2_gram60_rightRows.map Grid.ofRows
private theorem box36653_2_gram60_right_eq : splitChild? row36653Orientation.signs box36653_2_gram60_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram60_right := by decide +kernel

private def box36653_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram60_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_2_gram61_run0 : Option (Grid 11) := box36653_2_gram61_run0Rows.map Grid.ofRows
private theorem box36653_2_gram61_run0_eq : (box36653_2_gram60_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_2_gram61_run0 := by decide +kernel

private theorem box36653_2_gram61_run : box36653_2_gram60_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_2_gram61_run0 :=
  box36653_2_gram61_run0_eq

def box36653_2_gram61 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_2_gram61_checked : box36653_2_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram61_run (by decide +kernel)

private def box36653_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram60_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_2_gram62_run0 : Option (Grid 11) := box36653_2_gram62_run0Rows.map Grid.ofRows
private theorem box36653_2_gram62_run0_eq : (box36653_2_gram60_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_2_gram62_run0 := by decide +kernel

private theorem box36653_2_gram62_run : box36653_2_gram60_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_2_gram62_run0 :=
  box36653_2_gram62_run0_eq

def box36653_2_gram62 : Tree 11 := .close 2 0x80535380
private theorem box36653_2_gram62_checked : box36653_2_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram62_run (by decide +kernel)

def box36653_2_gram60 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-118038431887948) box36653_2_gram61 box36653_2_gram62
private theorem box36653_2_gram60_checked : box36653_2_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram60_run box36653_2_gram60_left_eq box36653_2_gram60_right_eq box36653_2_gram61_checked box36653_2_gram62_checked

private def box36653_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram59_right.bind (run row36653Orientation.signs 6 0xa052a2855310821031808150))).map Grid.toRows)
private def box36653_2_gram63_run0 : Option (Grid 11) := box36653_2_gram63_run0Rows.map Grid.ofRows
private theorem box36653_2_gram63_run0_eq : (box36653_2_gram59_right.bind (run row36653Orientation.signs 6 0xa052a2855310821031808150)) = box36653_2_gram63_run0 := by decide +kernel

private theorem box36653_2_gram63_run : box36653_2_gram59_right.bind (run row36653Orientation.signs 6 0xa052a2855310821031808150) = box36653_2_gram63_run0 :=
  box36653_2_gram63_run0_eq

private def box36653_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram63_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram63_left : Option (Grid 11) := box36653_2_gram63_leftRows.map Grid.ofRows
private theorem box36653_2_gram63_left_eq : splitChild? row36653Orientation.signs box36653_2_gram63_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram63_left := by decide +kernel

private def box36653_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram63_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram63_right : Option (Grid 11) := box36653_2_gram63_rightRows.map Grid.ofRows
private theorem box36653_2_gram63_right_eq : splitChild? row36653Orientation.signs box36653_2_gram63_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram63_right := by decide +kernel

private def box36653_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram63_left.bind (run row36653Orientation.signs 8 0x30a5a385a0855083a0525380531053a8a28531808150))).map Grid.toRows)
private def box36653_2_gram64_run0 : Option (Grid 11) := box36653_2_gram64_run0Rows.map Grid.ofRows
private theorem box36653_2_gram64_run0_eq : (box36653_2_gram63_left.bind (run row36653Orientation.signs 8 0x30a5a385a0855083a0525380531053a8a28531808150)) = box36653_2_gram64_run0 := by decide +kernel

private def box36653_2_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram64_run0.bind (run row36653Orientation.signs 3 0x30a5a385a085))).map Grid.toRows)
private def box36653_2_gram64_run8 : Option (Grid 11) := box36653_2_gram64_run8Rows.map Grid.ofRows
private theorem box36653_2_gram64_run8_eq : (box36653_2_gram64_run0.bind (run row36653Orientation.signs 3 0x30a5a385a085)) = box36653_2_gram64_run8 := by decide +kernel

private theorem box36653_2_gram64_run : box36653_2_gram63_left.bind (run row36653Orientation.signs 11 0x30a5a385a0855083a0525380531053a8a28531808150) = box36653_2_gram64_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x30a5a385a0855083a0525380531053a8a28531808150 box36653_2_gram64_run0_eq (box36653_2_gram64_run8_eq)

def box36653_2_gram64 : Tree 11 := .close 11 0x30a5a385a0855083a0525380531053a8a28531808150
private theorem box36653_2_gram64_checked : box36653_2_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram64_run (by decide +kernel)

private def box36653_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram63_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380))).map Grid.toRows)
private def box36653_2_gram65_run0 : Option (Grid 11) := box36653_2_gram65_run0Rows.map Grid.ofRows
private theorem box36653_2_gram65_run0_eq : (box36653_2_gram63_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380)) = box36653_2_gram65_run0 := by decide +kernel

private theorem box36653_2_gram65_run : box36653_2_gram63_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380) = box36653_2_gram65_run0 :=
  box36653_2_gram65_run0_eq

def box36653_2_gram65 : Tree 11 := .close 5 0x30a5a385a08550835380
private theorem box36653_2_gram65_checked : box36653_2_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram65_run (by decide +kernel)

def box36653_2_gram63 : Tree 11 := .split 6 0xa052a2855310821031808150 5 8 (-118038431887948) box36653_2_gram64 box36653_2_gram65
private theorem box36653_2_gram63_checked : box36653_2_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram63_run box36653_2_gram63_left_eq box36653_2_gram63_right_eq box36653_2_gram64_checked box36653_2_gram65_checked

def box36653_2_gram59 : Tree 11 := .split 0 0x0 0 8 (118038431887946) box36653_2_gram60 box36653_2_gram63
private theorem box36653_2_gram59_checked : box36653_2_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram55_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram59_run box36653_2_gram59_left_eq box36653_2_gram59_right_eq box36653_2_gram60_checked box36653_2_gram63_checked

def box36653_2_gram55 : Tree 11 := .split 1 0x53a8 0 5 (66392500394353) box36653_2_gram56 box36653_2_gram59
private theorem box36653_2_gram55_checked : box36653_2_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram55_run box36653_2_gram55_left_eq box36653_2_gram55_right_eq box36653_2_gram56_checked box36653_2_gram59_checked

def box36653_2_gram43 : Tree 11 := .split 0 0x0 5 8 (-143861397634744) box36653_2_gram44 box36653_2_gram55
private theorem box36653_2_gram43_checked : box36653_2_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram39_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram43_run box36653_2_gram43_left_eq box36653_2_gram43_right_eq box36653_2_gram44_checked box36653_2_gram55_checked

def box36653_2_gram39 : Tree 11 := .split 1 0xa083 0 5 (40569534647557) box36653_2_gram40 box36653_2_gram43
private theorem box36653_2_gram39_checked : box36653_2_gram39.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram39_run box36653_2_gram39_left_eq box36653_2_gram39_right_eq box36653_2_gram40_checked box36653_2_gram43_checked

private def box36653_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram38_right.bind (run row36653Orientation.signs 6 0x408343804210608340838130))).map Grid.toRows)
private def box36653_2_gram66_run0 : Option (Grid 11) := box36653_2_gram66_run0Rows.map Grid.ofRows
private theorem box36653_2_gram66_run0_eq : (box36653_2_gram38_right.bind (run row36653Orientation.signs 6 0x408343804210608340838130)) = box36653_2_gram66_run0 := by decide +kernel

private theorem box36653_2_gram66_run : box36653_2_gram38_right.bind (run row36653Orientation.signs 6 0x408343804210608340838130) = box36653_2_gram66_run0 :=
  box36653_2_gram66_run0_eq

private def box36653_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram66_run0 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram66_left : Option (Grid 11) := box36653_2_gram66_leftRows.map Grid.ofRows
private theorem box36653_2_gram66_left_eq : splitChild? row36653Orientation.signs box36653_2_gram66_run0 0 0 0 5 (40569534647557) false = box36653_2_gram66_left := by decide +kernel

private def box36653_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram66_run0 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram66_right : Option (Grid 11) := box36653_2_gram66_rightRows.map Grid.ofRows
private theorem box36653_2_gram66_right_eq : splitChild? row36653Orientation.signs box36653_2_gram66_run0 0 0 0 5 (40569534647557) true = box36653_2_gram66_right := by decide +kernel

private def box36653_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram66_left.bind (run row36653Orientation.signs 8 0x3210502131602150615242515021215050212150502153602150531050212150652031203210502131802150))).map Grid.toRows)
private def box36653_2_gram67_run0 : Option (Grid 11) := box36653_2_gram67_run0Rows.map Grid.ofRows
private theorem box36653_2_gram67_run0_eq : (box36653_2_gram66_left.bind (run row36653Orientation.signs 8 0x3210502131602150615242515021215050212150502153602150531050212150652031203210502131802150)) = box36653_2_gram67_run0 := by decide +kernel

private def box36653_2_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram67_run0.bind (run row36653Orientation.signs 8 0x32105021316021506152425150212150502121505021536021505310))).map Grid.toRows)
private def box36653_2_gram67_run8 : Option (Grid 11) := box36653_2_gram67_run8Rows.map Grid.ofRows
private theorem box36653_2_gram67_run8_eq : (box36653_2_gram67_run0.bind (run row36653Orientation.signs 8 0x32105021316021506152425150212150502121505021536021505310)) = box36653_2_gram67_run8 := by decide +kernel

private def box36653_2_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram67_run8.bind (run row36653Orientation.signs 6 0x321050213160215061524251))).map Grid.toRows)
private def box36653_2_gram67_run16 : Option (Grid 11) := box36653_2_gram67_run16Rows.map Grid.ofRows
private theorem box36653_2_gram67_run16_eq : (box36653_2_gram67_run8.bind (run row36653Orientation.signs 6 0x321050213160215061524251)) = box36653_2_gram67_run16 := by decide +kernel

private theorem box36653_2_gram67_run : box36653_2_gram66_left.bind (run row36653Orientation.signs 22 0x3210502131602150615242515021215050212150502153602150531050212150652031203210502131802150) = box36653_2_gram67_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x3210502131602150615242515021215050212150502153602150531050212150652031203210502131802150 box36653_2_gram67_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x32105021316021506152425150212150502121505021536021505310 box36653_2_gram67_run8_eq (box36653_2_gram67_run16_eq))

private def box36653_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram67_run16 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram67_left : Option (Grid 11) := box36653_2_gram67_leftRows.map Grid.ofRows
private theorem box36653_2_gram67_left_eq : splitChild? row36653Orientation.signs box36653_2_gram67_run16 0 0 5 8 (-143861397634744) false = box36653_2_gram67_left := by decide +kernel

private def box36653_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram67_run16 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram67_right : Option (Grid 11) := box36653_2_gram67_rightRows.map Grid.ofRows
private theorem box36653_2_gram67_right_eq : splitChild? row36653Orientation.signs box36653_2_gram67_run16 0 0 5 8 (-143861397634744) true = box36653_2_gram67_right := by decide +kernel

private def box36653_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram67_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15461526052653065a854a853a8))).map Grid.toRows)
private def box36653_2_gram68_run0 : Option (Grid 11) := box36653_2_gram68_run0Rows.map Grid.ofRows
private theorem box36653_2_gram68_run0_eq : (box36653_2_gram67_left.bind (run row36653Orientation.signs 8 0x53a8a36153603160a685a15461526052653065a854a853a8)) = box36653_2_gram68_run0 := by decide +kernel

private def box36653_2_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram68_run0.bind (run row36653Orientation.signs 4 0x53a8a36153603160))).map Grid.toRows)
private def box36653_2_gram68_run8 : Option (Grid 11) := box36653_2_gram68_run8Rows.map Grid.ofRows
private theorem box36653_2_gram68_run8_eq : (box36653_2_gram68_run0.bind (run row36653Orientation.signs 4 0x53a8a36153603160)) = box36653_2_gram68_run8 := by decide +kernel

private theorem box36653_2_gram68_run : box36653_2_gram67_left.bind (run row36653Orientation.signs 12 0x53a8a36153603160a685a15461526052653065a854a853a8) = box36653_2_gram68_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a36153603160a685a15461526052653065a854a853a8 box36653_2_gram68_run0_eq (box36653_2_gram68_run8_eq)

def box36653_2_gram68 : Tree 11 := .close 12 0x53a8a36153603160a685a15461526052653065a854a853a8
private theorem box36653_2_gram68_checked : box36653_2_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram68_run (by decide +kernel)

private def box36653_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram67_right.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a052a3425380853053a8a28553808250))).map Grid.toRows)
private def box36653_2_gram69_run0 : Option (Grid 11) := box36653_2_gram69_run0Rows.map Grid.ofRows
private theorem box36653_2_gram69_run0_eq : (box36653_2_gram67_right.bind (run row36653Orientation.signs 8 0x80a5a085a08350838053a052a3425380853053a8a28553808250)) = box36653_2_gram69_run0 := by decide +kernel

private def box36653_2_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram69_run0.bind (run row36653Orientation.signs 5 0x80a5a085a08350838053))).map Grid.toRows)
private def box36653_2_gram69_run8 : Option (Grid 11) := box36653_2_gram69_run8Rows.map Grid.ofRows
private theorem box36653_2_gram69_run8_eq : (box36653_2_gram69_run0.bind (run row36653Orientation.signs 5 0x80a5a085a08350838053)) = box36653_2_gram69_run8 := by decide +kernel

private theorem box36653_2_gram69_run : box36653_2_gram67_right.bind (run row36653Orientation.signs 13 0x80a5a085a08350838053a052a3425380853053a8a28553808250) = box36653_2_gram69_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a085a08350838053a052a3425380853053a8a28553808250 box36653_2_gram69_run0_eq (box36653_2_gram69_run8_eq)

def box36653_2_gram69 : Tree 11 := .close 13 0x80a5a085a08350838053a052a3425380853053a8a28553808250
private theorem box36653_2_gram69_checked : box36653_2_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram69_run (by decide +kernel)

def box36653_2_gram67 : Tree 11 := .split 22 0x3210502131602150615242515021215050212150502153602150531050212150652031203210502131802150 5 8 (-143861397634744) box36653_2_gram68 box36653_2_gram69
private theorem box36653_2_gram67_checked : box36653_2_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram67_run box36653_2_gram67_left_eq box36653_2_gram67_right_eq box36653_2_gram68_checked box36653_2_gram69_checked

private theorem box36653_2_gram70_run : box36653_2_gram66_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram66_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram66_right

private def box36653_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram66_right 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram70_left : Option (Grid 11) := box36653_2_gram70_leftRows.map Grid.ofRows
private theorem box36653_2_gram70_left_eq : splitChild? row36653Orientation.signs box36653_2_gram66_right 0 0 5 8 (-143861397634744) false = box36653_2_gram70_left := by decide +kernel

private def box36653_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram66_right 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram70_right : Option (Grid 11) := box36653_2_gram70_rightRows.map Grid.ofRows
private theorem box36653_2_gram70_right_eq : splitChild? row36653Orientation.signs box36653_2_gram66_right 0 0 5 8 (-143861397634744) true = box36653_2_gram70_right := by decide +kernel

private def box36653_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram70_left.bind (run row36653Orientation.signs 4 0x615265a854a882a5))).map Grid.toRows)
private def box36653_2_gram71_run0 : Option (Grid 11) := box36653_2_gram71_run0Rows.map Grid.ofRows
private theorem box36653_2_gram71_run0_eq : (box36653_2_gram70_left.bind (run row36653Orientation.signs 4 0x615265a854a882a5)) = box36653_2_gram71_run0 := by decide +kernel

private theorem box36653_2_gram71_run : box36653_2_gram70_left.bind (run row36653Orientation.signs 4 0x615265a854a882a5) = box36653_2_gram71_run0 :=
  box36653_2_gram71_run0_eq

private def box36653_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram71_run0 0 0 0 8 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram71_left : Option (Grid 11) := box36653_2_gram71_leftRows.map Grid.ofRows
private theorem box36653_2_gram71_left_eq : splitChild? row36653Orientation.signs box36653_2_gram71_run0 0 0 0 8 (169684363381540) false = box36653_2_gram71_left := by decide +kernel

private def box36653_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram71_run0 0 0 0 8 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram71_right : Option (Grid 11) := box36653_2_gram71_rightRows.map Grid.ofRows
private theorem box36653_2_gram71_right_eq : splitChild? row36653Orientation.signs box36653_2_gram71_run0 0 0 0 8 (169684363381540) true = box36653_2_gram71_right := by decide +kernel

private def box36653_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram71_left.bind (run row36653Orientation.signs 8 0x61846483a05253104210a2854380318081508210))).map Grid.toRows)
private def box36653_2_gram72_run0 : Option (Grid 11) := box36653_2_gram72_run0Rows.map Grid.ofRows
private theorem box36653_2_gram72_run0_eq : (box36653_2_gram71_left.bind (run row36653Orientation.signs 8 0x61846483a05253104210a2854380318081508210)) = box36653_2_gram72_run0 := by decide +kernel

private def box36653_2_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram72_run0.bind (run row36653Orientation.signs 2 0x61846483))).map Grid.toRows)
private def box36653_2_gram72_run8 : Option (Grid 11) := box36653_2_gram72_run8Rows.map Grid.ofRows
private theorem box36653_2_gram72_run8_eq : (box36653_2_gram72_run0.bind (run row36653Orientation.signs 2 0x61846483)) = box36653_2_gram72_run8 := by decide +kernel

private theorem box36653_2_gram72_run : box36653_2_gram71_left.bind (run row36653Orientation.signs 10 0x61846483a05253104210a2854380318081508210) = box36653_2_gram72_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x61846483a05253104210a2854380318081508210 box36653_2_gram72_run0_eq (box36653_2_gram72_run8_eq)

private def box36653_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram72_run8 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram72_left : Option (Grid 11) := box36653_2_gram72_leftRows.map Grid.ofRows
private theorem box36653_2_gram72_left_eq : splitChild? row36653Orientation.signs box36653_2_gram72_run8 0 0 0 5 (66392500394353) false = box36653_2_gram72_left := by decide +kernel

private def box36653_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram72_run8 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram72_right : Option (Grid 11) := box36653_2_gram72_rightRows.map Grid.ofRows
private theorem box36653_2_gram72_right_eq : splitChild? row36653Orientation.signs box36653_2_gram72_run8 0 0 0 5 (66392500394353) true = box36653_2_gram72_right := by decide +kernel

private def box36653_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram72_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a342321042866431318081502150))).map Grid.toRows)
private def box36653_2_gram73_run0 : Option (Grid 11) := box36653_2_gram73_run0Rows.map Grid.ofRows
private theorem box36653_2_gram73_run0_eq : (box36653_2_gram72_left.bind (run row36653Orientation.signs 8 0xa450541040a5a083a342321042866431318081502150)) = box36653_2_gram73_run0 := by decide +kernel

private def box36653_2_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram73_run0.bind (run row36653Orientation.signs 3 0xa450541040a5))).map Grid.toRows)
private def box36653_2_gram73_run8 : Option (Grid 11) := box36653_2_gram73_run8Rows.map Grid.ofRows
private theorem box36653_2_gram73_run8_eq : (box36653_2_gram73_run0.bind (run row36653Orientation.signs 3 0xa450541040a5)) = box36653_2_gram73_run8 := by decide +kernel

private theorem box36653_2_gram73_run : box36653_2_gram72_left.bind (run row36653Orientation.signs 11 0xa450541040a5a083a342321042866431318081502150) = box36653_2_gram73_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa450541040a5a083a342321042866431318081502150 box36653_2_gram73_run0_eq (box36653_2_gram73_run8_eq)

def box36653_2_gram73 : Tree 11 := .close 11 0xa450541040a5a083a342321042866431318081502150
private theorem box36653_2_gram73_checked : box36653_2_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram73_run (by decide +kernel)

private def box36653_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram72_right.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150))).map Grid.toRows)
private def box36653_2_gram74_run0 : Option (Grid 11) := box36653_2_gram74_run0Rows.map Grid.ofRows
private theorem box36653_2_gram74_run0_eq : (box36653_2_gram72_right.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150)) = box36653_2_gram74_run0 := by decide +kernel

private def box36653_2_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram74_run0.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a3424380536032604210))).map Grid.toRows)
private def box36653_2_gram74_run8 : Option (Grid 11) := box36653_2_gram74_run8Rows.map Grid.ofRows
private theorem box36653_2_gram74_run8_eq : (box36653_2_gram74_run0.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a840a5a685a083a3424380536032604210)) = box36653_2_gram74_run8 := by decide +kernel

private def box36653_2_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram74_run8.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a8))).map Grid.toRows)
private def box36653_2_gram74_run16 : Option (Grid 11) := box36653_2_gram74_run16Rows.map Grid.ofRows
private theorem box36653_2_gram74_run16_eq : (box36653_2_gram74_run8.bind (run row36653Orientation.signs 8 0x543043a5438553a454314380a360315053a8)) = box36653_2_gram74_run16 := by decide +kernel

private def box36653_2_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram74_run16.bind (run row36653Orientation.signs 1 0x5430))).map Grid.toRows)
private def box36653_2_gram74_run24 : Option (Grid 11) := box36653_2_gram74_run24Rows.map Grid.ofRows
private theorem box36653_2_gram74_run24_eq : (box36653_2_gram74_run16.bind (run row36653Orientation.signs 1 0x5430)) = box36653_2_gram74_run24 := by decide +kernel

private theorem box36653_2_gram74_run : box36653_2_gram72_right.bind (run row36653Orientation.signs 25 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150) = box36653_2_gram74_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150 box36653_2_gram74_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x543043a5438553a454314380a360315053a840a5a685a083a3424380536032604210 box36653_2_gram74_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x543043a5438553a454314380a360315053a8 box36653_2_gram74_run16_eq (box36653_2_gram74_run24_eq)))

def box36653_2_gram74 : Tree 11 := .close 25 0x543043a5438553a454314380a360315053a840a5a685a083a342438053603260421042864085605264316580318081502150
private theorem box36653_2_gram74_checked : box36653_2_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram74_run (by decide +kernel)

def box36653_2_gram72 : Tree 11 := .split 10 0x61846483a05253104210a2854380318081508210 0 5 (66392500394353) box36653_2_gram73 box36653_2_gram74
private theorem box36653_2_gram72_checked : box36653_2_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram72_run box36653_2_gram72_left_eq box36653_2_gram72_right_eq box36653_2_gram73_checked box36653_2_gram74_checked

private def box36653_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram71_right.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a2854085618464836083658043803180815081308210))).map Grid.toRows)
private def box36653_2_gram75_run0 : Option (Grid 11) := box36653_2_gram75_run0Rows.map Grid.ofRows
private theorem box36653_2_gram75_run0_eq : (box36653_2_gram71_right.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a2854085618464836083658043803180815081308210)) = box36653_2_gram75_run0 := by decide +kernel

private def box36653_2_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram75_run0.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a28540856184))).map Grid.toRows)
private def box36653_2_gram75_run8 : Option (Grid 11) := box36653_2_gram75_run8Rows.map Grid.ofRows
private theorem box36653_2_gram75_run8_eq : (box36653_2_gram75_run0.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a28540856184)) = box36653_2_gram75_run8 := by decide +kernel

private def box36653_2_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram75_run8.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a860a86184a083a052a342643143805360))).map Grid.toRows)
private def box36653_2_gram75_run16 : Option (Grid 11) := box36653_2_gram75_run16Rows.map Grid.ofRows
private theorem box36653_2_gram75_run16_eq : (box36653_2_gram75_run8.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a860a86184a083a052a342643143805360)) = box36653_2_gram75_run16 := by decide +kernel

private def box36653_2_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram75_run16.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a8))).map Grid.toRows)
private def box36653_2_gram75_run24 : Option (Grid 11) := box36653_2_gram75_run24Rows.map Grid.ofRows
private theorem box36653_2_gram75_run24_eq : (box36653_2_gram75_run16.bind (run row36653Orientation.signs 8 0x543053a843a5438553a4a3545431316053a8)) = box36653_2_gram75_run24 := by decide +kernel

private def box36653_2_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram75_run24.bind (run row36653Orientation.signs 1 0x5430))).map Grid.toRows)
private def box36653_2_gram75_run32 : Option (Grid 11) := box36653_2_gram75_run32Rows.map Grid.ofRows
private theorem box36653_2_gram75_run32_eq : (box36653_2_gram75_run24.bind (run row36653Orientation.signs 1 0x5430)) = box36653_2_gram75_run32 := by decide +kernel

private theorem box36653_2_gram75_run : box36653_2_gram71_right.bind (run row36653Orientation.signs 33 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a2854085618464836083658043803180815081308210) = box36653_2_gram75_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a2854085618464836083658043803180815081308210 box36653_2_gram75_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a28540856184 box36653_2_gram75_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x543053a843a5438553a4a3545431316053a860a86184a083a052a342643143805360 box36653_2_gram75_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x543053a843a5438553a4a3545431316053a8 box36653_2_gram75_run24_eq (box36653_2_gram75_run32_eq))))

def box36653_2_gram75 : Tree 11 := .close 33 0x543053a843a5438553a4a3545431316053a860a86184a083a052a3426431438053603260531042104286a685a2854085618464836083658043803180815081308210
private theorem box36653_2_gram75_checked : box36653_2_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram71_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram75_run (by decide +kernel)

def box36653_2_gram71 : Tree 11 := .split 4 0x615265a854a882a5 0 8 (169684363381540) box36653_2_gram72 box36653_2_gram75
private theorem box36653_2_gram71_checked : box36653_2_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram70_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram71_run box36653_2_gram71_left_eq box36653_2_gram71_right_eq box36653_2_gram72_checked box36653_2_gram75_checked

private theorem box36653_2_gram76_run : box36653_2_gram70_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram70_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram70_right

private def box36653_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram70_right 0 0 0 8 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram76_left : Option (Grid 11) := box36653_2_gram76_leftRows.map Grid.ofRows
private theorem box36653_2_gram76_left_eq : splitChild? row36653Orientation.signs box36653_2_gram70_right 0 0 0 8 (169684363381540) false = box36653_2_gram76_left := by decide +kernel

private def box36653_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram70_right 0 0 0 8 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram76_right : Option (Grid 11) := box36653_2_gram76_rightRows.map Grid.ofRows
private theorem box36653_2_gram76_right_eq : splitChild? row36653Orientation.signs box36653_2_gram70_right 0 0 0 8 (169684363381540) true = box36653_2_gram76_right := by decide +kernel

private def box36653_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram76_left.bind (run row36653Orientation.signs 7 0xa08353a8a3844380531040833180))).map Grid.toRows)
private def box36653_2_gram77_run0 : Option (Grid 11) := box36653_2_gram77_run0Rows.map Grid.ofRows
private theorem box36653_2_gram77_run0_eq : (box36653_2_gram76_left.bind (run row36653Orientation.signs 7 0xa08353a8a3844380531040833180)) = box36653_2_gram77_run0 := by decide +kernel

private theorem box36653_2_gram77_run : box36653_2_gram76_left.bind (run row36653Orientation.signs 7 0xa08353a8a3844380531040833180) = box36653_2_gram77_run0 :=
  box36653_2_gram77_run0_eq

private def box36653_2_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram77_run0 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram77_left : Option (Grid 11) := box36653_2_gram77_leftRows.map Grid.ofRows
private theorem box36653_2_gram77_left_eq : splitChild? row36653Orientation.signs box36653_2_gram77_run0 0 0 0 5 (66392500394353) false = box36653_2_gram77_left := by decide +kernel

private def box36653_2_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram77_run0 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram77_right : Option (Grid 11) := box36653_2_gram77_rightRows.map Grid.ofRows
private theorem box36653_2_gram77_right_eq : splitChild? row36653Orientation.signs box36653_2_gram77_run0 0 0 0 5 (66392500394353) true = box36653_2_gram77_right := by decide +kernel

private def box36653_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram77_left.bind (run row36653Orientation.signs 4 0x5083538053605310))).map Grid.toRows)
private def box36653_2_gram78_run0 : Option (Grid 11) := box36653_2_gram78_run0Rows.map Grid.ofRows
private theorem box36653_2_gram78_run0_eq : (box36653_2_gram77_left.bind (run row36653Orientation.signs 4 0x5083538053605310)) = box36653_2_gram78_run0 := by decide +kernel

private theorem box36653_2_gram78_run : box36653_2_gram77_left.bind (run row36653Orientation.signs 4 0x5083538053605310) = box36653_2_gram78_run0 :=
  box36653_2_gram78_run0_eq

def box36653_2_gram78 : Tree 11 := .close 4 0x5083538053605310
private theorem box36653_2_gram78_checked : box36653_2_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram77_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram78_run (by decide +kernel)

private def box36653_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram77_right.bind (run row36653Orientation.signs 4 0xa052821021505410))).map Grid.toRows)
private def box36653_2_gram79_run0 : Option (Grid 11) := box36653_2_gram79_run0Rows.map Grid.ofRows
private theorem box36653_2_gram79_run0_eq : (box36653_2_gram77_right.bind (run row36653Orientation.signs 4 0xa052821021505410)) = box36653_2_gram79_run0 := by decide +kernel

private theorem box36653_2_gram79_run : box36653_2_gram77_right.bind (run row36653Orientation.signs 4 0xa052821021505410) = box36653_2_gram79_run0 :=
  box36653_2_gram79_run0_eq

private def box36653_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram79_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram79_left : Option (Grid 11) := box36653_2_gram79_leftRows.map Grid.ofRows
private theorem box36653_2_gram79_left_eq : splitChild? row36653Orientation.signs box36653_2_gram79_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram79_left := by decide +kernel

private def box36653_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram79_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram79_right : Option (Grid 11) := box36653_2_gram79_rightRows.map Grid.ofRows
private theorem box36653_2_gram79_right_eq : splitChild? row36653Orientation.signs box36653_2_gram79_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram79_right := by decide +kernel

private def box36653_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram79_left.bind (run row36653Orientation.signs 8 0x83a5a385a354543131505380536053a860a8a685658231808150))).map Grid.toRows)
private def box36653_2_gram80_run0 : Option (Grid 11) := box36653_2_gram80_run0Rows.map Grid.ofRows
private theorem box36653_2_gram80_run0_eq : (box36653_2_gram79_left.bind (run row36653Orientation.signs 8 0x83a5a385a354543131505380536053a860a8a685658231808150)) = box36653_2_gram80_run0 := by decide +kernel

private def box36653_2_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram80_run0.bind (run row36653Orientation.signs 5 0x83a5a385a35454313150))).map Grid.toRows)
private def box36653_2_gram80_run8 : Option (Grid 11) := box36653_2_gram80_run8Rows.map Grid.ofRows
private theorem box36653_2_gram80_run8_eq : (box36653_2_gram80_run0.bind (run row36653Orientation.signs 5 0x83a5a385a35454313150)) = box36653_2_gram80_run8 := by decide +kernel

private theorem box36653_2_gram80_run : box36653_2_gram79_left.bind (run row36653Orientation.signs 13 0x83a5a385a354543131505380536053a860a8a685658231808150) = box36653_2_gram80_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x83a5a385a354543131505380536053a860a8a685658231808150 box36653_2_gram80_run0_eq (box36653_2_gram80_run8_eq)

def box36653_2_gram80 : Tree 11 := .close 13 0x83a5a385a354543131505380536053a860a8a685658231808150
private theorem box36653_2_gram80_checked : box36653_2_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram80_run (by decide +kernel)

private def box36653_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram79_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_2_gram81_run0 : Option (Grid 11) := box36653_2_gram81_run0Rows.map Grid.ofRows
private theorem box36653_2_gram81_run0_eq : (box36653_2_gram79_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_2_gram81_run0 := by decide +kernel

private theorem box36653_2_gram81_run : box36653_2_gram79_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_2_gram81_run0 :=
  box36653_2_gram81_run0_eq

def box36653_2_gram81 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_2_gram81_checked : box36653_2_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram81_run (by decide +kernel)

def box36653_2_gram79 : Tree 11 := .split 4 0xa052821021505410 5 8 (-118038431887948) box36653_2_gram80 box36653_2_gram81
private theorem box36653_2_gram79_checked : box36653_2_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram77_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram79_run box36653_2_gram79_left_eq box36653_2_gram79_right_eq box36653_2_gram80_checked box36653_2_gram81_checked

def box36653_2_gram77 : Tree 11 := .split 7 0xa08353a8a3844380531040833180 0 5 (66392500394353) box36653_2_gram78 box36653_2_gram79
private theorem box36653_2_gram77_checked : box36653_2_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram76_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram77_run box36653_2_gram77_left_eq box36653_2_gram77_right_eq box36653_2_gram78_checked box36653_2_gram79_checked

private def box36653_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram76_right.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a38440834380536032605310821060834083438031808130))).map Grid.toRows)
private def box36653_2_gram82_run0 : Option (Grid 11) := box36653_2_gram82_run0Rows.map Grid.ofRows
private theorem box36653_2_gram82_run0_eq : (box36653_2_gram76_right.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a38440834380536032605310821060834083438031808130)) = box36653_2_gram82_run0 := by decide +kernel

private def box36653_2_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram82_run0.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a384408343805360))).map Grid.toRows)
private def box36653_2_gram82_run8 : Option (Grid 11) := box36653_2_gram82_run8Rows.map Grid.ofRows
private theorem box36653_2_gram82_run8_eq : (box36653_2_gram82_run0.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a384408343805360)) = box36653_2_gram82_run8 := by decide +kernel

private def box36653_2_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram82_run8.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530))).map Grid.toRows)
private def box36653_2_gram82_run16 : Option (Grid 11) := box36653_2_gram82_run16Rows.map Grid.ofRows
private theorem box36653_2_gram82_run16_eq : (box36653_2_gram82_run8.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530)) = box36653_2_gram82_run16 := by decide +kernel

private def box36653_2_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram82_run16.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063))).map Grid.toRows)
private def box36653_2_gram82_run24 : Option (Grid 11) := box36653_2_gram82_run24Rows.map Grid.ofRows
private theorem box36653_2_gram82_run24_eq : (box36653_2_gram82_run16.bind (run row36653Orientation.signs 8 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063)) = box36653_2_gram82_run24 := by decide +kernel

private def box36653_2_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram82_run24.bind (run row36653Orientation.signs 7 0xa35454a3a45354314380a3605360))).map Grid.toRows)
private def box36653_2_gram82_run32 : Option (Grid 11) := box36653_2_gram82_run32Rows.map Grid.ofRows
private theorem box36653_2_gram82_run32_eq : (box36653_2_gram82_run24.bind (run row36653Orientation.signs 7 0xa35454a3a45354314380a3605360)) = box36653_2_gram82_run32 := by decide +kernel

private theorem box36653_2_gram82_run : box36653_2_gram76_right.bind (run row36653Orientation.signs 39 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a38440834380536032605310821060834083438031808130) = box36653_2_gram82_run32 :=
  run_from_eq row36653Orientation.signs 8 31 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a38440834380536032605310821060834083438031808130 box36653_2_gram82_run0_eq (run_from_eq row36653Orientation.signs 8 23 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a384408343805360 box36653_2_gram82_run8_eq (run_from_eq row36653Orientation.signs 8 15 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530 box36653_2_gram82_run16_eq (run_from_eq row36653Orientation.signs 8 7 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063 box36653_2_gram82_run24_eq (box36653_2_gram82_run32_eq))))

def box36653_2_gram82 : Tree 11 := .close 39 0xa35454a3a45354314380a3605360316063506150653053a8a685a0835063406360536152a052a342438063506530421053a84286a285a38440834380536032605310821060834083438031808130
private theorem box36653_2_gram82_checked : box36653_2_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram82_run (by decide +kernel)

def box36653_2_gram76 : Tree 11 := .split 0 0x0 0 8 (169684363381540) box36653_2_gram77 box36653_2_gram82
private theorem box36653_2_gram76_checked : box36653_2_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram70_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram76_run box36653_2_gram76_left_eq box36653_2_gram76_right_eq box36653_2_gram77_checked box36653_2_gram82_checked

def box36653_2_gram70 : Tree 11 := .split 0 0x0 5 8 (-143861397634744) box36653_2_gram71 box36653_2_gram76
private theorem box36653_2_gram70_checked : box36653_2_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram66_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram70_run box36653_2_gram70_left_eq box36653_2_gram70_right_eq box36653_2_gram71_checked box36653_2_gram76_checked

def box36653_2_gram66 : Tree 11 := .split 6 0x408343804210608340838130 0 5 (40569534647557) box36653_2_gram67 box36653_2_gram70
private theorem box36653_2_gram66_checked : box36653_2_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram66_run box36653_2_gram66_left_eq box36653_2_gram66_right_eq box36653_2_gram67_checked box36653_2_gram70_checked

def box36653_2_gram38 : Tree 11 := .split 0 0x0 0 8 (143861397634743) box36653_2_gram39 box36653_2_gram66
private theorem box36653_2_gram38_checked : box36653_2_gram38.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram38_run box36653_2_gram38_left_eq box36653_2_gram38_right_eq box36653_2_gram39_checked box36653_2_gram66_checked

private theorem box36653_2_gram83_run : box36653_2_gram37_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram37_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram37_right

private def box36653_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram37_right 0 0 0 8 (143861397634743) false).map Grid.toRows)
private def box36653_2_gram83_left : Option (Grid 11) := box36653_2_gram83_leftRows.map Grid.ofRows
private theorem box36653_2_gram83_left_eq : splitChild? row36653Orientation.signs box36653_2_gram37_right 0 0 0 8 (143861397634743) false = box36653_2_gram83_left := by decide +kernel

private def box36653_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram37_right 0 0 0 8 (143861397634743) true).map Grid.toRows)
private def box36653_2_gram83_right : Option (Grid 11) := box36653_2_gram83_rightRows.map Grid.ofRows
private theorem box36653_2_gram83_right_eq : splitChild? row36653Orientation.signs box36653_2_gram37_right 0 0 0 8 (143861397634743) true = box36653_2_gram83_right := by decide +kernel

private def box36653_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram83_left.bind (run row36653Orientation.signs 2 0xa0833180))).map Grid.toRows)
private def box36653_2_gram84_run0 : Option (Grid 11) := box36653_2_gram84_run0Rows.map Grid.ofRows
private theorem box36653_2_gram84_run0_eq : (box36653_2_gram83_left.bind (run row36653Orientation.signs 2 0xa0833180)) = box36653_2_gram84_run0 := by decide +kernel

private theorem box36653_2_gram84_run : box36653_2_gram83_left.bind (run row36653Orientation.signs 2 0xa0833180) = box36653_2_gram84_run0 :=
  box36653_2_gram84_run0_eq

private def box36653_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram84_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram84_left : Option (Grid 11) := box36653_2_gram84_leftRows.map Grid.ofRows
private theorem box36653_2_gram84_left_eq : splitChild? row36653Orientation.signs box36653_2_gram84_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram84_left := by decide +kernel

private def box36653_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram84_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram84_right : Option (Grid 11) := box36653_2_gram84_rightRows.map Grid.ofRows
private theorem box36653_2_gram84_right_eq : splitChild? row36653Orientation.signs box36653_2_gram84_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram84_right := by decide +kernel

private def box36653_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram84_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_2_gram85_run0 : Option (Grid 11) := box36653_2_gram85_run0Rows.map Grid.ofRows
private theorem box36653_2_gram85_run0_eq : (box36653_2_gram84_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_2_gram85_run0 := by decide +kernel

private theorem box36653_2_gram85_run : box36653_2_gram84_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_2_gram85_run0 :=
  box36653_2_gram85_run0_eq

private def box36653_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram85_run0 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram85_left : Option (Grid 11) := box36653_2_gram85_leftRows.map Grid.ofRows
private theorem box36653_2_gram85_left_eq : splitChild? row36653Orientation.signs box36653_2_gram85_run0 0 0 0 5 (40569534647557) false = box36653_2_gram85_left := by decide +kernel

private def box36653_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram85_run0 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram85_right : Option (Grid 11) := box36653_2_gram85_rightRows.map Grid.ofRows
private theorem box36653_2_gram85_right_eq : splitChild? row36653Orientation.signs box36653_2_gram85_run0 0 0 0 5 (40569534647557) true = box36653_2_gram85_right := by decide +kernel

private def box36653_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram85_left.bind (run row36653Orientation.signs 4 0x8053502121505320))).map Grid.toRows)
private def box36653_2_gram86_run0 : Option (Grid 11) := box36653_2_gram86_run0Rows.map Grid.ofRows
private theorem box36653_2_gram86_run0_eq : (box36653_2_gram85_left.bind (run row36653Orientation.signs 4 0x8053502121505320)) = box36653_2_gram86_run0 := by decide +kernel

private theorem box36653_2_gram86_run : box36653_2_gram85_left.bind (run row36653Orientation.signs 4 0x8053502121505320) = box36653_2_gram86_run0 :=
  box36653_2_gram86_run0_eq

def box36653_2_gram86 : Tree 11 := .close 4 0x8053502121505320
private theorem box36653_2_gram86_checked : box36653_2_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram86_run (by decide +kernel)

private theorem box36653_2_gram87_run : box36653_2_gram85_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram85_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram85_right

private def box36653_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram85_right 0 0 0 5 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram87_left : Option (Grid 11) := box36653_2_gram87_leftRows.map Grid.ofRows
private theorem box36653_2_gram87_left_eq : splitChild? row36653Orientation.signs box36653_2_gram85_right 0 0 0 5 (66392500394353) false = box36653_2_gram87_left := by decide +kernel

private def box36653_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram85_right 0 0 0 5 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram87_right : Option (Grid 11) := box36653_2_gram87_rightRows.map Grid.ofRows
private theorem box36653_2_gram87_right_eq : splitChild? row36653Orientation.signs box36653_2_gram85_right 0 0 0 5 (66392500394353) true = box36653_2_gram87_right := by decide +kernel

private def box36653_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram87_left.bind (run row36653Orientation.signs 6 0x5380853053a8805385305310))).map Grid.toRows)
private def box36653_2_gram88_run0 : Option (Grid 11) := box36653_2_gram88_run0Rows.map Grid.ofRows
private theorem box36653_2_gram88_run0_eq : (box36653_2_gram87_left.bind (run row36653Orientation.signs 6 0x5380853053a8805385305310)) = box36653_2_gram88_run0 := by decide +kernel

private theorem box36653_2_gram88_run : box36653_2_gram87_left.bind (run row36653Orientation.signs 6 0x5380853053a8805385305310) = box36653_2_gram88_run0 :=
  box36653_2_gram88_run0_eq

def box36653_2_gram88 : Tree 11 := .close 6 0x5380853053a8805385305310
private theorem box36653_2_gram88_checked : box36653_2_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram87_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram88_run (by decide +kernel)

private theorem box36653_2_gram89_run : box36653_2_gram87_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram87_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram87_right

private def box36653_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram87_right 0 0 0 8 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram89_left : Option (Grid 11) := box36653_2_gram89_leftRows.map Grid.ofRows
private theorem box36653_2_gram89_left_eq : splitChild? row36653Orientation.signs box36653_2_gram87_right 0 0 0 8 (118038431887946) false = box36653_2_gram89_left := by decide +kernel

private def box36653_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram87_right 0 0 0 8 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram89_right : Option (Grid 11) := box36653_2_gram89_rightRows.map Grid.ofRows
private theorem box36653_2_gram89_right_eq : splitChild? row36653Orientation.signs box36653_2_gram87_right 0 0 0 8 (118038431887946) true = box36653_2_gram89_right := by decide +kernel

private def box36653_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram89_left.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_2_gram90_run0 : Option (Grid 11) := box36653_2_gram90_run0Rows.map Grid.ofRows
private theorem box36653_2_gram90_run0_eq : (box36653_2_gram89_left.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_2_gram90_run0 := by decide +kernel

private theorem box36653_2_gram90_run : box36653_2_gram89_left.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_2_gram90_run0 :=
  box36653_2_gram90_run0_eq

def box36653_2_gram90 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_2_gram90_checked : box36653_2_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram89_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram90_run (by decide +kernel)

private def box36653_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram89_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_2_gram91_run0 : Option (Grid 11) := box36653_2_gram91_run0Rows.map Grid.ofRows
private theorem box36653_2_gram91_run0_eq : (box36653_2_gram89_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_2_gram91_run0 := by decide +kernel

private theorem box36653_2_gram91_run : box36653_2_gram89_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_2_gram91_run0 :=
  box36653_2_gram91_run0_eq

def box36653_2_gram91 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_2_gram91_checked : box36653_2_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram89_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram91_run (by decide +kernel)

def box36653_2_gram89 : Tree 11 := .split 0 0x0 0 8 (118038431887946) box36653_2_gram90 box36653_2_gram91
private theorem box36653_2_gram89_checked : box36653_2_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram87_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram89_run box36653_2_gram89_left_eq box36653_2_gram89_right_eq box36653_2_gram90_checked box36653_2_gram91_checked

def box36653_2_gram87 : Tree 11 := .split 0 0x0 0 5 (66392500394353) box36653_2_gram88 box36653_2_gram89
private theorem box36653_2_gram87_checked : box36653_2_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram87_run box36653_2_gram87_left_eq box36653_2_gram87_right_eq box36653_2_gram88_checked box36653_2_gram89_checked

def box36653_2_gram85 : Tree 11 := .split 1 0x53a8 0 5 (40569534647557) box36653_2_gram86 box36653_2_gram87
private theorem box36653_2_gram85_checked : box36653_2_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram84_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram85_run box36653_2_gram85_left_eq box36653_2_gram85_right_eq box36653_2_gram86_checked box36653_2_gram87_checked

private def box36653_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram84_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a052405154805083405154805310508353a8a285))).map Grid.toRows)
private def box36653_2_gram92_run0 : Option (Grid 11) := box36653_2_gram92_run0Rows.map Grid.ofRows
private theorem box36653_2_gram92_run0_eq : (box36653_2_gram84_right.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a052405154805083405154805310508353a8a285)) = box36653_2_gram92_run0 := by decide +kernel

private def box36653_2_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram92_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a0524051))).map Grid.toRows)
private def box36653_2_gram92_run8 : Option (Grid 11) := box36653_2_gram92_run8Rows.map Grid.ofRows
private theorem box36653_2_gram92_run8_eq : (box36653_2_gram92_run0.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a0524051)) = box36653_2_gram92_run8 := by decide +kernel

private def box36653_2_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram92_run8.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a154a0834051))).map Grid.toRows)
private def box36653_2_gram92_run16 : Option (Grid 11) := box36653_2_gram92_run16Rows.map Grid.ofRows
private theorem box36653_2_gram92_run16_eq : (box36653_2_gram92_run8.bind (run row36653Orientation.signs 8 0xa05454a1a45154a0a450a154a0834051)) = box36653_2_gram92_run16 := by decide +kernel

private theorem box36653_2_gram92_run : box36653_2_gram84_right.bind (run row36653Orientation.signs 24 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a052405154805083405154805310508353a8a285) = box36653_2_gram92_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a052405154805083405154805310508353a8a285 box36653_2_gram92_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a0524051 box36653_2_gram92_run8_eq (box36653_2_gram92_run16_eq))

def box36653_2_gram92 : Tree 11 := .close 24 0xa05454a1a45154a0a450a154a083405154a0a340a083a340a3844380a052405154805083405154805310508353a8a285
private theorem box36653_2_gram92_checked : box36653_2_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram84_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram92_run (by decide +kernel)

def box36653_2_gram84 : Tree 11 := .split 2 0xa0833180 5 8 (-40569534647558) box36653_2_gram85 box36653_2_gram92
private theorem box36653_2_gram84_checked : box36653_2_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram83_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram84_run box36653_2_gram84_left_eq box36653_2_gram84_right_eq box36653_2_gram85_checked box36653_2_gram92_checked

private def box36653_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram83_right.bind (run row36653Orientation.signs 3 0x408331808130))).map Grid.toRows)
private def box36653_2_gram93_run0 : Option (Grid 11) := box36653_2_gram93_run0Rows.map Grid.ofRows
private theorem box36653_2_gram93_run0_eq : (box36653_2_gram83_right.bind (run row36653Orientation.signs 3 0x408331808130)) = box36653_2_gram93_run0 := by decide +kernel

private theorem box36653_2_gram93_run : box36653_2_gram83_right.bind (run row36653Orientation.signs 3 0x408331808130) = box36653_2_gram93_run0 :=
  box36653_2_gram93_run0_eq

private def box36653_2_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram93_run0 0 0 5 8 (-40569534647558) false).map Grid.toRows)
private def box36653_2_gram93_left : Option (Grid 11) := box36653_2_gram93_leftRows.map Grid.ofRows
private theorem box36653_2_gram93_left_eq : splitChild? row36653Orientation.signs box36653_2_gram93_run0 0 0 5 8 (-40569534647558) false = box36653_2_gram93_left := by decide +kernel

private def box36653_2_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram93_run0 0 0 5 8 (-40569534647558) true).map Grid.toRows)
private def box36653_2_gram93_right : Option (Grid 11) := box36653_2_gram93_rightRows.map Grid.ofRows
private theorem box36653_2_gram93_right_eq : splitChild? row36653Orientation.signs box36653_2_gram93_run0 0 0 5 8 (-40569534647558) true = box36653_2_gram93_right := by decide +kernel

private theorem box36653_2_gram94_run : box36653_2_gram93_left.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram93_left :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram93_left

private def box36653_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram93_left 0 0 0 5 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram94_left : Option (Grid 11) := box36653_2_gram94_leftRows.map Grid.ofRows
private theorem box36653_2_gram94_left_eq : splitChild? row36653Orientation.signs box36653_2_gram93_left 0 0 0 5 (40569534647557) false = box36653_2_gram94_left := by decide +kernel

private def box36653_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram93_left 0 0 0 5 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram94_right : Option (Grid 11) := box36653_2_gram94_rightRows.map Grid.ofRows
private theorem box36653_2_gram94_right_eq : splitChild? row36653Orientation.signs box36653_2_gram93_left 0 0 0 5 (40569534647557) true = box36653_2_gram94_right := by decide +kernel

private def box36653_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram94_left.bind (run row36653Orientation.signs 6 0x85305320321053a850212150))).map Grid.toRows)
private def box36653_2_gram95_run0 : Option (Grid 11) := box36653_2_gram95_run0Rows.map Grid.ofRows
private theorem box36653_2_gram95_run0_eq : (box36653_2_gram94_left.bind (run row36653Orientation.signs 6 0x85305320321053a850212150)) = box36653_2_gram95_run0 := by decide +kernel

private theorem box36653_2_gram95_run : box36653_2_gram94_left.bind (run row36653Orientation.signs 6 0x85305320321053a850212150) = box36653_2_gram95_run0 :=
  box36653_2_gram95_run0_eq

def box36653_2_gram95 : Tree 11 := .close 6 0x85305320321053a850212150
private theorem box36653_2_gram95_checked : box36653_2_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram94_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram95_run (by decide +kernel)

private theorem box36653_2_gram96_run : box36653_2_gram94_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram94_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram94_right

private def box36653_2_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram94_right 0 0 0 8 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram96_left : Option (Grid 11) := box36653_2_gram96_leftRows.map Grid.ofRows
private theorem box36653_2_gram96_left_eq : splitChild? row36653Orientation.signs box36653_2_gram94_right 0 0 0 8 (169684363381540) false = box36653_2_gram96_left := by decide +kernel

private def box36653_2_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram94_right 0 0 0 8 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram96_right : Option (Grid 11) := box36653_2_gram96_rightRows.map Grid.ofRows
private theorem box36653_2_gram96_right_eq : splitChild? row36653Orientation.signs box36653_2_gram94_right 0 0 0 8 (169684363381540) true = box36653_2_gram96_right := by decide +kernel

private def box36653_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram96_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a38443803180))).map Grid.toRows)
private def box36653_2_gram97_run0 : Option (Grid 11) := box36653_2_gram97_run0Rows.map Grid.ofRows
private theorem box36653_2_gram97_run0_eq : (box36653_2_gram96_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a38443803180)) = box36653_2_gram97_run0 := by decide +kernel

private theorem box36653_2_gram97_run : box36653_2_gram96_left.bind (run row36653Orientation.signs 7 0x80535380531053a8a38443803180) = box36653_2_gram97_run0 :=
  box36653_2_gram97_run0_eq

def box36653_2_gram97 : Tree 11 := .close 7 0x80535380531053a8a38443803180
private theorem box36653_2_gram97_checked : box36653_2_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram96_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram97_run (by decide +kernel)

private def box36653_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram96_right.bind (run row36653Orientation.signs 8 0x8350853053a8a384508353804380531053a8408331808130))).map Grid.toRows)
private def box36653_2_gram98_run0 : Option (Grid 11) := box36653_2_gram98_run0Rows.map Grid.ofRows
private theorem box36653_2_gram98_run0_eq : (box36653_2_gram96_right.bind (run row36653Orientation.signs 8 0x8350853053a8a384508353804380531053a8408331808130)) = box36653_2_gram98_run0 := by decide +kernel

private def box36653_2_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram98_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a384))).map Grid.toRows)
private def box36653_2_gram98_run8 : Option (Grid 11) := box36653_2_gram98_run8Rows.map Grid.ofRows
private theorem box36653_2_gram98_run8_eq : (box36653_2_gram98_run0.bind (run row36653Orientation.signs 4 0x8350853053a8a384)) = box36653_2_gram98_run8 := by decide +kernel

private theorem box36653_2_gram98_run : box36653_2_gram96_right.bind (run row36653Orientation.signs 12 0x8350853053a8a384508353804380531053a8408331808130) = box36653_2_gram98_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x8350853053a8a384508353804380531053a8408331808130 box36653_2_gram98_run0_eq (box36653_2_gram98_run8_eq)

def box36653_2_gram98 : Tree 11 := .close 12 0x8350853053a8a384508353804380531053a8408331808130
private theorem box36653_2_gram98_checked : box36653_2_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram98_run (by decide +kernel)

def box36653_2_gram96 : Tree 11 := .split 0 0x0 0 8 (169684363381540) box36653_2_gram97 box36653_2_gram98
private theorem box36653_2_gram96_checked : box36653_2_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram94_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram96_run box36653_2_gram96_left_eq box36653_2_gram96_right_eq box36653_2_gram97_checked box36653_2_gram98_checked

def box36653_2_gram94 : Tree 11 := .split 0 0x0 0 5 (40569534647557) box36653_2_gram95 box36653_2_gram96
private theorem box36653_2_gram94_checked : box36653_2_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram93_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram94_run box36653_2_gram94_left_eq box36653_2_gram94_right_eq box36653_2_gram95_checked box36653_2_gram96_checked

private def box36653_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram93_right.bind (run row36653Orientation.signs 8 0x5083538053105083318053108152318082502150508381528250215053105083318053108152318082505083815282505310508353a8))).map Grid.toRows)
private def box36653_2_gram99_run0 : Option (Grid 11) := box36653_2_gram99_run0Rows.map Grid.ofRows
private theorem box36653_2_gram99_run0_eq : (box36653_2_gram93_right.bind (run row36653Orientation.signs 8 0x5083538053105083318053108152318082502150508381528250215053105083318053108152318082505083815282505310508353a8)) = box36653_2_gram99_run0 := by decide +kernel

private def box36653_2_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram99_run0.bind (run row36653Orientation.signs 8 0x5083538053105083318053108152318082502150508381528250215053105083318053108152))).map Grid.toRows)
private def box36653_2_gram99_run8 : Option (Grid 11) := box36653_2_gram99_run8Rows.map Grid.ofRows
private theorem box36653_2_gram99_run8_eq : (box36653_2_gram99_run0.bind (run row36653Orientation.signs 8 0x5083538053105083318053108152318082502150508381528250215053105083318053108152)) = box36653_2_gram99_run8 := by decide +kernel

private def box36653_2_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram99_run8.bind (run row36653Orientation.signs 8 0x50835380531050833180531081523180825021505083))).map Grid.toRows)
private def box36653_2_gram99_run16 : Option (Grid 11) := box36653_2_gram99_run16Rows.map Grid.ofRows
private theorem box36653_2_gram99_run16_eq : (box36653_2_gram99_run8.bind (run row36653Orientation.signs 8 0x50835380531050833180531081523180825021505083)) = box36653_2_gram99_run16 := by decide +kernel

private def box36653_2_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram99_run16.bind (run row36653Orientation.signs 3 0x508353805310))).map Grid.toRows)
private def box36653_2_gram99_run24 : Option (Grid 11) := box36653_2_gram99_run24Rows.map Grid.ofRows
private theorem box36653_2_gram99_run24_eq : (box36653_2_gram99_run16.bind (run row36653Orientation.signs 3 0x508353805310)) = box36653_2_gram99_run24 := by decide +kernel

private theorem box36653_2_gram99_run : box36653_2_gram93_right.bind (run row36653Orientation.signs 27 0x5083538053105083318053108152318082502150508381528250215053105083318053108152318082505083815282505310508353a8) = box36653_2_gram99_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x5083538053105083318053108152318082502150508381528250215053105083318053108152318082505083815282505310508353a8 box36653_2_gram99_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x5083538053105083318053108152318082502150508381528250215053105083318053108152 box36653_2_gram99_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x50835380531050833180531081523180825021505083 box36653_2_gram99_run16_eq (box36653_2_gram99_run24_eq)))

private def box36653_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram99_run24 0 0 0 8 (169684363381540) false).map Grid.toRows)
private def box36653_2_gram99_left : Option (Grid 11) := box36653_2_gram99_leftRows.map Grid.ofRows
private theorem box36653_2_gram99_left_eq : splitChild? row36653Orientation.signs box36653_2_gram99_run24 0 0 0 8 (169684363381540) false = box36653_2_gram99_left := by decide +kernel

private def box36653_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram99_run24 0 0 0 8 (169684363381540) true).map Grid.toRows)
private def box36653_2_gram99_right : Option (Grid 11) := box36653_2_gram99_rightRows.map Grid.ofRows
private theorem box36653_2_gram99_right_eq : splitChild? row36653Orientation.signs box36653_2_gram99_run24 0 0 0 8 (169684363381540) true = box36653_2_gram99_right := by decide +kernel

private def box36653_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram99_left.bind (run row36653Orientation.signs 4 0x8053504154808530))).map Grid.toRows)
private def box36653_2_gram100_run0 : Option (Grid 11) := box36653_2_gram100_run0Rows.map Grid.ofRows
private theorem box36653_2_gram100_run0_eq : (box36653_2_gram99_left.bind (run row36653Orientation.signs 4 0x8053504154808530)) = box36653_2_gram100_run0 := by decide +kernel

private theorem box36653_2_gram100_run : box36653_2_gram99_left.bind (run row36653Orientation.signs 4 0x8053504154808530) = box36653_2_gram100_run0 :=
  box36653_2_gram100_run0_eq

def box36653_2_gram100 : Tree 11 := .close 4 0x8053504154808530
private theorem box36653_2_gram100_checked : box36653_2_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram99_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram100_run (by decide +kernel)

private def box36653_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram99_right.bind (run row36653Orientation.signs 3 0x853050835380))).map Grid.toRows)
private def box36653_2_gram101_run0 : Option (Grid 11) := box36653_2_gram101_run0Rows.map Grid.ofRows
private theorem box36653_2_gram101_run0_eq : (box36653_2_gram99_right.bind (run row36653Orientation.signs 3 0x853050835380)) = box36653_2_gram101_run0 := by decide +kernel

private theorem box36653_2_gram101_run : box36653_2_gram99_right.bind (run row36653Orientation.signs 3 0x853050835380) = box36653_2_gram101_run0 :=
  box36653_2_gram101_run0_eq

def box36653_2_gram101 : Tree 11 := .close 3 0x853050835380
private theorem box36653_2_gram101_checked : box36653_2_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram99_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram101_run (by decide +kernel)

def box36653_2_gram99 : Tree 11 := .split 27 0x5083538053105083318053108152318082502150508381528250215053105083318053108152318082505083815282505310508353a8 0 8 (169684363381540) box36653_2_gram100 box36653_2_gram101
private theorem box36653_2_gram99_checked : box36653_2_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram93_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram99_run box36653_2_gram99_left_eq box36653_2_gram99_right_eq box36653_2_gram100_checked box36653_2_gram101_checked

def box36653_2_gram93 : Tree 11 := .split 3 0x408331808130 5 8 (-40569534647558) box36653_2_gram94 box36653_2_gram99
private theorem box36653_2_gram93_checked : box36653_2_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram83_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram93_run box36653_2_gram93_left_eq box36653_2_gram93_right_eq box36653_2_gram94_checked box36653_2_gram99_checked

def box36653_2_gram83 : Tree 11 := .split 0 0x0 0 8 (143861397634743) box36653_2_gram84 box36653_2_gram93
private theorem box36653_2_gram83_checked : box36653_2_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram83_run box36653_2_gram83_left_eq box36653_2_gram83_right_eq box36653_2_gram84_checked box36653_2_gram93_checked

def box36653_2_gram37 : Tree 11 := .split 0 0x0 5 8 (-92215466141151) box36653_2_gram38 box36653_2_gram83
private theorem box36653_2_gram37_checked : box36653_2_gram37.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram37_run box36653_2_gram37_left_eq box36653_2_gram37_right_eq box36653_2_gram38_checked box36653_2_gram83_checked

def box36653_2_gram1 : Tree 11 := .split 2 0x21505320 0 8 (92215466141150) box36653_2_gram2 box36653_2_gram37
theorem box36653_2_gram1_checked : box36653_2_gram1.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram1_run box36653_2_gram1_left_eq box36653_2_gram1_right_eq box36653_2_gram2_checked box36653_2_gram37_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
