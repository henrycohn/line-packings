module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2493_run : box27686_29_gram2469_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2469_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2469_right

private def box27686_29_gram2493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2469_right 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2493_left : Option (Grid 12) := box27686_29_gram2493_leftRows.map Grid.ofRows
private theorem box27686_29_gram2493_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2469_right 0 0 1 10 (130578416770589) false = box27686_29_gram2493_left := by decide +kernel

private def box27686_29_gram2493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2469_right 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2493_right : Option (Grid 12) := box27686_29_gram2493_rightRows.map Grid.ofRows
private theorem box27686_29_gram2493_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2469_right 0 0 1 10 (130578416770589) true = box27686_29_gram2493_right := by decide +kernel

private def box27686_29_gram2494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2493_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_29_gram2494_run0 : Option (Grid 12) := box27686_29_gram2494_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2494_run0_eq : (box27686_29_gram2493_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_29_gram2494_run0 := by decide +kernel

private theorem box27686_29_gram2494_run : box27686_29_gram2493_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_29_gram2494_run0 :=
  box27686_29_gram2494_run0_eq

private def box27686_29_gram2494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2494_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2494_left : Option (Grid 12) := box27686_29_gram2494_leftRows.map Grid.ofRows
private theorem box27686_29_gram2494_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2494_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2494_left := by decide +kernel

private def box27686_29_gram2494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2494_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2494_right : Option (Grid 12) := box27686_29_gram2494_rightRows.map Grid.ofRows
private theorem box27686_29_gram2494_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2494_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2494_right := by decide +kernel

private def box27686_29_gram2495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2494_left.bind (run row27686Orientation.signs 15 0x84a780737653637297314031327087a3914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram2495_run0 : Option (Grid 12) := box27686_29_gram2495_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2495_run0_eq : (box27686_29_gram2494_left.bind (run row27686Orientation.signs 15 0x84a780737653637297314031327087a3914375a1a471a371637143717031)) = box27686_29_gram2495_run0 := by decide +kernel

private theorem box27686_29_gram2495_run : box27686_29_gram2494_left.bind (run row27686Orientation.signs 15 0x84a780737653637297314031327087a3914375a1a471a371637143717031) = box27686_29_gram2495_run0 :=
  box27686_29_gram2495_run0_eq

private def box27686_29_gram2495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2495_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2495_left : Option (Grid 12) := box27686_29_gram2495_leftRows.map Grid.ofRows
private theorem box27686_29_gram2495_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2495_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2495_left := by decide +kernel

private def box27686_29_gram2495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2495_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2495_right : Option (Grid 12) := box27686_29_gram2495_rightRows.map Grid.ofRows
private theorem box27686_29_gram2495_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2495_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2495_right := by decide +kernel

private def box27686_29_gram2496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2495_left.bind (run row27686Orientation.signs 25 0x81939840635284719740819398735273217380739043403132709840974084a787a3849391436372a3715371437170319840))).map Grid.toRows)
private def box27686_29_gram2496_run0 : Option (Grid 12) := box27686_29_gram2496_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2496_run0_eq : (box27686_29_gram2495_left.bind (run row27686Orientation.signs 25 0x81939840635284719740819398735273217380739043403132709840974084a787a3849391436372a3715371437170319840)) = box27686_29_gram2496_run0 := by decide +kernel

private theorem box27686_29_gram2496_run : box27686_29_gram2495_left.bind (run row27686Orientation.signs 25 0x81939840635284719740819398735273217380739043403132709840974084a787a3849391436372a3715371437170319840) = box27686_29_gram2496_run0 :=
  box27686_29_gram2496_run0_eq

private def box27686_29_gram2496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2496_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2496_left : Option (Grid 12) := box27686_29_gram2496_leftRows.map Grid.ofRows
private theorem box27686_29_gram2496_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2496_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2496_left := by decide +kernel

private def box27686_29_gram2496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2496_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2496_right : Option (Grid 12) := box27686_29_gram2496_rightRows.map Grid.ofRows
private theorem box27686_29_gram2496_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2496_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2496_right := by decide +kernel

private def box27686_29_gram2497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2496_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762186b996b861a598a396a3819352739173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram2497_run0 : Option (Grid 12) := box27686_29_gram2497_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2497_run0_eq : (box27686_29_gram2496_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762186b996b861a598a396a3819352739173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a1a471a371)) = box27686_29_gram2497_run0 := by decide +kernel

private def box27686_29_gram2497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2497_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_29_gram2497_run32 : Option (Grid 12) := box27686_29_gram2497_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2497_run32_eq : (box27686_29_gram2497_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_29_gram2497_run32 := by decide +kernel

private theorem box27686_29_gram2497_run : box27686_29_gram2496_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6635296718621762186b996b861a598a396a3819352739173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a1a471a371) = box27686_29_gram2497_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6635296718621762186b996b861a598a396a3819352739173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a1a471a371 box27686_29_gram2497_run0_eq (box27686_29_gram2497_run32_eq)

def box27686_29_gram2497 : Tree 12 := .close 36 0x63b996b8b39898b6635296718621762186b996b861a598a396a3819352739173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a1a471a371
private theorem box27686_29_gram2497_checked : box27686_29_gram2497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2496_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2497_run (by decide +kernel)

private def box27686_29_gram2498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2496_right.bind (run row27686Orientation.signs 32 0x8162826186b996b86175967186217621974086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67587a3a98382735273a073a653765387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2498_run0 : Option (Grid 12) := box27686_29_gram2498_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2498_run0_eq : (box27686_29_gram2496_right.bind (run row27686Orientation.signs 32 0x8162826186b996b86175967186217621974086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67587a3a98382735273a073a653765387a175a182a1a471a371)) = box27686_29_gram2498_run0 := by decide +kernel

private def box27686_29_gram2498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2498_run0.bind (run row27686Orientation.signs 8 0x8162826186b996b86175967186217621))).map Grid.toRows)
private def box27686_29_gram2498_run32 : Option (Grid 12) := box27686_29_gram2498_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2498_run32_eq : (box27686_29_gram2498_run0.bind (run row27686Orientation.signs 8 0x8162826186b996b86175967186217621)) = box27686_29_gram2498_run32 := by decide +kernel

private theorem box27686_29_gram2498_run : box27686_29_gram2496_right.bind (run row27686Orientation.signs 40 0x8162826186b996b86175967186217621974086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67587a3a98382735273a073a653765387a175a182a1a471a371) = box27686_29_gram2498_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8162826186b996b86175967186217621974086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67587a3a98382735273a073a653765387a175a182a1a471a371 box27686_29_gram2498_run0_eq (box27686_29_gram2498_run32_eq)

def box27686_29_gram2498 : Tree 12 := .close 40 0x8162826186b996b86175967186217621974086b996b861a598a396a3819397838273a653914390436352537140318621a94043a761a5a67587a3a98382735273a073a653765387a175a182a1a471a371
private theorem box27686_29_gram2498_checked : box27686_29_gram2498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2496_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2498_run (by decide +kernel)

def box27686_29_gram2496 : Tree 12 := .split 25 0x81939840635284719740819398735273217380739043403132709840974084a787a3849391436372a3715371437170319840 1 10 (124953344986881) box27686_29_gram2497 box27686_29_gram2498
private theorem box27686_29_gram2496_checked : box27686_29_gram2496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2495_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2496_run box27686_29_gram2496_left_eq box27686_29_gram2496_right_eq box27686_29_gram2497_checked box27686_29_gram2498_checked

private def box27686_29_gram2499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2495_right.bind (run row27686Orientation.signs 21 0x8193635298405273217380739043637284714031327084a787a384939143a37163715371437170319840))).map Grid.toRows)
private def box27686_29_gram2499_run0 : Option (Grid 12) := box27686_29_gram2499_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2499_run0_eq : (box27686_29_gram2495_right.bind (run row27686Orientation.signs 21 0x8193635298405273217380739043637284714031327084a787a384939143a37163715371437170319840)) = box27686_29_gram2499_run0 := by decide +kernel

private theorem box27686_29_gram2499_run : box27686_29_gram2495_right.bind (run row27686Orientation.signs 21 0x8193635298405273217380739043637284714031327084a787a384939143a37163715371437170319840) = box27686_29_gram2499_run0 :=
  box27686_29_gram2499_run0_eq

private def box27686_29_gram2499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2499_run0 0 0 1 10 (124953344986881) false).map Grid.toRows)
private def box27686_29_gram2499_left : Option (Grid 12) := box27686_29_gram2499_leftRows.map Grid.ofRows
private theorem box27686_29_gram2499_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2499_run0 0 0 1 10 (124953344986881) false = box27686_29_gram2499_left := by decide +kernel

private def box27686_29_gram2499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2499_run0 0 0 1 10 (124953344986881) true).map Grid.toRows)
private def box27686_29_gram2499_right : Option (Grid 12) := box27686_29_gram2499_rightRows.map Grid.ofRows
private theorem box27686_29_gram2499_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2499_run0 0 0 1 10 (124953344986881) true = box27686_29_gram2499_right := by decide +kernel

private def box27686_29_gram2500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2499_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b861758073607287a1967186217621974086b996b861a598a396a381939173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2500_run0 : Option (Grid 12) := box27686_29_gram2500_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2500_run0_eq : (box27686_29_gram2499_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b861758073607287a1967186217621974086b996b861a598a396a381939173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a182a1a471a371)) = box27686_29_gram2500_run0 := by decide +kernel

private def box27686_29_gram2500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2500_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b861758073607287a1))).map Grid.toRows)
private def box27686_29_gram2500_run32 : Option (Grid 12) := box27686_29_gram2500_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2500_run32_eq : (box27686_29_gram2500_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b861758073607287a1)) = box27686_29_gram2500_run32 := by decide +kernel

private theorem box27686_29_gram2500_run : box27686_29_gram2499_left.bind (run row27686Orientation.signs 41 0x70627681608186b996b861758073607287a1967186217621974086b996b861a598a396a381939173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a182a1a471a371) = box27686_29_gram2500_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70627681608186b996b861758073607287a1967186217621974086b996b861a598a396a381939173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a182a1a471a371 box27686_29_gram2500_run0_eq (box27686_29_gram2500_run32_eq)

def box27686_29_gram2500 : Tree 12 := .close 41 0x70627681608186b996b861758073607287a1967186217621974086b996b861a598a396a381939173a6537653635253718621a940984061a5a6759174978382735273a0738073a65387a175a182a1a471a371
private theorem box27686_29_gram2500_checked : box27686_29_gram2500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2499_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2500_run (by decide +kernel)

private def box27686_29_gram2501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2499_right.bind (run row27686Orientation.signs 27 0x98b696718621762186b996b8617598a3967186217621a940974061a58273a653765363525371a98397835273a07375a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2501_run0 : Option (Grid 12) := box27686_29_gram2501_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2501_run0_eq : (box27686_29_gram2499_right.bind (run row27686Orientation.signs 27 0x98b696718621762186b996b8617598a3967186217621a940974061a58273a653765363525371a98397835273a07375a182a1a471a371)) = box27686_29_gram2501_run0 := by decide +kernel

private theorem box27686_29_gram2501_run : box27686_29_gram2499_right.bind (run row27686Orientation.signs 27 0x98b696718621762186b996b8617598a3967186217621a940974061a58273a653765363525371a98397835273a07375a182a1a471a371) = box27686_29_gram2501_run0 :=
  box27686_29_gram2501_run0_eq

def box27686_29_gram2501 : Tree 12 := .close 27 0x98b696718621762186b996b8617598a3967186217621a940974061a58273a653765363525371a98397835273a07375a182a1a471a371
private theorem box27686_29_gram2501_checked : box27686_29_gram2501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2499_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2501_run (by decide +kernel)

def box27686_29_gram2499 : Tree 12 := .split 21 0x8193635298405273217380739043637284714031327084a787a384939143a37163715371437170319840 1 10 (124953344986881) box27686_29_gram2500 box27686_29_gram2501
private theorem box27686_29_gram2499_checked : box27686_29_gram2499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2495_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2499_run box27686_29_gram2499_left_eq box27686_29_gram2499_right_eq box27686_29_gram2500_checked box27686_29_gram2501_checked

def box27686_29_gram2495 : Tree 12 := .split 15 0x84a780737653637297314031327087a3914375a1a471a371637143717031 3 7 (62495161038212) box27686_29_gram2496 box27686_29_gram2499
private theorem box27686_29_gram2495_checked : box27686_29_gram2495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2494_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2495_run box27686_29_gram2495_left_eq box27686_29_gram2495_right_eq box27686_29_gram2496_checked box27686_29_gram2499_checked

private def box27686_29_gram2502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2494_right.bind (run row27686Orientation.signs 13 0x705150315073637253714031327087a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2502_run0 : Option (Grid 12) := box27686_29_gram2502_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2502_run0_eq : (box27686_29_gram2494_right.bind (run row27686Orientation.signs 13 0x705150315073637253714031327087a387a175a1a471a3717031)) = box27686_29_gram2502_run0 := by decide +kernel

private theorem box27686_29_gram2502_run : box27686_29_gram2494_right.bind (run row27686Orientation.signs 13 0x705150315073637253714031327087a387a175a1a471a3717031) = box27686_29_gram2502_run0 :=
  box27686_29_gram2502_run0_eq

private def box27686_29_gram2502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2502_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2502_left : Option (Grid 12) := box27686_29_gram2502_leftRows.map Grid.ofRows
private theorem box27686_29_gram2502_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2502_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2502_left := by decide +kernel

private def box27686_29_gram2502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2502_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2502_right : Option (Grid 12) := box27686_29_gram2502_rightRows.map Grid.ofRows
private theorem box27686_29_gram2502_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2502_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2502_right := by decide +kernel

private def box27686_29_gram2503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2502_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a58193827321737653984384719731a62184a03270984061a58493a27381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2503_run0 : Option (Grid 12) := box27686_29_gram2503_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2503_run0_eq : (box27686_29_gram2502_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a58193827321737653984384719731a62184a03270984061a58493a27381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270)) = box27686_29_gram2503_run0 := by decide +kernel

private def box27686_29_gram2503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2503_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a581938273217376539843))).map Grid.toRows)
private def box27686_29_gram2503_run32 : Option (Grid 12) := box27686_29_gram2503_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2503_run32_eq : (box27686_29_gram2503_run0.bind (run row27686Orientation.signs 24 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a581938273217376539843)) = box27686_29_gram2503_run32 := by decide +kernel

private theorem box27686_29_gram2503_run : box27686_29_gram2502_left.bind (run row27686Orientation.signs 56 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a58193827321737653984384719731a62184a03270984061a58493a27381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270) = box27686_29_gram2503_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a58193827321737653984384719731a62184a03270984061a58493a27381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270 box27686_29_gram2503_run0_eq (box27686_29_gram2503_run32_eq)

def box27686_29_gram2503 : Tree 12 := .close 56 0x826186b996b898b6617596718621762186b996b861758193827387a1967186217621984061a58193827321737653984384719731a62184a03270984061a58493a27381732173a0738073a6539143904363527051503140313270984084a743a787a352738073a3715371437170313270
private theorem box27686_29_gram2503_checked : box27686_29_gram2503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2502_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2503_run (by decide +kernel)

private def box27686_29_gram2504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2502_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a58193984384719731a62184a0984061a58493a273817321738073a653765391439043635287a140313270984084a743a787a352738173a0738073a072a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram2504_run0 : Option (Grid 12) := box27686_29_gram2504_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2504_run0_eq : (box27686_29_gram2502_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a58193984384719731a62184a0984061a58493a273817321738073a653765391439043635287a140313270984084a743a787a352738173a0738073a072a3715371437170313270)) = box27686_29_gram2504_run0 := by decide +kernel

private def box27686_29_gram2504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2504_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a5819398438471))).map Grid.toRows)
private def box27686_29_gram2504_run32 : Option (Grid 12) := box27686_29_gram2504_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2504_run32_eq : (box27686_29_gram2504_run0.bind (run row27686Orientation.signs 30 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a5819398438471)) = box27686_29_gram2504_run32 := by decide +kernel

private theorem box27686_29_gram2504_run : box27686_29_gram2502_right.bind (run row27686Orientation.signs 62 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a58193984384719731a62184a0984061a58493a273817321738073a653765391439043635287a140313270984084a743a787a352738173a0738073a072a3715371437170313270) = box27686_29_gram2504_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a58193984384719731a62184a0984061a58493a273817321738073a653765391439043635287a140313270984084a743a787a352738173a0738073a072a3715371437170313270 box27686_29_gram2504_run0_eq (box27686_29_gram2504_run32_eq)

def box27686_29_gram2504 : Tree 12 := .close 62 0x826186b996b898b66175967186217621984096b8617597838273807387a1847186217621984061a58193827387a18471a621984061a58193984384719731a62184a0984061a58493a273817321738073a653765391439043635287a140313270984084a743a787a352738173a0738073a072a3715371437170313270
private theorem box27686_29_gram2504_checked : box27686_29_gram2504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2502_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2504_run (by decide +kernel)

def box27686_29_gram2502 : Tree 12 := .split 13 0x705150315073637253714031327087a387a175a1a471a3717031 3 7 (62495161038212) box27686_29_gram2503 box27686_29_gram2504
private theorem box27686_29_gram2502_checked : box27686_29_gram2502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2494_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2502_run box27686_29_gram2502_left_eq box27686_29_gram2502_right_eq box27686_29_gram2503_checked box27686_29_gram2504_checked

def box27686_29_gram2494 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-62419363790849) box27686_29_gram2495 box27686_29_gram2502
private theorem box27686_29_gram2494_checked : box27686_29_gram2494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2493_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2494_run box27686_29_gram2494_left_eq box27686_29_gram2494_right_eq box27686_29_gram2495_checked box27686_29_gram2502_checked

private theorem box27686_29_gram2505_run : box27686_29_gram2493_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2493_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2493_right

private def box27686_29_gram2505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2493_right 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2505_left : Option (Grid 12) := box27686_29_gram2505_leftRows.map Grid.ofRows
private theorem box27686_29_gram2505_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2493_right 0 0 1 7 (-62419363790849) false = box27686_29_gram2505_left := by decide +kernel

private def box27686_29_gram2505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2493_right 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2505_right : Option (Grid 12) := box27686_29_gram2505_rightRows.map Grid.ofRows
private theorem box27686_29_gram2505_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2493_right 0 0 1 7 (-62419363790849) true = box27686_29_gram2505_right := by decide +kernel

private def box27686_29_gram2506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2505_left.bind (run row27686Orientation.signs 8 0x765363723270507375a1a47197317031))).map Grid.toRows)
private def box27686_29_gram2506_run0 : Option (Grid 12) := box27686_29_gram2506_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2506_run0_eq : (box27686_29_gram2505_left.bind (run row27686Orientation.signs 8 0x765363723270507375a1a47197317031)) = box27686_29_gram2506_run0 := by decide +kernel

private theorem box27686_29_gram2506_run : box27686_29_gram2505_left.bind (run row27686Orientation.signs 8 0x765363723270507375a1a47197317031) = box27686_29_gram2506_run0 :=
  box27686_29_gram2506_run0_eq

private def box27686_29_gram2506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2506_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2506_left : Option (Grid 12) := box27686_29_gram2506_leftRows.map Grid.ofRows
private theorem box27686_29_gram2506_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2506_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2506_left := by decide +kernel

private def box27686_29_gram2506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2506_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2506_right : Option (Grid 12) := box27686_29_gram2506_rightRows.map Grid.ofRows
private theorem box27686_29_gram2506_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2506_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2506_right := by decide +kernel

private def box27686_29_gram2507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2506_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1a621984084a761a584938193a6537653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a37153717031))).map Grid.toRows)
private def box27686_29_gram2507_run0 : Option (Grid 12) := box27686_29_gram2507_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2507_run0_eq : (box27686_29_gram2506_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1a621984084a761a584938193a6537653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a37153717031)) = box27686_29_gram2507_run0 := by decide +kernel

private def box27686_29_gram2507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2507_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1))).map Grid.toRows)
private def box27686_29_gram2507_run32 : Option (Grid 12) := box27686_29_gram2507_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2507_run32_eq : (box27686_29_gram2507_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1)) = box27686_29_gram2507_run32 := by decide +kernel

private def box27686_29_gram2507_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2507_run32.bind (run row27686Orientation.signs 15 0x409884a798b687a3a382873296718261862186b996b898b661a596718261))).map Grid.toRows)
private def box27686_29_gram2507_run64 : Option (Grid 12) := box27686_29_gram2507_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2507_run64_eq : (box27686_29_gram2507_run32.bind (run row27686Orientation.signs 15 0x409884a798b687a3a382873296718261862186b996b898b661a596718261)) = box27686_29_gram2507_run64 := by decide +kernel

private theorem box27686_29_gram2507_run : box27686_29_gram2506_left.bind (run row27686Orientation.signs 79 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1a621984084a761a584938193a6537653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a37153717031) = box27686_29_gram2507_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1a621984084a761a584938193a6537653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a37153717031 box27686_29_gram2507_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1 box27686_29_gram2507_run32_eq (box27686_29_gram2507_run64_eq))

def box27686_29_gram2507 : Tree 12 := .close 79 0x409884a798b687a3a382873296718261862186b996b898b661a596718261a62186217621984086b961a596718471a6217621617581937621984061a58471a62161a5a62161a581938073a621984061a587a18471a62184a761a5819387a1a621984084a761a584938193a6537653635287a1984097408493a27382735273217380739143904340313270984084a743a787a380a3a0736372a37153717031
private theorem box27686_29_gram2507_checked : box27686_29_gram2507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2506_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2507_run (by decide +kernel)

private def box27686_29_gram2508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2506_right.bind (run row27686Orientation.signs 20 0x84718193984084932173807391439043503140313270984084a743a787a380a3a073a37153717031))).map Grid.toRows)
private def box27686_29_gram2508_run0 : Option (Grid 12) := box27686_29_gram2508_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2508_run0_eq : (box27686_29_gram2506_right.bind (run row27686Orientation.signs 20 0x84718193984084932173807391439043503140313270984084a743a787a380a3a073a37153717031)) = box27686_29_gram2508_run0 := by decide +kernel

private theorem box27686_29_gram2508_run : box27686_29_gram2506_right.bind (run row27686Orientation.signs 20 0x84718193984084932173807391439043503140313270984084a743a787a380a3a073a37153717031) = box27686_29_gram2508_run0 :=
  box27686_29_gram2508_run0_eq

private def box27686_29_gram2508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2508_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2508_left : Option (Grid 12) := box27686_29_gram2508_leftRows.map Grid.ofRows
private theorem box27686_29_gram2508_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2508_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2508_left := by decide +kernel

private def box27686_29_gram2508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2508_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2508_right : Option (Grid 12) := box27686_29_gram2508_rightRows.map Grid.ofRows
private theorem box27686_29_gram2508_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2508_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2508_right := by decide +kernel

private def box27686_29_gram2509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2508_left.bind (run row27686Orientation.signs 32 0x218661a52165a68261828261a621862186b996b896756175819397838273984387a184a19671957186217621974061a581939783a2738273a65376539843914363528471537132a043a787a38193527375a182a1a471a371a0519840))).map Grid.toRows)
private def box27686_29_gram2509_run0 : Option (Grid 12) := box27686_29_gram2509_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2509_run0_eq : (box27686_29_gram2508_left.bind (run row27686Orientation.signs 32 0x218661a52165a68261828261a621862186b996b896756175819397838273984387a184a19671957186217621974061a581939783a2738273a65376539843914363528471537132a043a787a38193527375a182a1a471a371a0519840)) = box27686_29_gram2509_run0 := by decide +kernel

private def box27686_29_gram2509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2509_run0.bind (run row27686Orientation.signs 14 0x218661a52165a68261828261a621862186b996b89675617581939783))).map Grid.toRows)
private def box27686_29_gram2509_run32 : Option (Grid 12) := box27686_29_gram2509_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2509_run32_eq : (box27686_29_gram2509_run0.bind (run row27686Orientation.signs 14 0x218661a52165a68261828261a621862186b996b89675617581939783)) = box27686_29_gram2509_run32 := by decide +kernel

private theorem box27686_29_gram2509_run : box27686_29_gram2508_left.bind (run row27686Orientation.signs 46 0x218661a52165a68261828261a621862186b996b896756175819397838273984387a184a19671957186217621974061a581939783a2738273a65376539843914363528471537132a043a787a38193527375a182a1a471a371a0519840) = box27686_29_gram2509_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x218661a52165a68261828261a621862186b996b896756175819397838273984387a184a19671957186217621974061a581939783a2738273a65376539843914363528471537132a043a787a38193527375a182a1a471a371a0519840 box27686_29_gram2509_run0_eq (box27686_29_gram2509_run32_eq)

def box27686_29_gram2509 : Tree 12 := .close 46 0x218661a52165a68261828261a621862186b996b896756175819397838273984387a184a19671957186217621974061a581939783a2738273a65376539843914363528471537132a043a787a38193527375a182a1a471a371a0519840
private theorem box27686_29_gram2509_checked : box27686_29_gram2509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2508_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2509_run (by decide +kernel)

private def box27686_29_gram2510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2508_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661758193967186217621984061a58193807387a184719741a6219840974061a584938193a27382738073a6537653984391439043635284715371403132a043a787a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2510_run0 : Option (Grid 12) := box27686_29_gram2510_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2510_run0_eq : (box27686_29_gram2508_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b898b661758193967186217621984061a58193807387a184719741a6219840974061a584938193a27382738073a6537653984391439043635284715371403132a043a787a3527375a182a1a471a371a051)) = box27686_29_gram2510_run0 := by decide +kernel

private def box27686_29_gram2510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2510_run0.bind (run row27686Orientation.signs 16 0x60828072607276816081826186b996b898b661758193967186217621984061a5))).map Grid.toRows)
private def box27686_29_gram2510_run32 : Option (Grid 12) := box27686_29_gram2510_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2510_run32_eq : (box27686_29_gram2510_run0.bind (run row27686Orientation.signs 16 0x60828072607276816081826186b996b898b661758193967186217621984061a5)) = box27686_29_gram2510_run32 := by decide +kernel

private theorem box27686_29_gram2510_run : box27686_29_gram2508_right.bind (run row27686Orientation.signs 48 0x60828072607276816081826186b996b898b661758193967186217621984061a58193807387a184719741a6219840974061a584938193a27382738073a6537653984391439043635284715371403132a043a787a3527375a182a1a471a371a051) = box27686_29_gram2510_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x60828072607276816081826186b996b898b661758193967186217621984061a58193807387a184719741a6219840974061a584938193a27382738073a6537653984391439043635284715371403132a043a787a3527375a182a1a471a371a051 box27686_29_gram2510_run0_eq (box27686_29_gram2510_run32_eq)

def box27686_29_gram2510 : Tree 12 := .close 48 0x60828072607276816081826186b996b898b661758193967186217621984061a58193807387a184719741a6219840974061a584938193a27382738073a6537653984391439043635284715371403132a043a787a3527375a182a1a471a371a051
private theorem box27686_29_gram2510_checked : box27686_29_gram2510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2508_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2510_run (by decide +kernel)

def box27686_29_gram2508 : Tree 12 := .split 20 0x84718193984084932173807391439043503140313270984084a743a787a380a3a073a37153717031 1 10 (136203488554297) box27686_29_gram2509 box27686_29_gram2510
private theorem box27686_29_gram2508_checked : box27686_29_gram2508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2506_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2508_run box27686_29_gram2508_left_eq box27686_29_gram2508_right_eq box27686_29_gram2509_checked box27686_29_gram2510_checked

def box27686_29_gram2506 : Tree 12 := .split 8 0x765363723270507375a1a47197317031 3 7 (62495161038212) box27686_29_gram2507 box27686_29_gram2508
private theorem box27686_29_gram2506_checked : box27686_29_gram2506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2505_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2506_run box27686_29_gram2506_left_eq box27686_29_gram2506_right_eq box27686_29_gram2507_checked box27686_29_gram2508_checked

private def box27686_29_gram2511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2505_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2511_run0 : Option (Grid 12) := box27686_29_gram2511_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2511_run0_eq : (box27686_29_gram2505_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031)) = box27686_29_gram2511_run0 := by decide +kernel

private theorem box27686_29_gram2511_run : box27686_29_gram2505_right.bind (run row27686Orientation.signs 7 0x6372327043a775a1a471a3717031) = box27686_29_gram2511_run0 :=
  box27686_29_gram2511_run0_eq

private def box27686_29_gram2511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2511_run0 0 0 3 7 (62495161038212) false).map Grid.toRows)
private def box27686_29_gram2511_left : Option (Grid 12) := box27686_29_gram2511_leftRows.map Grid.ofRows
private theorem box27686_29_gram2511_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2511_run0 0 0 3 7 (62495161038212) false = box27686_29_gram2511_left := by decide +kernel

private def box27686_29_gram2511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2511_run0 0 0 3 7 (62495161038212) true).map Grid.toRows)
private def box27686_29_gram2511_right : Option (Grid 12) := box27686_29_gram2511_rightRows.map Grid.ofRows
private theorem box27686_29_gram2511_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2511_run0 0 0 3 7 (62495161038212) true = box27686_29_gram2511_right := by decide +kernel

private def box27686_29_gram2512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2511_left.bind (run row27686Orientation.signs 23 0x7621617576216175762161a52173a653765391439043635297314031327043a787a352739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram2512_run0 : Option (Grid 12) := box27686_29_gram2512_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2512_run0_eq : (box27686_29_gram2511_left.bind (run row27686Orientation.signs 23 0x7621617576216175762161a52173a653765391439043635297314031327043a787a352739143a371537143717031)) = box27686_29_gram2512_run0 := by decide +kernel

private theorem box27686_29_gram2512_run : box27686_29_gram2511_left.bind (run row27686Orientation.signs 23 0x7621617576216175762161a52173a653765391439043635297314031327043a787a352739143a371537143717031) = box27686_29_gram2512_run0 :=
  box27686_29_gram2512_run0_eq

private def box27686_29_gram2512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2512_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2512_left : Option (Grid 12) := box27686_29_gram2512_leftRows.map Grid.ofRows
private theorem box27686_29_gram2512_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2512_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2512_left := by decide +kernel

private def box27686_29_gram2512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2512_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2512_right : Option (Grid 12) := box27686_29_gram2512_rightRows.map Grid.ofRows
private theorem box27686_29_gram2512_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2512_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2512_right := by decide +kernel

private def box27686_29_gram2513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2512_left.bind (run row27686Orientation.signs 23 0x96b898b69671973186217621984086b984938273817396718471984084a7617587a3807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2513_run0 : Option (Grid 12) := box27686_29_gram2513_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2513_run0_eq : (box27686_29_gram2512_left.bind (run row27686Orientation.signs 23 0x96b898b69671973186217621984086b984938273817396718471984084a7617587a3807387a175a182a1a471a371)) = box27686_29_gram2513_run0 := by decide +kernel

private theorem box27686_29_gram2513_run : box27686_29_gram2512_left.bind (run row27686Orientation.signs 23 0x96b898b69671973186217621984086b984938273817396718471984084a7617587a3807387a175a182a1a471a371) = box27686_29_gram2513_run0 :=
  box27686_29_gram2513_run0_eq

def box27686_29_gram2513 : Tree 12 := .close 23 0x96b898b69671973186217621984086b984938273817396718471984084a7617587a3807387a175a182a1a471a371
private theorem box27686_29_gram2513_checked : box27686_29_gram2513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2512_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2513_run (by decide +kernel)

private def box27686_29_gram2514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2512_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b69671973186217621984086b984a761a582738173807387a19671a6217621984084a7617587a3a2738173807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2514_run0 : Option (Grid 12) := box27686_29_gram2514_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2514_run0_eq : (box27686_29_gram2512_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b69671973186217621984086b984a761a582738173807387a19671a6217621984084a7617587a3a2738173807387a175a182a1a471a371)) = box27686_29_gram2514_run0 := by decide +kernel

private theorem box27686_29_gram2514_run : box27686_29_gram2512_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b69671973186217621984086b984a761a582738173807387a19671a6217621984084a7617587a3a2738173807387a175a182a1a471a371) = box27686_29_gram2514_run0 :=
  box27686_29_gram2514_run0_eq

def box27686_29_gram2514 : Tree 12 := .close 32 0x8162826186b996b898b69671973186217621984086b984a761a582738173807387a19671a6217621984084a7617587a3a2738173807387a175a182a1a471a371
private theorem box27686_29_gram2514_checked : box27686_29_gram2514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2512_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2514_run (by decide +kernel)

def box27686_29_gram2512 : Tree 12 := .split 23 0x7621617576216175762161a52173a653765391439043635297314031327043a787a352739143a371537143717031 1 10 (136203488554297) box27686_29_gram2513 box27686_29_gram2514
private theorem box27686_29_gram2512_checked : box27686_29_gram2512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2511_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2512_run box27686_29_gram2512_left_eq box27686_29_gram2512_right_eq box27686_29_gram2513_checked box27686_29_gram2514_checked

private def box27686_29_gram2515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2511_right.bind (run row27686Orientation.signs 30 0x84a76175807387a17621617576216175762161a59731a62161a5a27382732173a65376539143904363524031327043a787a35273a371537143717031))).map Grid.toRows)
private def box27686_29_gram2515_run0 : Option (Grid 12) := box27686_29_gram2515_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2515_run0_eq : (box27686_29_gram2511_right.bind (run row27686Orientation.signs 30 0x84a76175807387a17621617576216175762161a59731a62161a5a27382732173a65376539143904363524031327043a787a35273a371537143717031)) = box27686_29_gram2515_run0 := by decide +kernel

private theorem box27686_29_gram2515_run : box27686_29_gram2511_right.bind (run row27686Orientation.signs 30 0x84a76175807387a17621617576216175762161a59731a62161a5a27382732173a65376539143904363524031327043a787a35273a371537143717031) = box27686_29_gram2515_run0 :=
  box27686_29_gram2515_run0_eq

private def box27686_29_gram2515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2515_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2515_left : Option (Grid 12) := box27686_29_gram2515_leftRows.map Grid.ofRows
private theorem box27686_29_gram2515_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2515_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2515_left := by decide +kernel

private def box27686_29_gram2515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2515_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2515_right : Option (Grid 12) := box27686_29_gram2515_rightRows.map Grid.ofRows
private theorem box27686_29_gram2515_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2515_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2515_right := by decide +kernel

private def box27686_29_gram2516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2515_left.bind (run row27686Orientation.signs 27 0x862186b996b898b681938273984391439671847186217621984086b984a743a7617587a382a38193a27375a182a19671a471a3719840))).map Grid.toRows)
private def box27686_29_gram2516_run0 : Option (Grid 12) := box27686_29_gram2516_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2516_run0_eq : (box27686_29_gram2515_left.bind (run row27686Orientation.signs 27 0x862186b996b898b681938273984391439671847186217621984086b984a743a7617587a382a38193a27375a182a19671a471a3719840)) = box27686_29_gram2516_run0 := by decide +kernel

private theorem box27686_29_gram2516_run : box27686_29_gram2515_left.bind (run row27686Orientation.signs 27 0x862186b996b898b681938273984391439671847186217621984086b984a743a7617587a382a38193a27375a182a19671a471a3719840) = box27686_29_gram2516_run0 :=
  box27686_29_gram2516_run0_eq

def box27686_29_gram2516 : Tree 12 := .close 27 0x862186b996b898b681938273984391439671847186217621984086b984a743a7617587a382a38193a27375a182a19671a471a3719840
private theorem box27686_29_gram2516_checked : box27686_29_gram2516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2515_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2516_run (by decide +kernel)

private def box27686_29_gram2517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2515_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b984a798b661758193827380739143904387a19671403186217621984086b984a743a7617587a3817387a175a182a19671a471a3719840))).map Grid.toRows)
private def box27686_29_gram2517_run0 : Option (Grid 12) := box27686_29_gram2517_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2517_run0_eq : (box27686_29_gram2515_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984086b984a798b661758193827380739143904387a19671403186217621984086b984a743a7617587a3817387a175a182a19671a471a3719840)) = box27686_29_gram2517_run0 := by decide +kernel

private def box27686_29_gram2517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2517_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_29_gram2517_run32 : Option (Grid 12) := box27686_29_gram2517_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2517_run32_eq : (box27686_29_gram2517_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_29_gram2517_run32 := by decide +kernel

private theorem box27686_29_gram2517_run : box27686_29_gram2515_right.bind (run row27686Orientation.signs 36 0x86b996b898b69671973186217621984086b984a798b661758193827380739143904387a19671403186217621984086b984a743a7617587a3817387a175a182a19671a471a3719840) = box27686_29_gram2517_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69671973186217621984086b984a798b661758193827380739143904387a19671403186217621984086b984a743a7617587a3817387a175a182a19671a471a3719840 box27686_29_gram2517_run0_eq (box27686_29_gram2517_run32_eq)

def box27686_29_gram2517 : Tree 12 := .close 36 0x86b996b898b69671973186217621984086b984a798b661758193827380739143904387a19671403186217621984086b984a743a7617587a3817387a175a182a19671a471a3719840
private theorem box27686_29_gram2517_checked : box27686_29_gram2517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2515_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2517_run (by decide +kernel)

def box27686_29_gram2515 : Tree 12 := .split 30 0x84a76175807387a17621617576216175762161a59731a62161a5a27382732173a65376539143904363524031327043a787a35273a371537143717031 1 10 (136203488554297) box27686_29_gram2516 box27686_29_gram2517
private theorem box27686_29_gram2515_checked : box27686_29_gram2515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2511_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2515_run box27686_29_gram2515_left_eq box27686_29_gram2515_right_eq box27686_29_gram2516_checked box27686_29_gram2517_checked

def box27686_29_gram2511 : Tree 12 := .split 7 0x6372327043a775a1a471a3717031 3 7 (62495161038212) box27686_29_gram2512 box27686_29_gram2515
private theorem box27686_29_gram2511_checked : box27686_29_gram2511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2505_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2511_run box27686_29_gram2511_left_eq box27686_29_gram2511_right_eq box27686_29_gram2512_checked box27686_29_gram2515_checked

def box27686_29_gram2505 : Tree 12 := .split 0 0x0 1 7 (-62419363790849) box27686_29_gram2506 box27686_29_gram2511
private theorem box27686_29_gram2505_checked : box27686_29_gram2505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2493_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2505_run box27686_29_gram2505_left_eq box27686_29_gram2505_right_eq box27686_29_gram2506_checked box27686_29_gram2511_checked

def box27686_29_gram2493 : Tree 12 := .split 0 0x0 1 10 (130578416770589) box27686_29_gram2494 box27686_29_gram2505
theorem box27686_29_gram2493_checked : box27686_29_gram2493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2469_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2493_run box27686_29_gram2493_left_eq box27686_29_gram2493_right_eq box27686_29_gram2494_checked box27686_29_gram2505_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
