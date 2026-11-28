module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Box14.Bounds

/-! # Gram checks for row 19567 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19567_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram0_right.bind (run row19567Orientation.signs 23 0x50218230213032102153321021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_14_gram8_run0 : Option (Grid 12) := box19567_14_gram8_run0Rows.map Grid.ofRows
private theorem box19567_14_gram8_run0_eq : (box19567_14_gram0_right.bind (run row19567Orientation.signs 23 0x50218230213032102153321021303210215321303210215321303210215321303210215321303210215321303210)) = box19567_14_gram8_run0 := by decide +kernel

private theorem box19567_14_gram8_run : box19567_14_gram0_right.bind (run row19567Orientation.signs 23 0x50218230213032102153321021303210215321303210215321303210215321303210215321303210215321303210) = box19567_14_gram8_run0 :=
  box19567_14_gram8_run0_eq

private def box19567_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram8_run0 0 0 3 4 (117249782644779) false).map Grid.toRows)
private def box19567_14_gram8_left : Option (Grid 12) := box19567_14_gram8_leftRows.map Grid.ofRows
private theorem box19567_14_gram8_left_eq : splitChild? row19567Orientation.signs box19567_14_gram8_run0 0 0 3 4 (117249782644779) false = box19567_14_gram8_left := by decide +kernel

private def box19567_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram8_run0 0 0 3 4 (117249782644779) true).map Grid.toRows)
private def box19567_14_gram8_right : Option (Grid 12) := box19567_14_gram8_rightRows.map Grid.ofRows
private theorem box19567_14_gram8_right_eq : splitChild? row19567Orientation.signs box19567_14_gram8_run0 0 0 3 4 (117249782644779) true = box19567_14_gram8_right := by decide +kernel

private theorem box19567_14_gram9_run : box19567_14_gram8_left.bind (run row19567Orientation.signs 0 0x0) = box19567_14_gram8_left :=
  run_from_zero row19567Orientation.signs 0 box19567_14_gram8_left

private def box19567_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram8_left 0 0 3 9 (164191656871557) false).map Grid.toRows)
private def box19567_14_gram9_left : Option (Grid 12) := box19567_14_gram9_leftRows.map Grid.ofRows
private theorem box19567_14_gram9_left_eq : splitChild? row19567Orientation.signs box19567_14_gram8_left 0 0 3 9 (164191656871557) false = box19567_14_gram9_left := by decide +kernel

private def box19567_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram8_left 0 0 3 9 (164191656871557) true).map Grid.toRows)
private def box19567_14_gram9_right : Option (Grid 12) := box19567_14_gram9_rightRows.map Grid.ofRows
private theorem box19567_14_gram9_right_eq : splitChild? row19567Orientation.signs box19567_14_gram8_left 0 0 3 9 (164191656871557) true = box19567_14_gram9_right := by decide +kernel

private def box19567_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram9_left.bind (run row19567Orientation.signs 1 0x9031))).map Grid.toRows)
private def box19567_14_gram10_run0 : Option (Grid 12) := box19567_14_gram10_run0Rows.map Grid.ofRows
private theorem box19567_14_gram10_run0_eq : (box19567_14_gram9_left.bind (run row19567Orientation.signs 1 0x9031)) = box19567_14_gram10_run0 := by decide +kernel

private theorem box19567_14_gram10_run : box19567_14_gram9_left.bind (run row19567Orientation.signs 1 0x9031) = box19567_14_gram10_run0 :=
  box19567_14_gram10_run0_eq

private def box19567_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram10_run0 0 0 3 4 (74983650737726) false).map Grid.toRows)
private def box19567_14_gram10_left : Option (Grid 12) := box19567_14_gram10_leftRows.map Grid.ofRows
private theorem box19567_14_gram10_left_eq : splitChild? row19567Orientation.signs box19567_14_gram10_run0 0 0 3 4 (74983650737726) false = box19567_14_gram10_left := by decide +kernel

private def box19567_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram10_run0 0 0 3 4 (74983650737726) true).map Grid.toRows)
private def box19567_14_gram10_right : Option (Grid 12) := box19567_14_gram10_rightRows.map Grid.ofRows
private theorem box19567_14_gram10_right_eq : splitChild? row19567Orientation.signs box19567_14_gram10_run0 0 0 3 4 (74983650737726) true = box19567_14_gram10_right := by decide +kernel

private def box19567_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram10_left.bind (run row19567Orientation.signs 8 0xa041a294a19492439143814354325431))).map Grid.toRows)
private def box19567_14_gram11_run0 : Option (Grid 12) := box19567_14_gram11_run0Rows.map Grid.ofRows
private theorem box19567_14_gram11_run0_eq : (box19567_14_gram10_left.bind (run row19567Orientation.signs 8 0xa041a294a19492439143814354325431)) = box19567_14_gram11_run0 := by decide +kernel

private theorem box19567_14_gram11_run : box19567_14_gram10_left.bind (run row19567Orientation.signs 8 0xa041a294a19492439143814354325431) = box19567_14_gram11_run0 :=
  box19567_14_gram11_run0_eq

private def box19567_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram11_run0 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box19567_14_gram11_left : Option (Grid 12) := box19567_14_gram11_leftRows.map Grid.ofRows
private theorem box19567_14_gram11_left_eq : splitChild? row19567Orientation.signs box19567_14_gram11_run0 0 0 3 9 (141622774436082) false = box19567_14_gram11_left := by decide +kernel

private def box19567_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram11_run0 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box19567_14_gram11_right : Option (Grid 12) := box19567_14_gram11_rightRows.map Grid.ofRows
private theorem box19567_14_gram11_right_eq : splitChild? row19567Orientation.signs box19567_14_gram11_run0 0 0 3 9 (141622774436082) true = box19567_14_gram11_right := by decide +kernel

private def box19567_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram11_left.bind (run row19567Orientation.signs 27 0x70a990a8a09870a39783a873a39887b3a873a398b3a7a873a398a873a89087b38043a042b3a7a296a894a394a0948493924390434051))).map Grid.toRows)
private def box19567_14_gram12_run0 : Option (Grid 12) := box19567_14_gram12_run0Rows.map Grid.ofRows
private theorem box19567_14_gram12_run0_eq : (box19567_14_gram11_left.bind (run row19567Orientation.signs 27 0x70a990a8a09870a39783a873a39887b3a873a398b3a7a873a398a873a89087b38043a042b3a7a296a894a394a0948493924390434051)) = box19567_14_gram12_run0 := by decide +kernel

private theorem box19567_14_gram12_run : box19567_14_gram11_left.bind (run row19567Orientation.signs 27 0x70a990a8a09870a39783a873a39887b3a873a398b3a7a873a398a873a89087b38043a042b3a7a296a894a394a0948493924390434051) = box19567_14_gram12_run0 :=
  box19567_14_gram12_run0_eq

def box19567_14_gram12 : Tree 12 := .close 27 0x70a990a8a09870a39783a873a39887b3a873a398b3a7a873a398a873a89087b38043a042b3a7a296a894a394a0948493924390434051
private theorem box19567_14_gram12_checked : box19567_14_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram12_run (by decide +kernel)

private def box19567_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram11_right.bind (run row19567Orientation.signs 23 0xa19791a4a194978397a1876176a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143))).map Grid.toRows)
private def box19567_14_gram13_run0 : Option (Grid 12) := box19567_14_gram13_run0Rows.map Grid.ofRows
private theorem box19567_14_gram13_run0_eq : (box19567_14_gram11_right.bind (run row19567Orientation.signs 23 0xa19791a4a194978397a1876176a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143)) = box19567_14_gram13_run0 := by decide +kernel

private theorem box19567_14_gram13_run : box19567_14_gram11_right.bind (run row19567Orientation.signs 23 0xa19791a4a194978397a1876176a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143) = box19567_14_gram13_run0 :=
  box19567_14_gram13_run0_eq

def box19567_14_gram13 : Tree 12 := .close 23 0xa19791a4a194978397a1876176a991a7a19797649783748376a176a487b374a1b3a78694a394a194849381939143
private theorem box19567_14_gram13_checked : box19567_14_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram13_run (by decide +kernel)

def box19567_14_gram11 : Tree 12 := .split 8 0xa041a294a19492439143814354325431 3 9 (141622774436082) box19567_14_gram12 box19567_14_gram13
private theorem box19567_14_gram11_checked : box19567_14_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram11_run box19567_14_gram11_left_eq box19567_14_gram11_right_eq box19567_14_gram12_checked box19567_14_gram13_checked

private def box19567_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram10_right.bind (run row19567Orientation.signs 4 0xa2949243a0414031))).map Grid.toRows)
private def box19567_14_gram14_run0 : Option (Grid 12) := box19567_14_gram14_run0Rows.map Grid.ofRows
private theorem box19567_14_gram14_run0_eq : (box19567_14_gram10_right.bind (run row19567Orientation.signs 4 0xa2949243a0414031)) = box19567_14_gram14_run0 := by decide +kernel

private theorem box19567_14_gram14_run : box19567_14_gram10_right.bind (run row19567Orientation.signs 4 0xa2949243a0414031) = box19567_14_gram14_run0 :=
  box19567_14_gram14_run0_eq

private def box19567_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram14_run0 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box19567_14_gram14_left : Option (Grid 12) := box19567_14_gram14_leftRows.map Grid.ofRows
private theorem box19567_14_gram14_left_eq : splitChild? row19567Orientation.signs box19567_14_gram14_run0 0 0 3 9 (141622774436082) false = box19567_14_gram14_left := by decide +kernel

private def box19567_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram14_run0 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box19567_14_gram14_right : Option (Grid 12) := box19567_14_gram14_rightRows.map Grid.ofRows
private theorem box19567_14_gram14_right_eq : splitChild? row19567Orientation.signs box19567_14_gram14_run0 0 0 3 9 (141622774436082) true = box19567_14_gram14_right := by decide +kernel

private def box19567_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram14_left.bind (run row19567Orientation.signs 6 0x605250315361a89463948493))).map Grid.toRows)
private def box19567_14_gram15_run0 : Option (Grid 12) := box19567_14_gram15_run0Rows.map Grid.ofRows
private theorem box19567_14_gram15_run0_eq : (box19567_14_gram14_left.bind (run row19567Orientation.signs 6 0x605250315361a89463948493)) = box19567_14_gram15_run0 := by decide +kernel

private theorem box19567_14_gram15_run : box19567_14_gram14_left.bind (run row19567Orientation.signs 6 0x605250315361a89463948493) = box19567_14_gram15_run0 :=
  box19567_14_gram15_run0_eq

private def box19567_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram15_run0 0 0 3 4 (96116716691252) false).map Grid.toRows)
private def box19567_14_gram15_left : Option (Grid 12) := box19567_14_gram15_leftRows.map Grid.ofRows
private theorem box19567_14_gram15_left_eq : splitChild? row19567Orientation.signs box19567_14_gram15_run0 0 0 3 4 (96116716691252) false = box19567_14_gram15_left := by decide +kernel

private def box19567_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram15_run0 0 0 3 4 (96116716691252) true).map Grid.toRows)
private def box19567_14_gram15_right : Option (Grid 12) := box19567_14_gram15_rightRows.map Grid.ofRows
private theorem box19567_14_gram15_right_eq : splitChild? row19567Orientation.signs box19567_14_gram15_run0 0 0 3 4 (96116716691252) true = box19567_14_gram15_right := by decide +kernel

private def box19567_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram15_left.bind (run row19567Orientation.signs 22 0x71a4a16474838753615385435362653254325361849032404296639461948493924391439043536240313240))).map Grid.toRows)
private def box19567_14_gram16_run0 : Option (Grid 12) := box19567_14_gram16_run0Rows.map Grid.ofRows
private theorem box19567_14_gram16_run0_eq : (box19567_14_gram15_left.bind (run row19567Orientation.signs 22 0x71a4a16474838753615385435362653254325361849032404296639461948493924391439043536240313240)) = box19567_14_gram16_run0 := by decide +kernel

private theorem box19567_14_gram16_run : box19567_14_gram15_left.bind (run row19567Orientation.signs 22 0x71a4a16474838753615385435362653254325361849032404296639461948493924391439043536240313240) = box19567_14_gram16_run0 :=
  box19567_14_gram16_run0_eq

def box19567_14_gram16 : Tree 12 := .close 22 0x71a4a16474838753615385435362653254325361849032404296639461948493924391439043536240313240
private theorem box19567_14_gram16_checked : box19567_14_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram16_run (by decide +kernel)

private def box19567_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram15_right.bind (run row19567Orientation.signs 25 0xa098a87387538543804353629062a042653253615431a89084903240a296a39463946194a094609492439143904340313240))).map Grid.toRows)
private def box19567_14_gram17_run0 : Option (Grid 12) := box19567_14_gram17_run0Rows.map Grid.ofRows
private theorem box19567_14_gram17_run0_eq : (box19567_14_gram15_right.bind (run row19567Orientation.signs 25 0xa098a87387538543804353629062a042653253615431a89084903240a296a39463946194a094609492439143904340313240)) = box19567_14_gram17_run0 := by decide +kernel

private theorem box19567_14_gram17_run : box19567_14_gram15_right.bind (run row19567Orientation.signs 25 0xa098a87387538543804353629062a042653253615431a89084903240a296a39463946194a094609492439143904340313240) = box19567_14_gram17_run0 :=
  box19567_14_gram17_run0_eq

def box19567_14_gram17 : Tree 12 := .close 25 0xa098a87387538543804353629062a042653253615431a89084903240a296a39463946194a094609492439143904340313240
private theorem box19567_14_gram17_checked : box19567_14_gram17.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram17_run (by decide +kernel)

def box19567_14_gram15 : Tree 12 := .split 6 0x605250315361a89463948493 3 4 (96116716691252) box19567_14_gram16 box19567_14_gram17
private theorem box19567_14_gram15_checked : box19567_14_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram15_run box19567_14_gram15_left_eq box19567_14_gram15_right_eq box19567_14_gram16_checked box19567_14_gram17_checked

private def box19567_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493))).map Grid.toRows)
private def box19567_14_gram18_run0 : Option (Grid 12) := box19567_14_gram18_run0Rows.map Grid.ofRows
private theorem box19567_14_gram18_run0_eq : (box19567_14_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493)) = box19567_14_gram18_run0 := by decide +kernel

private theorem box19567_14_gram18_run : box19567_14_gram14_right.bind (run row19567Orientation.signs 2 0xa8948493) = box19567_14_gram18_run0 :=
  box19567_14_gram18_run0_eq

private def box19567_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram18_run0 0 0 3 4 (96116716691252) false).map Grid.toRows)
private def box19567_14_gram18_left : Option (Grid 12) := box19567_14_gram18_leftRows.map Grid.ofRows
private theorem box19567_14_gram18_left_eq : splitChild? row19567Orientation.signs box19567_14_gram18_run0 0 0 3 4 (96116716691252) false = box19567_14_gram18_left := by decide +kernel

private def box19567_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram18_run0 0 0 3 4 (96116716691252) true).map Grid.toRows)
private def box19567_14_gram18_right : Option (Grid 12) := box19567_14_gram18_rightRows.map Grid.ofRows
private theorem box19567_14_gram18_right_eq : splitChild? row19567Orientation.signs box19567_14_gram18_run0 0 0 3 4 (96116716691252) true = box19567_14_gram18_right := by decide +kernel

private def box19567_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram18_left.bind (run row19567Orientation.signs 17 0x90a8a8738753854353625361a89084903240a3946394a09490438043543240313240))).map Grid.toRows)
private def box19567_14_gram19_run0 : Option (Grid 12) := box19567_14_gram19_run0Rows.map Grid.ofRows
private theorem box19567_14_gram19_run0_eq : (box19567_14_gram18_left.bind (run row19567Orientation.signs 17 0x90a8a8738753854353625361a89084903240a3946394a09490438043543240313240)) = box19567_14_gram19_run0 := by decide +kernel

private theorem box19567_14_gram19_run : box19567_14_gram18_left.bind (run row19567Orientation.signs 17 0x90a8a8738753854353625361a89084903240a3946394a09490438043543240313240) = box19567_14_gram19_run0 :=
  box19567_14_gram19_run0_eq

def box19567_14_gram19 : Tree 12 := .close 17 0x90a8a8738753854353625361a89084903240a3946394a09490438043543240313240
private theorem box19567_14_gram19_checked : box19567_14_gram19.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram19_run (by decide +kernel)

private def box19567_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram18_right.bind (run row19567Orientation.signs 12 0xa098a084a8738731a890a394a09484938193914390438043))).map Grid.toRows)
private def box19567_14_gram20_run0 : Option (Grid 12) := box19567_14_gram20_run0Rows.map Grid.ofRows
private theorem box19567_14_gram20_run0_eq : (box19567_14_gram18_right.bind (run row19567Orientation.signs 12 0xa098a084a8738731a890a394a09484938193914390438043)) = box19567_14_gram20_run0 := by decide +kernel

private theorem box19567_14_gram20_run : box19567_14_gram18_right.bind (run row19567Orientation.signs 12 0xa098a084a8738731a890a394a09484938193914390438043) = box19567_14_gram20_run0 :=
  box19567_14_gram20_run0_eq

def box19567_14_gram20 : Tree 12 := .close 12 0xa098a084a8738731a890a394a09484938193914390438043
private theorem box19567_14_gram20_checked : box19567_14_gram20.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram20_run (by decide +kernel)

def box19567_14_gram18 : Tree 12 := .split 2 0xa8948493 3 4 (96116716691252) box19567_14_gram19 box19567_14_gram20
private theorem box19567_14_gram18_checked : box19567_14_gram18.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram18_run box19567_14_gram18_left_eq box19567_14_gram18_right_eq box19567_14_gram19_checked box19567_14_gram20_checked

def box19567_14_gram14 : Tree 12 := .split 4 0xa2949243a0414031 3 9 (141622774436082) box19567_14_gram15 box19567_14_gram18
private theorem box19567_14_gram14_checked : box19567_14_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram14_run box19567_14_gram14_left_eq box19567_14_gram14_right_eq box19567_14_gram15_checked box19567_14_gram18_checked

def box19567_14_gram10 : Tree 12 := .split 1 0x9031 3 4 (74983650737726) box19567_14_gram11 box19567_14_gram14
private theorem box19567_14_gram10_checked : box19567_14_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram10_run box19567_14_gram10_left_eq box19567_14_gram10_right_eq box19567_14_gram11_checked box19567_14_gram14_checked

private def box19567_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram9_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_14_gram21_run0 : Option (Grid 12) := box19567_14_gram21_run0Rows.map Grid.ofRows
private theorem box19567_14_gram21_run0_eq : (box19567_14_gram9_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_14_gram21_run0 := by decide +kernel

private theorem box19567_14_gram21_run : box19567_14_gram9_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_14_gram21_run0 :=
  box19567_14_gram21_run0_eq

private def box19567_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram21_run0 0 0 3 4 (74983650737726) false).map Grid.toRows)
private def box19567_14_gram21_left : Option (Grid 12) := box19567_14_gram21_leftRows.map Grid.ofRows
private theorem box19567_14_gram21_left_eq : splitChild? row19567Orientation.signs box19567_14_gram21_run0 0 0 3 4 (74983650737726) false = box19567_14_gram21_left := by decide +kernel

private def box19567_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram21_run0 0 0 3 4 (74983650737726) true).map Grid.toRows)
private def box19567_14_gram21_right : Option (Grid 12) := box19567_14_gram21_rightRows.map Grid.ofRows
private theorem box19567_14_gram21_right_eq : splitChild? row19567Orientation.signs box19567_14_gram21_run0 0 0 3 4 (74983650737726) true = box19567_14_gram21_right := by decide +kernel

private def box19567_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram21_left.bind (run row19567Orientation.signs 32 0x91a7a197978397a1876171a986949783876184908694804397a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431))).map Grid.toRows)
private def box19567_14_gram22_run0 : Option (Grid 12) := box19567_14_gram22_run0Rows.map Grid.ofRows
private theorem box19567_14_gram22_run0_eq : (box19567_14_gram21_left.bind (run row19567Orientation.signs 32 0x91a7a197978397a1876171a986949783876184908694804397a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431)) = box19567_14_gram22_run0 := by decide +kernel

private def box19567_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram22_run0.bind (run row19567Orientation.signs 1 0x91a7))).map Grid.toRows)
private def box19567_14_gram22_run32 : Option (Grid 12) := box19567_14_gram22_run32Rows.map Grid.ofRows
private theorem box19567_14_gram22_run32_eq : (box19567_14_gram22_run0.bind (run row19567Orientation.signs 1 0x91a7)) = box19567_14_gram22_run32 := by decide +kernel

private theorem box19567_14_gram22_run : box19567_14_gram21_left.bind (run row19567Orientation.signs 33 0x91a7a197978397a1876171a986949783876184908694804397a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431) = box19567_14_gram22_run32 :=
  run_from_eq row19567Orientation.signs 32 1 0x91a7a197978397a1876171a986949783876184908694804397a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431 box19567_14_gram22_run0_eq (box19567_14_gram22_run32_eq)

def box19567_14_gram22 : Tree 12 := .close 33 0x91a7a197978397a1876171a986949783876184908694804397a184909764804376a14051849076a4978374a1546140519031a1946194914381439043543284315431
private theorem box19567_14_gram22_checked : box19567_14_gram22.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram22_run (by decide +kernel)

private def box19567_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box19567_14_gram23_run0 : Option (Grid 12) := box19567_14_gram23_run0Rows.map Grid.ofRows
private theorem box19567_14_gram23_run0_eq : (box19567_14_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031)) = box19567_14_gram23_run0 := by decide +kernel

private theorem box19567_14_gram23_run : box19567_14_gram21_right.bind (run row19567Orientation.signs 2 0xa0414031) = box19567_14_gram23_run0 :=
  box19567_14_gram23_run0_eq

private def box19567_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram23_run0 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box19567_14_gram23_left : Option (Grid 12) := box19567_14_gram23_leftRows.map Grid.ofRows
private theorem box19567_14_gram23_left_eq : splitChild? row19567Orientation.signs box19567_14_gram23_run0 0 0 3 9 (186760539307031) false = box19567_14_gram23_left := by decide +kernel

private def box19567_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram23_run0 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box19567_14_gram23_right : Option (Grid 12) := box19567_14_gram23_rightRows.map Grid.ofRows
private theorem box19567_14_gram23_right_eq : splitChild? row19567Orientation.signs box19567_14_gram23_run0 0 0 3 9 (186760539307031) true = box19567_14_gram23_right := by decide +kernel

private def box19567_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031))).map Grid.toRows)
private def box19567_14_gram24_run0 : Option (Grid 12) := box19567_14_gram24_run0Rows.map Grid.ofRows
private theorem box19567_14_gram24_run0_eq : (box19567_14_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031)) = box19567_14_gram24_run0 := by decide +kernel

private theorem box19567_14_gram24_run : box19567_14_gram23_left.bind (run row19567Orientation.signs 3 0xa89484939031) = box19567_14_gram24_run0 :=
  box19567_14_gram24_run0_eq

private def box19567_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram24_run0 0 0 3 4 (96116716691252) false).map Grid.toRows)
private def box19567_14_gram24_left : Option (Grid 12) := box19567_14_gram24_leftRows.map Grid.ofRows
private theorem box19567_14_gram24_left_eq : splitChild? row19567Orientation.signs box19567_14_gram24_run0 0 0 3 4 (96116716691252) false = box19567_14_gram24_left := by decide +kernel

private def box19567_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram24_run0 0 0 3 4 (96116716691252) true).map Grid.toRows)
private def box19567_14_gram24_right : Option (Grid 12) := box19567_14_gram24_rightRows.map Grid.ofRows
private theorem box19567_14_gram24_right_eq : splitChild? row19567Orientation.signs box19567_14_gram24_run0 0 0 3 4 (96116716691252) true = box19567_14_gram24_right := by decide +kernel

private def box19567_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram24_left.bind (run row19567Orientation.signs 27 0xa19791a4a1849783a873814397a197a087a0849090a870a39783a873875385435432a89084903240a394a194a0949143904380434031))).map Grid.toRows)
private def box19567_14_gram25_run0 : Option (Grid 12) := box19567_14_gram25_run0Rows.map Grid.ofRows
private theorem box19567_14_gram25_run0_eq : (box19567_14_gram24_left.bind (run row19567Orientation.signs 27 0xa19791a4a1849783a873814397a197a087a0849090a870a39783a873875385435432a89084903240a394a194a0949143904380434031)) = box19567_14_gram25_run0 := by decide +kernel

private theorem box19567_14_gram25_run : box19567_14_gram24_left.bind (run row19567Orientation.signs 27 0xa19791a4a1849783a873814397a197a087a0849090a870a39783a873875385435432a89084903240a394a194a0949143904380434031) = box19567_14_gram25_run0 :=
  box19567_14_gram25_run0_eq

def box19567_14_gram25 : Tree 12 := .close 27 0xa19791a4a1849783a873814397a197a087a0849090a870a39783a873875385435432a89084903240a394a194a0949143904380434031
private theorem box19567_14_gram25_checked : box19567_14_gram25.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram25_run (by decide +kernel)

private def box19567_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram24_right.bind (run row19567Orientation.signs 9 0x83a9a398a8738731a890a394a09481439043))).map Grid.toRows)
private def box19567_14_gram26_run0 : Option (Grid 12) := box19567_14_gram26_run0Rows.map Grid.ofRows
private theorem box19567_14_gram26_run0_eq : (box19567_14_gram24_right.bind (run row19567Orientation.signs 9 0x83a9a398a8738731a890a394a09481439043)) = box19567_14_gram26_run0 := by decide +kernel

private theorem box19567_14_gram26_run : box19567_14_gram24_right.bind (run row19567Orientation.signs 9 0x83a9a398a8738731a890a394a09481439043) = box19567_14_gram26_run0 :=
  box19567_14_gram26_run0_eq

def box19567_14_gram26 : Tree 12 := .close 9 0x83a9a398a8738731a890a394a09481439043
private theorem box19567_14_gram26_checked : box19567_14_gram26.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram26_run (by decide +kernel)

def box19567_14_gram24 : Tree 12 := .split 3 0xa89484939031 3 4 (96116716691252) box19567_14_gram25 box19567_14_gram26
private theorem box19567_14_gram24_checked : box19567_14_gram24.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram24_run box19567_14_gram24_left_eq box19567_14_gram24_right_eq box19567_14_gram25_checked box19567_14_gram26_checked

private def box19567_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram23_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031))).map Grid.toRows)
private def box19567_14_gram27_run0 : Option (Grid 12) := box19567_14_gram27_run0Rows.map Grid.ofRows
private theorem box19567_14_gram27_run0_eq : (box19567_14_gram23_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031)) = box19567_14_gram27_run0 := by decide +kernel

private theorem box19567_14_gram27_run : box19567_14_gram23_right.bind (run row19567Orientation.signs 6 0x76a474a1a194849391439031) = box19567_14_gram27_run0 :=
  box19567_14_gram27_run0_eq

private def box19567_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram27_run0 0 0 3 4 (96116716691252) false).map Grid.toRows)
private def box19567_14_gram27_left : Option (Grid 12) := box19567_14_gram27_leftRows.map Grid.ofRows
private theorem box19567_14_gram27_left_eq : splitChild? row19567Orientation.signs box19567_14_gram27_run0 0 0 3 4 (96116716691252) false = box19567_14_gram27_left := by decide +kernel

private def box19567_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram27_run0 0 0 3 4 (96116716691252) true).map Grid.toRows)
private def box19567_14_gram27_right : Option (Grid 12) := box19567_14_gram27_rightRows.map Grid.ofRows
private theorem box19567_14_gram27_right_eq : splitChild? row19567Orientation.signs box19567_14_gram27_run0 0 0 3 4 (96116716691252) true = box19567_14_gram27_right := by decide +kernel

private def box19567_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram27_left.bind (run row19567Orientation.signs 13 0x41a991a7a197978397a1876186949764978376a1a19491438143))).map Grid.toRows)
private def box19567_14_gram28_run0 : Option (Grid 12) := box19567_14_gram28_run0Rows.map Grid.ofRows
private theorem box19567_14_gram28_run0_eq : (box19567_14_gram27_left.bind (run row19567Orientation.signs 13 0x41a991a7a197978397a1876186949764978376a1a19491438143)) = box19567_14_gram28_run0 := by decide +kernel

private theorem box19567_14_gram28_run : box19567_14_gram27_left.bind (run row19567Orientation.signs 13 0x41a991a7a197978397a1876186949764978376a1a19491438143) = box19567_14_gram28_run0 :=
  box19567_14_gram28_run0_eq

def box19567_14_gram28 : Tree 12 := .close 13 0x41a991a7a197978397a1876186949764978376a1a19491438143
private theorem box19567_14_gram28_checked : box19567_14_gram28.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram28_run (by decide +kernel)

private def box19567_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram27_right.bind (run row19567Orientation.signs 32 0x704374a27032a271a261743172317031723071a970a991a7a197978397a17081876172612130a2968694976497837483726392438143214376a18490a260324076a46394a1946194a094609491439043804340317430))).map Grid.toRows)
private def box19567_14_gram29_run0 : Option (Grid 12) := box19567_14_gram29_run0Rows.map Grid.ofRows
private theorem box19567_14_gram29_run0_eq : (box19567_14_gram27_right.bind (run row19567Orientation.signs 32 0x704374a27032a271a261743172317031723071a970a991a7a197978397a17081876172612130a2968694976497837483726392438143214376a18490a260324076a46394a1946194a094609491439043804340317430)) = box19567_14_gram29_run0 := by decide +kernel

private def box19567_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram29_run0.bind (run row19567Orientation.signs 11 0x704374a27032a271a261743172317031723071a970a9))).map Grid.toRows)
private def box19567_14_gram29_run32 : Option (Grid 12) := box19567_14_gram29_run32Rows.map Grid.ofRows
private theorem box19567_14_gram29_run32_eq : (box19567_14_gram29_run0.bind (run row19567Orientation.signs 11 0x704374a27032a271a261743172317031723071a970a9)) = box19567_14_gram29_run32 := by decide +kernel

private theorem box19567_14_gram29_run : box19567_14_gram27_right.bind (run row19567Orientation.signs 43 0x704374a27032a271a261743172317031723071a970a991a7a197978397a17081876172612130a2968694976497837483726392438143214376a18490a260324076a46394a1946194a094609491439043804340317430) = box19567_14_gram29_run32 :=
  run_from_eq row19567Orientation.signs 32 11 0x704374a27032a271a261743172317031723071a970a991a7a197978397a17081876172612130a2968694976497837483726392438143214376a18490a260324076a46394a1946194a094609491439043804340317430 box19567_14_gram29_run0_eq (box19567_14_gram29_run32_eq)

def box19567_14_gram29 : Tree 12 := .close 43 0x704374a27032a271a261743172317031723071a970a991a7a197978397a17081876172612130a2968694976497837483726392438143214376a18490a260324076a46394a1946194a094609491439043804340317430
private theorem box19567_14_gram29_checked : box19567_14_gram29.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram29_run (by decide +kernel)

def box19567_14_gram27 : Tree 12 := .split 6 0x76a474a1a194849391439031 3 4 (96116716691252) box19567_14_gram28 box19567_14_gram29
private theorem box19567_14_gram27_checked : box19567_14_gram27.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram27_run box19567_14_gram27_left_eq box19567_14_gram27_right_eq box19567_14_gram28_checked box19567_14_gram29_checked

def box19567_14_gram23 : Tree 12 := .split 2 0xa0414031 3 9 (186760539307031) box19567_14_gram24 box19567_14_gram27
private theorem box19567_14_gram23_checked : box19567_14_gram23.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram23_run box19567_14_gram23_left_eq box19567_14_gram23_right_eq box19567_14_gram24_checked box19567_14_gram27_checked

def box19567_14_gram21 : Tree 12 := .split 2 0x81939143 3 4 (74983650737726) box19567_14_gram22 box19567_14_gram23
private theorem box19567_14_gram21_checked : box19567_14_gram21.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram21_run box19567_14_gram21_left_eq box19567_14_gram21_right_eq box19567_14_gram22_checked box19567_14_gram23_checked

def box19567_14_gram9 : Tree 12 := .split 0 0x0 3 9 (164191656871557) box19567_14_gram10 box19567_14_gram21
private theorem box19567_14_gram9_checked : box19567_14_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram9_run box19567_14_gram9_left_eq box19567_14_gram9_right_eq box19567_14_gram10_checked box19567_14_gram21_checked

private theorem box19567_14_gram30_run : box19567_14_gram8_right.bind (run row19567Orientation.signs 0 0x0) = box19567_14_gram8_right :=
  run_from_zero row19567Orientation.signs 0 box19567_14_gram8_right

private def box19567_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram8_right 0 0 3 9 (164191656871557) false).map Grid.toRows)
private def box19567_14_gram30_left : Option (Grid 12) := box19567_14_gram30_leftRows.map Grid.ofRows
private theorem box19567_14_gram30_left_eq : splitChild? row19567Orientation.signs box19567_14_gram8_right 0 0 3 9 (164191656871557) false = box19567_14_gram30_left := by decide +kernel

private def box19567_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram8_right 0 0 3 9 (164191656871557) true).map Grid.toRows)
private def box19567_14_gram30_right : Option (Grid 12) := box19567_14_gram30_rightRows.map Grid.ofRows
private theorem box19567_14_gram30_right_eq : splitChild? row19567Orientation.signs box19567_14_gram8_right 0 0 3 9 (164191656871557) true = box19567_14_gram30_right := by decide +kernel

private def box19567_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram30_left.bind (run row19567Orientation.signs 17 0xa296926492a491a4a174a264a2639031743063a963949143a0434231403143a9a394))).map Grid.toRows)
private def box19567_14_gram31_run0 : Option (Grid 12) := box19567_14_gram31_run0Rows.map Grid.ofRows
private theorem box19567_14_gram31_run0_eq : (box19567_14_gram30_left.bind (run row19567Orientation.signs 17 0xa296926492a491a4a174a264a2639031743063a963949143a0434231403143a9a394)) = box19567_14_gram31_run0 := by decide +kernel

private theorem box19567_14_gram31_run : box19567_14_gram30_left.bind (run row19567Orientation.signs 17 0xa296926492a491a4a174a264a2639031743063a963949143a0434231403143a9a394) = box19567_14_gram31_run0 :=
  box19567_14_gram31_run0_eq

private def box19567_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram31_run0 0 0 3 4 (147088916012254) false).map Grid.toRows)
private def box19567_14_gram31_left : Option (Grid 12) := box19567_14_gram31_leftRows.map Grid.ofRows
private theorem box19567_14_gram31_left_eq : splitChild? row19567Orientation.signs box19567_14_gram31_run0 0 0 3 4 (147088916012254) false = box19567_14_gram31_left := by decide +kernel

private def box19567_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram31_run0 0 0 3 4 (147088916012254) true).map Grid.toRows)
private def box19567_14_gram31_right : Option (Grid 12) := box19567_14_gram31_rightRows.map Grid.ofRows
private theorem box19567_14_gram31_right_eq : splitChild? row19567Orientation.signs box19567_14_gram31_run0 0 0 3 4 (147088916012254) true = box19567_14_gram31_right := by decide +kernel

private def box19567_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram31_left.bind (run row19567Orientation.signs 32 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a893975395629062605260426532a891a841423150213240213091a46094a1749264814321434231849032407430213090a4a1946194a094914390437043a04240313240))).map Grid.toRows)
private def box19567_14_gram32_run0 : Option (Grid 12) := box19567_14_gram32_run0Rows.map Grid.ofRows
private theorem box19567_14_gram32_run0_eq : (box19567_14_gram31_left.bind (run row19567Orientation.signs 32 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a893975395629062605260426532a891a841423150213240213091a46094a1749264814321434231849032407430213090a4a1946194a094914390437043a04240313240)) = box19567_14_gram32_run0 := by decide +kernel

private def box19567_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram32_run0.bind (run row19567Orientation.signs 32 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a8939753))).map Grid.toRows)
private def box19567_14_gram32_run32 : Option (Grid 12) := box19567_14_gram32_run32Rows.map Grid.ofRows
private theorem box19567_14_gram32_run32_eq : (box19567_14_gram32_run0.bind (run row19567Orientation.signs 32 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a8939753)) = box19567_14_gram32_run32 := by decide +kernel

private def box19567_14_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram32_run32.bind (run row19567Orientation.signs 32 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a04260428691423150218490))).map Grid.toRows)
private def box19567_14_gram32_run64 : Option (Grid 12) := box19567_14_gram32_run64Rows.map Grid.ofRows
private theorem box19567_14_gram32_run64_eq : (box19567_14_gram32_run32.bind (run row19567Orientation.signs 32 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a04260428691423150218490)) = box19567_14_gram32_run64 := by decide +kernel

private def box19567_14_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram32_run64.bind (run row19567Orientation.signs 26 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a2))).map Grid.toRows)
private def box19567_14_gram32_run96 : Option (Grid 12) := box19567_14_gram32_run96Rows.map Grid.ofRows
private theorem box19567_14_gram32_run96_eq : (box19567_14_gram32_run64.bind (run row19567Orientation.signs 26 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a2)) = box19567_14_gram32_run96 := by decide +kernel

private theorem box19567_14_gram32_run : box19567_14_gram31_left.bind (run row19567Orientation.signs 122 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a893975395629062605260426532a891a841423150213240213091a46094a1749264814321434231849032407430213090a4a1946194a094914390437043a04240313240) = box19567_14_gram32_run96 :=
  run_from_eq row19567Orientation.signs 32 90 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a893975395629062605260426532a891a841423150213240213091a46094a1749264814321434231849032407430213090a4a1946194a094914390437043a04240313240 box19567_14_gram32_run0_eq (run_from_eq row19567Orientation.signs 32 58 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a8939753 box19567_14_gram32_run32_eq (run_from_eq row19567Orientation.signs 32 26 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a04260428691423150218490 box19567_14_gram32_run64_eq (box19567_14_gram32_run96_eq)))

private def box19567_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram32_run96 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box19567_14_gram32_left : Option (Grid 12) := box19567_14_gram32_leftRows.map Grid.ofRows
private theorem box19567_14_gram32_left_eq : splitChild? row19567Orientation.signs box19567_14_gram32_run96 0 0 3 9 (141622774436082) false = box19567_14_gram32_left := by decide +kernel

private def box19567_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram32_run96 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box19567_14_gram32_right : Option (Grid 12) := box19567_14_gram32_rightRows.map Grid.ofRows
private theorem box19567_14_gram32_right_eq : splitChild? row19567Orientation.signs box19567_14_gram32_run96 0 0 3 9 (141622774436082) true = box19567_14_gram32_right := by decide +kernel

private def box19567_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram32_left.bind (run row19567Orientation.signs 22 0x4321213032a9a39797a676a4978374a287917691976172a9a296976492649783914374a28761423172302130))).map Grid.toRows)
private def box19567_14_gram33_run0 : Option (Grid 12) := box19567_14_gram33_run0Rows.map Grid.ofRows
private theorem box19567_14_gram33_run0_eq : (box19567_14_gram32_left.bind (run row19567Orientation.signs 22 0x4321213032a9a39797a676a4978374a287917691976172a9a296976492649783914374a28761423172302130)) = box19567_14_gram33_run0 := by decide +kernel

private theorem box19567_14_gram33_run : box19567_14_gram32_left.bind (run row19567Orientation.signs 22 0x4321213032a9a39797a676a4978374a287917691976172a9a296976492649783914374a28761423172302130) = box19567_14_gram33_run0 :=
  box19567_14_gram33_run0_eq

def box19567_14_gram33 : Tree 12 := .close 22 0x4321213032a9a39797a676a4978374a287917691976172a9a296976492649783914374a28761423172302130
private theorem box19567_14_gram33_checked : box19567_14_gram33.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram33_run (by decide +kernel)

private def box19567_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram32_right.bind (run row19567Orientation.signs 23 0x76a476a974a997a676a476949764978374a2876172a99783726386919761873176a4639461948193914374a27230))).map Grid.toRows)
private def box19567_14_gram34_run0 : Option (Grid 12) := box19567_14_gram34_run0Rows.map Grid.ofRows
private theorem box19567_14_gram34_run0_eq : (box19567_14_gram32_right.bind (run row19567Orientation.signs 23 0x76a476a974a997a676a476949764978374a2876172a99783726386919761873176a4639461948193914374a27230)) = box19567_14_gram34_run0 := by decide +kernel

private theorem box19567_14_gram34_run : box19567_14_gram32_right.bind (run row19567Orientation.signs 23 0x76a476a974a997a676a476949764978374a2876172a99783726386919761873176a4639461948193914374a27230) = box19567_14_gram34_run0 :=
  box19567_14_gram34_run0_eq

def box19567_14_gram34 : Tree 12 := .close 23 0x76a476a974a997a676a476949764978374a2876172a99783726386919761873176a4639461948193914374a27230
private theorem box19567_14_gram34_checked : box19567_14_gram34.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram34_run (by decide +kernel)

def box19567_14_gram32 : Tree 12 := .split 122 0x70a976a46194976497837253814374a290628691876184903240723070a9a29676a491a46194a1749764926497837253814374a290626052a04260428691876142315021849032407230213070a9a29676a491a46194a1749764926472538143214374a290626052a0426042869142315021849032407230213070a9a296926497837253814390626052a04260428731423150218490324021308143214390624231849032402130a29676a486a99264a893975395629062605260426532a891a841423150213240213091a46094a1749264814321434231849032407430213090a4a1946194a094914390437043a04240313240 3 9 (141622774436082) box19567_14_gram33 box19567_14_gram34
private theorem box19567_14_gram32_checked : box19567_14_gram32.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram32_run box19567_14_gram32_left_eq box19567_14_gram32_right_eq box19567_14_gram33_checked box19567_14_gram34_checked

private def box19567_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram31_right.bind (run row19567Orientation.signs 25 0x87b58763856375637643536263426532869132418731423143212130321076a461a421a4a194a26481939143934174314231))).map Grid.toRows)
private def box19567_14_gram35_run0 : Option (Grid 12) := box19567_14_gram35_run0Rows.map Grid.ofRows
private theorem box19567_14_gram35_run0_eq : (box19567_14_gram31_right.bind (run row19567Orientation.signs 25 0x87b58763856375637643536263426532869132418731423143212130321076a461a421a4a194a26481939143934174314231)) = box19567_14_gram35_run0 := by decide +kernel

private theorem box19567_14_gram35_run : box19567_14_gram31_right.bind (run row19567Orientation.signs 25 0x87b58763856375637643536263426532869132418731423143212130321076a461a421a4a194a26481939143934174314231) = box19567_14_gram35_run0 :=
  box19567_14_gram35_run0_eq

def box19567_14_gram35 : Tree 12 := .close 25 0x87b58763856375637643536263426532869132418731423143212130321076a461a421a4a194a26481939143934174314231
private theorem box19567_14_gram35_checked : box19567_14_gram35.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram35_run (by decide +kernel)

def box19567_14_gram31 : Tree 12 := .split 17 0xa296926492a491a4a174a264a2639031743063a963949143a0434231403143a9a394 3 4 (147088916012254) box19567_14_gram32 box19567_14_gram35
private theorem box19567_14_gram31_checked : box19567_14_gram31.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram31_run box19567_14_gram31_left_eq box19567_14_gram31_right_eq box19567_14_gram32_checked box19567_14_gram35_checked

private def box19567_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram30_right.bind (run row19567Orientation.signs 1 0x43a9))).map Grid.toRows)
private def box19567_14_gram36_run0 : Option (Grid 12) := box19567_14_gram36_run0Rows.map Grid.ofRows
private theorem box19567_14_gram36_run0_eq : (box19567_14_gram30_right.bind (run row19567Orientation.signs 1 0x43a9)) = box19567_14_gram36_run0 := by decide +kernel

private theorem box19567_14_gram36_run : box19567_14_gram30_right.bind (run row19567Orientation.signs 1 0x43a9) = box19567_14_gram36_run0 :=
  box19567_14_gram36_run0_eq

private def box19567_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram36_run0 0 0 3 4 (154671533792662) false).map Grid.toRows)
private def box19567_14_gram36_left : Option (Grid 12) := box19567_14_gram36_leftRows.map Grid.ofRows
private theorem box19567_14_gram36_left_eq : splitChild? row19567Orientation.signs box19567_14_gram36_run0 0 0 3 4 (154671533792662) false = box19567_14_gram36_left := by decide +kernel

private def box19567_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram36_run0 0 0 3 4 (154671533792662) true).map Grid.toRows)
private def box19567_14_gram36_right : Option (Grid 12) := box19567_14_gram36_rightRows.map Grid.ofRows
private theorem box19567_14_gram36_right_eq : splitChild? row19567Orientation.signs box19567_14_gram36_run0 0 0 3 4 (154671533792662) true = box19567_14_gram36_right := by decide +kernel

private def box19567_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram36_left.bind (run row19567Orientation.signs 6 0x91a4a17432407430a0414031))).map Grid.toRows)
private def box19567_14_gram37_run0 : Option (Grid 12) := box19567_14_gram37_run0Rows.map Grid.ofRows
private theorem box19567_14_gram37_run0_eq : (box19567_14_gram36_left.bind (run row19567Orientation.signs 6 0x91a4a17432407430a0414031)) = box19567_14_gram37_run0 := by decide +kernel

private theorem box19567_14_gram37_run : box19567_14_gram36_left.bind (run row19567Orientation.signs 6 0x91a4a17432407430a0414031) = box19567_14_gram37_run0 :=
  box19567_14_gram37_run0_eq

private def box19567_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram37_run0 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box19567_14_gram37_left : Option (Grid 12) := box19567_14_gram37_leftRows.map Grid.ofRows
private theorem box19567_14_gram37_left_eq : splitChild? row19567Orientation.signs box19567_14_gram37_run0 0 0 3 9 (186760539307031) false = box19567_14_gram37_left := by decide +kernel

private def box19567_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram37_run0 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box19567_14_gram37_right : Option (Grid 12) := box19567_14_gram37_rightRows.map Grid.ofRows
private theorem box19567_14_gram37_right_eq : splitChild? row19567Orientation.signs box19567_14_gram37_run0 0 0 3 9 (186760539307031) true = box19567_14_gram37_right := by decide +kernel

private def box19567_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram37_left.bind (run row19567Orientation.signs 11 0xa2969264423121303240a894a2948493924342312130))).map Grid.toRows)
private def box19567_14_gram38_run0 : Option (Grid 12) := box19567_14_gram38_run0Rows.map Grid.ofRows
private theorem box19567_14_gram38_run0_eq : (box19567_14_gram37_left.bind (run row19567Orientation.signs 11 0xa2969264423121303240a894a2948493924342312130)) = box19567_14_gram38_run0 := by decide +kernel

private theorem box19567_14_gram38_run : box19567_14_gram37_left.bind (run row19567Orientation.signs 11 0xa2969264423121303240a894a2948493924342312130) = box19567_14_gram38_run0 :=
  box19567_14_gram38_run0_eq

private def box19567_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram38_run0 0 0 3 4 (135960658218720) false).map Grid.toRows)
private def box19567_14_gram38_left : Option (Grid 12) := box19567_14_gram38_leftRows.map Grid.ofRows
private theorem box19567_14_gram38_left_eq : splitChild? row19567Orientation.signs box19567_14_gram38_run0 0 0 3 4 (135960658218720) false = box19567_14_gram38_left := by decide +kernel

private def box19567_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram38_run0 0 0 3 4 (135960658218720) true).map Grid.toRows)
private def box19567_14_gram38_right : Option (Grid 12) := box19567_14_gram38_rightRows.map Grid.ofRows
private theorem box19567_14_gram38_right_eq : splitChild? row19567Orientation.signs box19567_14_gram38_run0 0 0 3 4 (135960658218720) true = box19567_14_gram38_right := by decide +kernel

private def box19567_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram38_left.bind (run row19567Orientation.signs 16 0x90a8a098a873a04287314231a89021303210a394a09481432143904390624031))).map Grid.toRows)
private def box19567_14_gram39_run0 : Option (Grid 12) := box19567_14_gram39_run0Rows.map Grid.ofRows
private theorem box19567_14_gram39_run0_eq : (box19567_14_gram38_left.bind (run row19567Orientation.signs 16 0x90a8a098a873a04287314231a89021303210a394a09481432143904390624031)) = box19567_14_gram39_run0 := by decide +kernel

private theorem box19567_14_gram39_run : box19567_14_gram38_left.bind (run row19567Orientation.signs 16 0x90a8a098a873a04287314231a89021303210a394a09481432143904390624031) = box19567_14_gram39_run0 :=
  box19567_14_gram39_run0_eq

def box19567_14_gram39 : Tree 12 := .close 16 0x90a8a098a873a04287314231a89021303210a394a09481432143904390624031
private theorem box19567_14_gram39_checked : box19567_14_gram39.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram39_run (by decide +kernel)

private def box19567_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram38_right.bind (run row19567Orientation.signs 22 0x64323241423143212130632032a96394a2649264214360426032324142314031432121303210639421433240))).map Grid.toRows)
private def box19567_14_gram40_run0 : Option (Grid 12) := box19567_14_gram40_run0Rows.map Grid.ofRows
private theorem box19567_14_gram40_run0_eq : (box19567_14_gram38_right.bind (run row19567Orientation.signs 22 0x64323241423143212130632032a96394a2649264214360426032324142314031432121303210639421433240)) = box19567_14_gram40_run0 := by decide +kernel

private theorem box19567_14_gram40_run : box19567_14_gram38_right.bind (run row19567Orientation.signs 22 0x64323241423143212130632032a96394a2649264214360426032324142314031432121303210639421433240) = box19567_14_gram40_run0 :=
  box19567_14_gram40_run0_eq

def box19567_14_gram40 : Tree 12 := .close 22 0x64323241423143212130632032a96394a2649264214360426032324142314031432121303210639421433240
private theorem box19567_14_gram40_checked : box19567_14_gram40.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram40_run (by decide +kernel)

def box19567_14_gram38 : Tree 12 := .split 11 0xa2969264423121303240a894a2948493924342312130 3 4 (135960658218720) box19567_14_gram39 box19567_14_gram40
private theorem box19567_14_gram38_checked : box19567_14_gram38.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram38_run box19567_14_gram38_left_eq box19567_14_gram38_right_eq box19567_14_gram39_checked box19567_14_gram40_checked

private def box19567_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram37_right.bind (run row19567Orientation.signs 32 0x9783873181438490975395629062a042a2969264604242312130609490a2324092a4a264708142312130a296a26392403240a894a3946394a09484938193918390839043423190312130))).map Grid.toRows)
private def box19567_14_gram41_run0 : Option (Grid 12) := box19567_14_gram41_run0Rows.map Grid.ofRows
private theorem box19567_14_gram41_run0_eq : (box19567_14_gram37_right.bind (run row19567Orientation.signs 32 0x9783873181438490975395629062a042a2969264604242312130609490a2324092a4a264708142312130a296a26392403240a894a3946394a09484938193918390839043423190312130)) = box19567_14_gram41_run0 := by decide +kernel

private def box19567_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram41_run0.bind (run row19567Orientation.signs 5 0x97838731814384909753))).map Grid.toRows)
private def box19567_14_gram41_run32 : Option (Grid 12) := box19567_14_gram41_run32Rows.map Grid.ofRows
private theorem box19567_14_gram41_run32_eq : (box19567_14_gram41_run0.bind (run row19567Orientation.signs 5 0x97838731814384909753)) = box19567_14_gram41_run32 := by decide +kernel

private theorem box19567_14_gram41_run : box19567_14_gram37_right.bind (run row19567Orientation.signs 37 0x9783873181438490975395629062a042a2969264604242312130609490a2324092a4a264708142312130a296a26392403240a894a3946394a09484938193918390839043423190312130) = box19567_14_gram41_run32 :=
  run_from_eq row19567Orientation.signs 32 5 0x9783873181438490975395629062a042a2969264604242312130609490a2324092a4a264708142312130a296a26392403240a894a3946394a09484938193918390839043423190312130 box19567_14_gram41_run0_eq (box19567_14_gram41_run32_eq)

private def box19567_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram41_run32 0 0 3 4 (135960658218720) false).map Grid.toRows)
private def box19567_14_gram41_left : Option (Grid 12) := box19567_14_gram41_leftRows.map Grid.ofRows
private theorem box19567_14_gram41_left_eq : splitChild? row19567Orientation.signs box19567_14_gram41_run32 0 0 3 4 (135960658218720) false = box19567_14_gram41_left := by decide +kernel

private def box19567_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_14_gram41_run32 0 0 3 4 (135960658218720) true).map Grid.toRows)
private def box19567_14_gram41_right : Option (Grid 12) := box19567_14_gram41_rightRows.map Grid.ofRows
private theorem box19567_14_gram41_right_eq : splitChild? row19567Orientation.signs box19567_14_gram41_run32 0 0 3 4 (135960658218720) true = box19567_14_gram41_right := by decide +kernel

private def box19567_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram41_left.bind (run row19567Orientation.signs 30 0xa284a26482a3a87342638243a3728731423172a0a8908490324072302130a3206320321070a96394a094609490648143214390626042603240313240))).map Grid.toRows)
private def box19567_14_gram42_run0 : Option (Grid 12) := box19567_14_gram42_run0Rows.map Grid.ofRows
private theorem box19567_14_gram42_run0_eq : (box19567_14_gram41_left.bind (run row19567Orientation.signs 30 0xa284a26482a3a87342638243a3728731423172a0a8908490324072302130a3206320321070a96394a094609490648143214390626042603240313240)) = box19567_14_gram42_run0 := by decide +kernel

private theorem box19567_14_gram42_run : box19567_14_gram41_left.bind (run row19567Orientation.signs 30 0xa284a26482a3a87342638243a3728731423172a0a8908490324072302130a3206320321070a96394a094609490648143214390626042603240313240) = box19567_14_gram42_run0 :=
  box19567_14_gram42_run0_eq

def box19567_14_gram42 : Tree 12 := .close 30 0xa284a26482a3a87342638243a3728731423172a0a8908490324072302130a3206320321070a96394a094609490648143214390626042603240313240
private theorem box19567_14_gram42_checked : box19567_14_gram42.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box19567_14_gram42_run (by decide +kernel)

private def box19567_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram41_right.bind (run row19567Orientation.signs 6 0x4321213032a9a26492644231))).map Grid.toRows)
private def box19567_14_gram43_run0 : Option (Grid 12) := box19567_14_gram43_run0Rows.map Grid.ofRows
private theorem box19567_14_gram43_run0_eq : (box19567_14_gram41_right.bind (run row19567Orientation.signs 6 0x4321213032a9a26492644231)) = box19567_14_gram43_run0 := by decide +kernel

private theorem box19567_14_gram43_run : box19567_14_gram41_right.bind (run row19567Orientation.signs 6 0x4321213032a9a26492644231) = box19567_14_gram43_run0 :=
  box19567_14_gram43_run0_eq

def box19567_14_gram43 : Tree 12 := .close 6 0x4321213032a9a26492644231
private theorem box19567_14_gram43_checked : box19567_14_gram43.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram43_run (by decide +kernel)

def box19567_14_gram41 : Tree 12 := .split 37 0x9783873181438490975395629062a042a2969264604242312130609490a2324092a4a264708142312130a296a26392403240a894a3946394a09484938193918390839043423190312130 3 4 (135960658218720) box19567_14_gram42 box19567_14_gram43
private theorem box19567_14_gram41_checked : box19567_14_gram41.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram41_run box19567_14_gram41_left_eq box19567_14_gram41_right_eq box19567_14_gram42_checked box19567_14_gram43_checked

def box19567_14_gram37 : Tree 12 := .split 6 0x91a4a17432407430a0414031 3 9 (186760539307031) box19567_14_gram38 box19567_14_gram41
private theorem box19567_14_gram37_checked : box19567_14_gram37.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box19567_14_gram37_run box19567_14_gram37_left_eq box19567_14_gram37_right_eq box19567_14_gram38_checked box19567_14_gram41_checked

private def box19567_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram36_right.bind (run row19567Orientation.signs 32 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a04343a2a342a0424231403132a02130a2969264215343a2a342a042423132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231))).map Grid.toRows)
private def box19567_14_gram44_run0 : Option (Grid 12) := box19567_14_gram44_run0Rows.map Grid.ofRows
private theorem box19567_14_gram44_run0_eq : (box19567_14_gram36_right.bind (run row19567Orientation.signs 32 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a04343a2a342a0424231403132a02130a2969264215343a2a342a042423132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231)) = box19567_14_gram44_run0 := by decide +kernel

private def box19567_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_14_gram44_run0.bind (run row19567Orientation.signs 22 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a043))).map Grid.toRows)
private def box19567_14_gram44_run32 : Option (Grid 12) := box19567_14_gram44_run32Rows.map Grid.ofRows
private theorem box19567_14_gram44_run32_eq : (box19567_14_gram44_run0.bind (run row19567Orientation.signs 22 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a043)) = box19567_14_gram44_run32 := by decide +kernel

private theorem box19567_14_gram44_run : box19567_14_gram36_right.bind (run row19567Orientation.signs 54 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a04343a2a342a0424231403132a02130a2969264215343a2a342a042423132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231) = box19567_14_gram44_run32 :=
  run_from_eq row19567Orientation.signs 32 22 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a04343a2a342a0424231403132a02130a2969264215343a2a342a042423132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231 box19567_14_gram44_run0_eq (box19567_14_gram44_run32_eq)

def box19567_14_gram44 : Tree 12 := .close 54 0x60426032324142314031432132a02130321021a4639443a2a342a042a132423132a02130a29692642143a04343a2a342a0424231403132a02130a2969264215343a2a342a042423132a0a2969264a04343a2a0424231403143a2a296926492a4a264a26363a9a39463944231
private theorem box19567_14_gram44_checked : box19567_14_gram44.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box19567_14_gram44_run (by decide +kernel)

def box19567_14_gram36 : Tree 12 := .split 1 0x43a9 3 4 (154671533792662) box19567_14_gram37 box19567_14_gram44
private theorem box19567_14_gram36_checked : box19567_14_gram36.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram36_run box19567_14_gram36_left_eq box19567_14_gram36_right_eq box19567_14_gram37_checked box19567_14_gram44_checked

def box19567_14_gram30 : Tree 12 := .split 0 0x0 3 9 (164191656871557) box19567_14_gram31 box19567_14_gram36
private theorem box19567_14_gram30_checked : box19567_14_gram30.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram30_run box19567_14_gram30_left_eq box19567_14_gram30_right_eq box19567_14_gram31_checked box19567_14_gram36_checked

def box19567_14_gram8 : Tree 12 := .split 23 0x50218230213032102153321021303210215321303210215321303210215321303210215321303210215321303210 3 4 (117249782644779) box19567_14_gram9 box19567_14_gram30
theorem box19567_14_gram8_checked : box19567_14_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_14_gram8_run box19567_14_gram8_left_eq box19567_14_gram8_right_eq box19567_14_gram9_checked box19567_14_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
