module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box11.Bounds

/-! # Gram checks for row 17606 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram16_left.bind (run row17606Orientation.signs 6 0x403143104031431040314051))).map Grid.toRows)
private def box17606_11_gram17_run0 : Option (Grid 12) := box17606_11_gram17_run0Rows.map Grid.ofRows
private theorem box17606_11_gram17_run0_eq : (box17606_11_gram16_left.bind (run row17606Orientation.signs 6 0x403143104031431040314051)) = box17606_11_gram17_run0 := by decide +kernel

private theorem box17606_11_gram17_run : box17606_11_gram16_left.bind (run row17606Orientation.signs 6 0x403143104031431040314051) = box17606_11_gram17_run0 :=
  box17606_11_gram17_run0_eq

private def box17606_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram17_run0 0 0 1 5 (74273345197498) false).map Grid.toRows)
private def box17606_11_gram17_left : Option (Grid 12) := box17606_11_gram17_leftRows.map Grid.ofRows
private theorem box17606_11_gram17_left_eq : splitChild? row17606Orientation.signs box17606_11_gram17_run0 0 0 1 5 (74273345197498) false = box17606_11_gram17_left := by decide +kernel

private def box17606_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram17_run0 0 0 1 5 (74273345197498) true).map Grid.toRows)
private def box17606_11_gram17_right : Option (Grid 12) := box17606_11_gram17_rightRows.map Grid.ofRows
private theorem box17606_11_gram17_right_eq : splitChild? row17606Orientation.signs box17606_11_gram17_run0 0 0 1 5 (74273345197498) true = box17606_11_gram17_right := by decide +kernel

private def box17606_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17606_11_gram18_run0 : Option (Grid 12) := box17606_11_gram18_run0Rows.map Grid.ofRows
private theorem box17606_11_gram18_run0_eq : (box17606_11_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310)) = box17606_11_gram18_run0 := by decide +kernel

private theorem box17606_11_gram18_run : box17606_11_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310) = box17606_11_gram18_run0 :=
  box17606_11_gram18_run0_eq

def box17606_11_gram18 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17606_11_gram18_checked : box17606_11_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram18_run (by decide +kernel)

private def box17606_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram17_right.bind (run row17606Orientation.signs 21 0x40314310a185a875605285b15041403185212150431082b15041403121504310b1544051504140314310))).map Grid.toRows)
private def box17606_11_gram19_run0 : Option (Grid 12) := box17606_11_gram19_run0Rows.map Grid.ofRows
private theorem box17606_11_gram19_run0_eq : (box17606_11_gram17_right.bind (run row17606Orientation.signs 21 0x40314310a185a875605285b15041403185212150431082b15041403121504310b1544051504140314310)) = box17606_11_gram19_run0 := by decide +kernel

private theorem box17606_11_gram19_run : box17606_11_gram17_right.bind (run row17606Orientation.signs 21 0x40314310a185a875605285b15041403185212150431082b15041403121504310b1544051504140314310) = box17606_11_gram19_run0 :=
  box17606_11_gram19_run0_eq

private def box17606_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram19_run0 0 0 0 5 (149946461201343) false).map Grid.toRows)
private def box17606_11_gram19_left : Option (Grid 12) := box17606_11_gram19_leftRows.map Grid.ofRows
private theorem box17606_11_gram19_left_eq : splitChild? row17606Orientation.signs box17606_11_gram19_run0 0 0 0 5 (149946461201343) false = box17606_11_gram19_left := by decide +kernel

private def box17606_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram19_run0 0 0 0 5 (149946461201343) true).map Grid.toRows)
private def box17606_11_gram19_right : Option (Grid 12) := box17606_11_gram19_rightRows.map Grid.ofRows
private theorem box17606_11_gram19_right_eq : splitChild? row17606Orientation.signs box17606_11_gram19_run0 0 0 0 5 (149946461201343) true = box17606_11_gram19_right := by decide +kernel

private def box17606_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram19_left.bind (run row17606Orientation.signs 9 0x906595819185985395609540605294605310))).map Grid.toRows)
private def box17606_11_gram20_run0 : Option (Grid 12) := box17606_11_gram20_run0Rows.map Grid.ofRows
private theorem box17606_11_gram20_run0_eq : (box17606_11_gram19_left.bind (run row17606Orientation.signs 9 0x906595819185985395609540605294605310)) = box17606_11_gram20_run0 := by decide +kernel

private theorem box17606_11_gram20_run : box17606_11_gram19_left.bind (run row17606Orientation.signs 9 0x906595819185985395609540605294605310) = box17606_11_gram20_run0 :=
  box17606_11_gram20_run0_eq

def box17606_11_gram20 : Tree 12 := .close 9 0x906595819185985395609540605294605310
private theorem box17606_11_gram20_checked : box17606_11_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box17606_11_gram20_run (by decide +kernel)

private def box17606_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram19_right.bind (run row17606Orientation.signs 32 0x9351534195314321956021604250615021503240531051988195918561939853425390436052634285b140515341504140319560946042509540634051405310431090436052504140319460431091a4605240515041403194604310))).map Grid.toRows)
private def box17606_11_gram21_run0 : Option (Grid 12) := box17606_11_gram21_run0Rows.map Grid.ofRows
private theorem box17606_11_gram21_run0_eq : (box17606_11_gram19_right.bind (run row17606Orientation.signs 32 0x9351534195314321956021604250615021503240531051988195918561939853425390436052634285b140515341504140319560946042509540634051405310431090436052504140319460431091a4605240515041403194604310)) = box17606_11_gram21_run0 := by decide +kernel

private def box17606_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_gram21_run0.bind (run row17606Orientation.signs 14 0x93515341953143219560216042506150215032405310519881959185))).map Grid.toRows)
private def box17606_11_gram21_run32 : Option (Grid 12) := box17606_11_gram21_run32Rows.map Grid.ofRows
private theorem box17606_11_gram21_run32_eq : (box17606_11_gram21_run0.bind (run row17606Orientation.signs 14 0x93515341953143219560216042506150215032405310519881959185)) = box17606_11_gram21_run32 := by decide +kernel

private theorem box17606_11_gram21_run : box17606_11_gram19_right.bind (run row17606Orientation.signs 46 0x9351534195314321956021604250615021503240531051988195918561939853425390436052634285b140515341504140319560946042509540634051405310431090436052504140319460431091a4605240515041403194604310) = box17606_11_gram21_run32 :=
  run_from_eq row17606Orientation.signs 32 14 0x9351534195314321956021604250615021503240531051988195918561939853425390436052634285b140515341504140319560946042509540634051405310431090436052504140319460431091a4605240515041403194604310 box17606_11_gram21_run0_eq (box17606_11_gram21_run32_eq)

def box17606_11_gram21 : Tree 12 := .close 46 0x9351534195314321956021604250615021503240531051988195918561939853425390436052634285b140515341504140319560946042509540634051405310431090436052504140319460431091a4605240515041403194604310
private theorem box17606_11_gram21_checked : box17606_11_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box17606_11_gram21_run (by decide +kernel)

def box17606_11_gram19 : Tree 12 := .split 21 0x40314310a185a875605285b15041403185212150431082b15041403121504310b1544051504140314310 0 5 (149946461201343) box17606_11_gram20 box17606_11_gram21
private theorem box17606_11_gram19_checked : box17606_11_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box17606_11_gram19_run box17606_11_gram19_left_eq box17606_11_gram19_right_eq box17606_11_gram20_checked box17606_11_gram21_checked

def box17606_11_gram17 : Tree 12 := .split 6 0x403143104031431040314051 1 5 (74273345197498) box17606_11_gram18 box17606_11_gram19
theorem box17606_11_gram17_checked : box17606_11_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box17606_11_gram17_run box17606_11_gram17_left_eq box17606_11_gram17_right_eq box17606_11_gram18_checked box17606_11_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
