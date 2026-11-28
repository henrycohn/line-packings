module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram440_run : box27686_10_gram394_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram394_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram394_right

private def box27686_10_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram394_right 0 0 3 7 (61559657458800) false).map Grid.toRows)
private def box27686_10_gram440_left : Option (Grid 12) := box27686_10_gram440_leftRows.map Grid.ofRows
private theorem box27686_10_gram440_left_eq : splitChild? row27686Orientation.signs box27686_10_gram394_right 0 0 3 7 (61559657458800) false = box27686_10_gram440_left := by decide +kernel

private def box27686_10_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram394_right 0 0 3 7 (61559657458800) true).map Grid.toRows)
private def box27686_10_gram440_right : Option (Grid 12) := box27686_10_gram440_rightRows.map Grid.ofRows
private theorem box27686_10_gram440_right_eq : splitChild? row27686Orientation.signs box27686_10_gram394_right 0 0 3 7 (61559657458800) true = box27686_10_gram440_right := by decide +kernel

private def box27686_10_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram440_left.bind (run row27686Orientation.signs 2 0x71307031))).map Grid.toRows)
private def box27686_10_gram441_run0 : Option (Grid 12) := box27686_10_gram441_run0Rows.map Grid.ofRows
private theorem box27686_10_gram441_run0_eq : (box27686_10_gram440_left.bind (run row27686Orientation.signs 2 0x71307031)) = box27686_10_gram441_run0 := by decide +kernel

private theorem box27686_10_gram441_run : box27686_10_gram440_left.bind (run row27686Orientation.signs 2 0x71307031) = box27686_10_gram441_run0 :=
  box27686_10_gram441_run0_eq

private def box27686_10_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram441_run0 0 0 1 10 (159110724029403) false).map Grid.toRows)
private def box27686_10_gram441_left : Option (Grid 12) := box27686_10_gram441_leftRows.map Grid.ofRows
private theorem box27686_10_gram441_left_eq : splitChild? row27686Orientation.signs box27686_10_gram441_run0 0 0 1 10 (159110724029403) false = box27686_10_gram441_left := by decide +kernel

private def box27686_10_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram441_run0 0 0 1 10 (159110724029403) true).map Grid.toRows)
private def box27686_10_gram441_right : Option (Grid 12) := box27686_10_gram441_rightRows.map Grid.ofRows
private theorem box27686_10_gram441_right_eq : splitChild? row27686Orientation.signs box27686_10_gram441_run0 0 0 1 10 (159110724029403) true = box27686_10_gram441_right := by decide +kernel

private theorem box27686_10_gram442_run : box27686_10_gram441_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram441_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram441_left

private def box27686_10_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram441_left 0 0 1 7 (-155349711318126) false).map Grid.toRows)
private def box27686_10_gram442_left : Option (Grid 12) := box27686_10_gram442_leftRows.map Grid.ofRows
private theorem box27686_10_gram442_left_eq : splitChild? row27686Orientation.signs box27686_10_gram441_left 0 0 1 7 (-155349711318126) false = box27686_10_gram442_left := by decide +kernel

private def box27686_10_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram441_left 0 0 1 7 (-155349711318126) true).map Grid.toRows)
private def box27686_10_gram442_right : Option (Grid 12) := box27686_10_gram442_rightRows.map Grid.ofRows
private theorem box27686_10_gram442_right_eq : splitChild? row27686Orientation.signs box27686_10_gram441_left 0 0 1 7 (-155349711318126) true = box27686_10_gram442_right := by decide +kernel

private def box27686_10_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram442_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031))).map Grid.toRows)
private def box27686_10_gram443_run0 : Option (Grid 12) := box27686_10_gram443_run0Rows.map Grid.ofRows
private theorem box27686_10_gram443_run0_eq : (box27686_10_gram442_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031)) = box27686_10_gram443_run0 := by decide +kernel

private theorem box27686_10_gram443_run : box27686_10_gram442_left.bind (run row27686Orientation.signs 5 0x731071a575a175317031) = box27686_10_gram443_run0 :=
  box27686_10_gram443_run0_eq

def box27686_10_gram443 : Tree 12 := .close 5 0x731071a575a175317031
private theorem box27686_10_gram443_checked : box27686_10_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram443_run (by decide +kernel)

private def box27686_10_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram442_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_10_gram444_run0 : Option (Grid 12) := box27686_10_gram444_run0Rows.map Grid.ofRows
private theorem box27686_10_gram444_run0_eq : (box27686_10_gram442_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_10_gram444_run0 := by decide +kernel

private theorem box27686_10_gram444_run : box27686_10_gram442_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_10_gram444_run0 :=
  box27686_10_gram444_run0_eq

private def box27686_10_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram444_run0 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram444_left : Option (Grid 12) := box27686_10_gram444_leftRows.map Grid.ofRows
private theorem box27686_10_gram444_left_eq : splitChild? row27686Orientation.signs box27686_10_gram444_run0 0 0 3 7 (37516303597493) false = box27686_10_gram444_left := by decide +kernel

private def box27686_10_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram444_run0 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram444_right : Option (Grid 12) := box27686_10_gram444_rightRows.map Grid.ofRows
private theorem box27686_10_gram444_right_eq : splitChild? row27686Orientation.signs box27686_10_gram444_run0 0 0 3 7 (37516303597493) true = box27686_10_gram444_right := by decide +kernel

private def box27686_10_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram444_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_10_gram445_run0 : Option (Grid 12) := box27686_10_gram445_run0Rows.map Grid.ofRows
private theorem box27686_10_gram445_run0_eq : (box27686_10_gram444_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_10_gram445_run0 := by decide +kernel

private theorem box27686_10_gram445_run : box27686_10_gram444_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_10_gram445_run0 :=
  box27686_10_gram445_run0_eq

private def box27686_10_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram445_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram445_left : Option (Grid 12) := box27686_10_gram445_leftRows.map Grid.ofRows
private theorem box27686_10_gram445_left_eq : splitChild? row27686Orientation.signs box27686_10_gram445_run0 0 0 1 10 (135756195730783) false = box27686_10_gram445_left := by decide +kernel

private def box27686_10_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram445_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram445_right : Option (Grid 12) := box27686_10_gram445_rightRows.map Grid.ofRows
private theorem box27686_10_gram445_right_eq : splitChild? row27686Orientation.signs box27686_10_gram445_run0 0 0 1 10 (135756195730783) true = box27686_10_gram445_right := by decide +kernel

private def box27686_10_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram445_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_10_gram446_run0 : Option (Grid 12) := box27686_10_gram446_run0Rows.map Grid.ofRows
private theorem box27686_10_gram446_run0_eq : (box27686_10_gram445_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_10_gram446_run0 := by decide +kernel

private theorem box27686_10_gram446_run : box27686_10_gram445_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_10_gram446_run0 :=
  box27686_10_gram446_run0_eq

private def box27686_10_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram446_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram446_left : Option (Grid 12) := box27686_10_gram446_leftRows.map Grid.ofRows
private theorem box27686_10_gram446_left_eq : splitChild? row27686Orientation.signs box27686_10_gram446_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram446_left := by decide +kernel

private def box27686_10_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram446_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram446_right : Option (Grid 12) := box27686_10_gram446_rightRows.map Grid.ofRows
private theorem box27686_10_gram446_right_eq : splitChild? row27686Orientation.signs box27686_10_gram446_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram446_right := by decide +kernel

private def box27686_10_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram446_left.bind (run row27686Orientation.signs 32 0xa094a983a341a490987097408793a98390738073435140319870a370974087a380a3a073907354714351a051a34140319740a375507375a1a4715471437175317031))).map Grid.toRows)
private def box27686_10_gram447_run0 : Option (Grid 12) := box27686_10_gram447_run0Rows.map Grid.ofRows
private theorem box27686_10_gram447_run0_eq : (box27686_10_gram446_left.bind (run row27686Orientation.signs 32 0xa094a983a341a490987097408793a98390738073435140319870a370974087a380a3a073907354714351a051a34140319740a375507375a1a4715471437175317031)) = box27686_10_gram447_run0 := by decide +kernel

private def box27686_10_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram447_run0.bind (run row27686Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27686_10_gram447_run32 : Option (Grid 12) := box27686_10_gram447_run32Rows.map Grid.ofRows
private theorem box27686_10_gram447_run32_eq : (box27686_10_gram447_run0.bind (run row27686Orientation.signs 1 0xa094)) = box27686_10_gram447_run32 := by decide +kernel

private theorem box27686_10_gram447_run : box27686_10_gram446_left.bind (run row27686Orientation.signs 33 0xa094a983a341a490987097408793a98390738073435140319870a370974087a380a3a073907354714351a051a34140319740a375507375a1a4715471437175317031) = box27686_10_gram447_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa094a983a341a490987097408793a98390738073435140319870a370974087a380a3a073907354714351a051a34140319740a375507375a1a4715471437175317031 box27686_10_gram447_run0_eq (box27686_10_gram447_run32_eq)

def box27686_10_gram447 : Tree 12 := .close 33 0xa094a983a341a490987097408793a98390738073435140319870a370974087a380a3a073907354714351a051a34140319740a375507375a1a4715471437175317031
private theorem box27686_10_gram447_checked : box27686_10_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram446_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram447_run (by decide +kernel)

private def box27686_10_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram446_right.bind (run row27686Orientation.signs 9 0x974087a3a051a34140315073a47143717031))).map Grid.toRows)
private def box27686_10_gram448_run0 : Option (Grid 12) := box27686_10_gram448_run0Rows.map Grid.ofRows
private theorem box27686_10_gram448_run0_eq : (box27686_10_gram446_right.bind (run row27686Orientation.signs 9 0x974087a3a051a34140315073a47143717031)) = box27686_10_gram448_run0 := by decide +kernel

private theorem box27686_10_gram448_run : box27686_10_gram446_right.bind (run row27686Orientation.signs 9 0x974087a3a051a34140315073a47143717031) = box27686_10_gram448_run0 :=
  box27686_10_gram448_run0_eq

private def box27686_10_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram448_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram448_left : Option (Grid 12) := box27686_10_gram448_leftRows.map Grid.ofRows
private theorem box27686_10_gram448_left_eq : splitChild? row27686Orientation.signs box27686_10_gram448_run0 0 0 3 7 (25494626666839) false = box27686_10_gram448_left := by decide +kernel

private def box27686_10_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram448_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram448_right : Option (Grid 12) := box27686_10_gram448_rightRows.map Grid.ofRows
private theorem box27686_10_gram448_right_eq : splitChild? row27686Orientation.signs box27686_10_gram448_run0 0 0 3 7 (25494626666839) true = box27686_10_gram448_right := by decide +kernel

private def box27686_10_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram448_left.bind (run row27686Orientation.signs 30 0xa094a0848493a9839873a0738073a341a490984084a787a387938493a9838073a341a490a983a07390739871a341a940974087a39173907343717031))).map Grid.toRows)
private def box27686_10_gram449_run0 : Option (Grid 12) := box27686_10_gram449_run0Rows.map Grid.ofRows
private theorem box27686_10_gram449_run0_eq : (box27686_10_gram448_left.bind (run row27686Orientation.signs 30 0xa094a0848493a9839873a0738073a341a490984084a787a387938493a9838073a341a490a983a07390739871a341a940974087a39173907343717031)) = box27686_10_gram449_run0 := by decide +kernel

private theorem box27686_10_gram449_run : box27686_10_gram448_left.bind (run row27686Orientation.signs 30 0xa094a0848493a9839873a0738073a341a490984084a787a387938493a9838073a341a490a983a07390739871a341a940974087a39173907343717031) = box27686_10_gram449_run0 :=
  box27686_10_gram449_run0_eq

def box27686_10_gram449 : Tree 12 := .close 30 0xa094a0848493a9839873a0738073a341a490984084a787a387938493a9838073a341a490a983a07390739871a341a940974087a39173907343717031
private theorem box27686_10_gram449_checked : box27686_10_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram449_run (by decide +kernel)

private def box27686_10_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram448_right.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031))).map Grid.toRows)
private def box27686_10_gram450_run0 : Option (Grid 12) := box27686_10_gram450_run0Rows.map Grid.ofRows
private theorem box27686_10_gram450_run0_eq : (box27686_10_gram448_right.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031)) = box27686_10_gram450_run0 := by decide +kernel

private theorem box27686_10_gram450_run : box27686_10_gram448_right.bind (run row27686Orientation.signs 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031) = box27686_10_gram450_run0 :=
  box27686_10_gram450_run0_eq

def box27686_10_gram450 : Tree 12 := .close 17 0xa983a34198a0a4909870a94087a3a983a0739073a341403198709740807343717031
private theorem box27686_10_gram450_checked : box27686_10_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram448_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram450_run (by decide +kernel)

def box27686_10_gram448 : Tree 12 := .split 9 0x974087a3a051a34140315073a47143717031 3 7 (25494626666839) box27686_10_gram449 box27686_10_gram450
private theorem box27686_10_gram448_checked : box27686_10_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram446_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram448_run box27686_10_gram448_left_eq box27686_10_gram448_right_eq box27686_10_gram449_checked box27686_10_gram450_checked

def box27686_10_gram446 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133875689375146) box27686_10_gram447 box27686_10_gram448
private theorem box27686_10_gram446_checked : box27686_10_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram445_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram446_run box27686_10_gram446_left_eq box27686_10_gram446_right_eq box27686_10_gram447_checked box27686_10_gram448_checked

private def box27686_10_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram445_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451))).map Grid.toRows)
private def box27686_10_gram451_run0 : Option (Grid 12) := box27686_10_gram451_run0Rows.map Grid.ofRows
private theorem box27686_10_gram451_run0_eq : (box27686_10_gram445_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451)) = box27686_10_gram451_run0 := by decide +kernel

private theorem box27686_10_gram451_run : box27686_10_gram445_right.bind (run row27686Orientation.signs 8 0x87a3a051a3414375507375a154a1a451) = box27686_10_gram451_run0 :=
  box27686_10_gram451_run0_eq

private def box27686_10_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram451_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram451_left : Option (Grid 12) := box27686_10_gram451_leftRows.map Grid.ofRows
private theorem box27686_10_gram451_left_eq : splitChild? row27686Orientation.signs box27686_10_gram451_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram451_left := by decide +kernel

private def box27686_10_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram451_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram451_right : Option (Grid 12) := box27686_10_gram451_rightRows.map Grid.ofRows
private theorem box27686_10_gram451_right_eq : splitChild? row27686Orientation.signs box27686_10_gram451_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram451_right := by decide +kernel

private def box27686_10_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram451_left.bind (run row27686Orientation.signs 32 0xa490a9809870a47040a9a47575a380a3a983a0739073547153717351a3417531703140319870a940974071a5a3754375a073807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_10_gram452_run0 : Option (Grid 12) := box27686_10_gram452_run0Rows.map Grid.ofRows
private theorem box27686_10_gram452_run0_eq : (box27686_10_gram451_left.bind (run row27686Orientation.signs 32 0xa490a9809870a47040a9a47575a380a3a983a0739073547153717351a3417531703140319870a940974071a5a3754375a073807375a1a4715371437175317031)) = box27686_10_gram452_run0 := by decide +kernel

private theorem box27686_10_gram452_run : box27686_10_gram451_left.bind (run row27686Orientation.signs 32 0xa490a9809870a47040a9a47575a380a3a983a0739073547153717351a3417531703140319870a940974071a5a3754375a073807375a1a4715371437175317031) = box27686_10_gram452_run0 :=
  box27686_10_gram452_run0_eq

def box27686_10_gram452 : Tree 12 := .close 32 0xa490a9809870a47040a9a47575a380a3a983a0739073547153717351a3417531703140319870a940974071a5a3754375a073807375a1a4715371437175317031
private theorem box27686_10_gram452_checked : box27686_10_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram452_run (by decide +kernel)

private def box27686_10_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram451_right.bind (run row27686Orientation.signs 6 0x9740a3414031a47143717031))).map Grid.toRows)
private def box27686_10_gram453_run0 : Option (Grid 12) := box27686_10_gram453_run0Rows.map Grid.ofRows
private theorem box27686_10_gram453_run0_eq : (box27686_10_gram451_right.bind (run row27686Orientation.signs 6 0x9740a3414031a47143717031)) = box27686_10_gram453_run0 := by decide +kernel

private theorem box27686_10_gram453_run : box27686_10_gram451_right.bind (run row27686Orientation.signs 6 0x9740a3414031a47143717031) = box27686_10_gram453_run0 :=
  box27686_10_gram453_run0_eq

private def box27686_10_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram453_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram453_left : Option (Grid 12) := box27686_10_gram453_leftRows.map Grid.ofRows
private theorem box27686_10_gram453_left_eq : splitChild? row27686Orientation.signs box27686_10_gram453_run0 0 0 3 7 (25494626666839) false = box27686_10_gram453_left := by decide +kernel

private def box27686_10_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram453_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram453_right : Option (Grid 12) := box27686_10_gram453_rightRows.map Grid.ofRows
private theorem box27686_10_gram453_right_eq : splitChild? row27686Orientation.signs box27686_10_gram453_run0 0 0 3 7 (25494626666839) true = box27686_10_gram453_right := by decide +kernel

private def box27686_10_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram453_left.bind (run row27686Orientation.signs 18 0x87939873984084a787938493984084a787938493907380739871974087a3917343717031))).map Grid.toRows)
private def box27686_10_gram454_run0 : Option (Grid 12) := box27686_10_gram454_run0Rows.map Grid.ofRows
private theorem box27686_10_gram454_run0_eq : (box27686_10_gram453_left.bind (run row27686Orientation.signs 18 0x87939873984084a787938493984084a787938493907380739871974087a3917343717031)) = box27686_10_gram454_run0 := by decide +kernel

private theorem box27686_10_gram454_run : box27686_10_gram453_left.bind (run row27686Orientation.signs 18 0x87939873984084a787938493984084a787938493907380739871974087a3917343717031) = box27686_10_gram454_run0 :=
  box27686_10_gram454_run0_eq

private def box27686_10_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram454_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram454_left : Option (Grid 12) := box27686_10_gram454_leftRows.map Grid.ofRows
private theorem box27686_10_gram454_left_eq : splitChild? row27686Orientation.signs box27686_10_gram454_run0 0 0 1 10 (147433459880093) false = box27686_10_gram454_left := by decide +kernel

private def box27686_10_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram454_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram454_right : Option (Grid 12) := box27686_10_gram454_rightRows.map Grid.ofRows
private theorem box27686_10_gram454_right_eq : splitChild? row27686Orientation.signs box27686_10_gram454_run0 0 0 1 10 (147433459880093) true = box27686_10_gram454_right := by decide +kernel

private def box27686_10_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram454_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341))).map Grid.toRows)
private def box27686_10_gram455_run0 : Option (Grid 12) := box27686_10_gram455_run0Rows.map Grid.ofRows
private theorem box27686_10_gram455_run0_eq : (box27686_10_gram454_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341)) = box27686_10_gram455_run0 := by decide +kernel

private theorem box27686_10_gram455_run : box27686_10_gram454_left.bind (run row27686Orientation.signs 8 0xa094a983a341a490a983a073a471a341) = box27686_10_gram455_run0 :=
  box27686_10_gram455_run0_eq

def box27686_10_gram455 : Tree 12 := .close 8 0xa094a983a341a490a983a073a471a341
private theorem box27686_10_gram455_checked : box27686_10_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram455_run (by decide +kernel)

private def box27686_10_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram454_right.bind (run row27686Orientation.signs 6 0x84a787a375a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram456_run0 : Option (Grid 12) := box27686_10_gram456_run0Rows.map Grid.ofRows
private theorem box27686_10_gram456_run0_eq : (box27686_10_gram454_right.bind (run row27686Orientation.signs 6 0x84a787a375a1a471a051a341)) = box27686_10_gram456_run0 := by decide +kernel

private theorem box27686_10_gram456_run : box27686_10_gram454_right.bind (run row27686Orientation.signs 6 0x84a787a375a1a471a051a341) = box27686_10_gram456_run0 :=
  box27686_10_gram456_run0_eq

private def box27686_10_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram456_run0 0 0 1 7 (-123138678403656) false).map Grid.toRows)
private def box27686_10_gram456_left : Option (Grid 12) := box27686_10_gram456_leftRows.map Grid.ofRows
private theorem box27686_10_gram456_left_eq : splitChild? row27686Orientation.signs box27686_10_gram456_run0 0 0 1 7 (-123138678403656) false = box27686_10_gram456_left := by decide +kernel

private def box27686_10_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram456_run0 0 0 1 7 (-123138678403656) true).map Grid.toRows)
private def box27686_10_gram456_right : Option (Grid 12) := box27686_10_gram456_rightRows.map Grid.ofRows
private theorem box27686_10_gram456_right_eq : splitChild? row27686Orientation.signs box27686_10_gram456_run0 0 0 1 7 (-123138678403656) true = box27686_10_gram456_right := by decide +kernel

private def box27686_10_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram456_left.bind (run row27686Orientation.signs 20 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a4715471537143717531))).map Grid.toRows)
private def box27686_10_gram457_run0 : Option (Grid 12) := box27686_10_gram457_run0Rows.map Grid.ofRows
private theorem box27686_10_gram457_run0_eq : (box27686_10_gram456_left.bind (run row27686Orientation.signs 20 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a4715471537143717531)) = box27686_10_gram457_run0 := by decide +kernel

private theorem box27686_10_gram457_run : box27686_10_gram456_left.bind (run row27686Orientation.signs 20 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a4715471537143717531) = box27686_10_gram457_run0 :=
  box27686_10_gram457_run0_eq

def box27686_10_gram457 : Tree 12 := .close 20 0xa083a07380535371a3417031503173a8a37585a480a484938573a07375a1a4715471537143717531
private theorem box27686_10_gram457_checked : box27686_10_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram457_run (by decide +kernel)

private def box27686_10_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram456_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371))).map Grid.toRows)
private def box27686_10_gram458_run0 : Option (Grid 12) := box27686_10_gram458_run0Rows.map Grid.ofRows
private theorem box27686_10_gram458_run0_eq : (box27686_10_gram456_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371)) = box27686_10_gram458_run0 := by decide +kernel

private theorem box27686_10_gram458_run : box27686_10_gram456_right.bind (run row27686Orientation.signs 7 0xa094a983a341a0414031a4714371) = box27686_10_gram458_run0 :=
  box27686_10_gram458_run0_eq

def box27686_10_gram458 : Tree 12 := .close 7 0xa094a983a341a0414031a4714371
private theorem box27686_10_gram458_checked : box27686_10_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram456_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram458_run (by decide +kernel)

def box27686_10_gram456 : Tree 12 := .split 6 0x84a787a375a1a471a051a341 1 7 (-123138678403656) box27686_10_gram457 box27686_10_gram458
private theorem box27686_10_gram456_checked : box27686_10_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram456_run box27686_10_gram456_left_eq box27686_10_gram456_right_eq box27686_10_gram457_checked box27686_10_gram458_checked

def box27686_10_gram454 : Tree 12 := .split 18 0x87939873984084a787938493984084a787938493907380739871974087a3917343717031 1 10 (147433459880093) box27686_10_gram455 box27686_10_gram456
private theorem box27686_10_gram454_checked : box27686_10_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram454_run box27686_10_gram454_left_eq box27686_10_gram454_right_eq box27686_10_gram455_checked box27686_10_gram456_checked

private def box27686_10_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram453_right.bind (run row27686Orientation.signs 15 0x984084a78793849380739870974087a390738073a3414031437175317031))).map Grid.toRows)
private def box27686_10_gram459_run0 : Option (Grid 12) := box27686_10_gram459_run0Rows.map Grid.ofRows
private theorem box27686_10_gram459_run0_eq : (box27686_10_gram453_right.bind (run row27686Orientation.signs 15 0x984084a78793849380739870974087a390738073a3414031437175317031)) = box27686_10_gram459_run0 := by decide +kernel

private theorem box27686_10_gram459_run : box27686_10_gram453_right.bind (run row27686Orientation.signs 15 0x984084a78793849380739870974087a390738073a3414031437175317031) = box27686_10_gram459_run0 :=
  box27686_10_gram459_run0_eq

private def box27686_10_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram459_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram459_left : Option (Grid 12) := box27686_10_gram459_leftRows.map Grid.ofRows
private theorem box27686_10_gram459_left_eq : splitChild? row27686Orientation.signs box27686_10_gram459_run0 0 0 1 10 (147433459880093) false = box27686_10_gram459_left := by decide +kernel

private def box27686_10_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram459_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram459_right : Option (Grid 12) := box27686_10_gram459_rightRows.map Grid.ofRows
private theorem box27686_10_gram459_right_eq : splitChild? row27686Orientation.signs box27686_10_gram459_run0 0 0 1 10 (147433459880093) true = box27686_10_gram459_right := by decide +kernel

private def box27686_10_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram459_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341))).map Grid.toRows)
private def box27686_10_gram460_run0 : Option (Grid 12) := box27686_10_gram460_run0Rows.map Grid.ofRows
private theorem box27686_10_gram460_run0_eq : (box27686_10_gram459_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341)) = box27686_10_gram460_run0 := by decide +kernel

private theorem box27686_10_gram460_run : box27686_10_gram459_left.bind (run row27686Orientation.signs 8 0xa983a341a490a940a983a073a471a341) = box27686_10_gram460_run0 :=
  box27686_10_gram460_run0_eq

def box27686_10_gram460 : Tree 12 := .close 8 0xa983a341a490a940a983a073a471a341
private theorem box27686_10_gram460_checked : box27686_10_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram460_run (by decide +kernel)

private def box27686_10_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram459_right.bind (run row27686Orientation.signs 23 0xa983a341a490a940a37575a390a3a9839873a0735371a3414031a940a375437587a3a07375a154a1a471a051a341))).map Grid.toRows)
private def box27686_10_gram461_run0 : Option (Grid 12) := box27686_10_gram461_run0Rows.map Grid.ofRows
private theorem box27686_10_gram461_run0_eq : (box27686_10_gram459_right.bind (run row27686Orientation.signs 23 0xa983a341a490a940a37575a390a3a9839873a0735371a3414031a940a375437587a3a07375a154a1a471a051a341)) = box27686_10_gram461_run0 := by decide +kernel

private theorem box27686_10_gram461_run : box27686_10_gram459_right.bind (run row27686Orientation.signs 23 0xa983a341a490a940a37575a390a3a9839873a0735371a3414031a940a375437587a3a07375a154a1a471a051a341) = box27686_10_gram461_run0 :=
  box27686_10_gram461_run0_eq

def box27686_10_gram461 : Tree 12 := .close 23 0xa983a341a490a940a37575a390a3a9839873a0735371a3414031a940a375437587a3a07375a154a1a471a051a341
private theorem box27686_10_gram461_checked : box27686_10_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram459_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram461_run (by decide +kernel)

def box27686_10_gram459 : Tree 12 := .split 15 0x984084a78793849380739870974087a390738073a3414031437175317031 1 10 (147433459880093) box27686_10_gram460 box27686_10_gram461
private theorem box27686_10_gram459_checked : box27686_10_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram459_run box27686_10_gram459_left_eq box27686_10_gram459_right_eq box27686_10_gram460_checked box27686_10_gram461_checked

def box27686_10_gram453 : Tree 12 := .split 6 0x9740a3414031a47143717031 3 7 (25494626666839) box27686_10_gram454 box27686_10_gram459
private theorem box27686_10_gram453_checked : box27686_10_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram451_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram453_run box27686_10_gram453_left_eq box27686_10_gram453_right_eq box27686_10_gram454_checked box27686_10_gram459_checked

def box27686_10_gram451 : Tree 12 := .split 8 0x87a3a051a3414375507375a154a1a451 1 7 (-133875689375146) box27686_10_gram452 box27686_10_gram453
private theorem box27686_10_gram451_checked : box27686_10_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram451_run box27686_10_gram451_left_eq box27686_10_gram451_right_eq box27686_10_gram452_checked box27686_10_gram453_checked

def box27686_10_gram445 : Tree 12 := .split 3 0x974191737031 1 10 (135756195730783) box27686_10_gram446 box27686_10_gram451
private theorem box27686_10_gram445_checked : box27686_10_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram444_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram445_run box27686_10_gram445_left_eq box27686_10_gram445_right_eq box27686_10_gram446_checked box27686_10_gram451_checked

private def box27686_10_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram444_right.bind (run row27686Orientation.signs 4 0x5073437175317031))).map Grid.toRows)
private def box27686_10_gram462_run0 : Option (Grid 12) := box27686_10_gram462_run0Rows.map Grid.ofRows
private theorem box27686_10_gram462_run0_eq : (box27686_10_gram444_right.bind (run row27686Orientation.signs 4 0x5073437175317031)) = box27686_10_gram462_run0 := by decide +kernel

private theorem box27686_10_gram462_run : box27686_10_gram444_right.bind (run row27686Orientation.signs 4 0x5073437175317031) = box27686_10_gram462_run0 :=
  box27686_10_gram462_run0_eq

private def box27686_10_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram462_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram462_left : Option (Grid 12) := box27686_10_gram462_leftRows.map Grid.ofRows
private theorem box27686_10_gram462_left_eq : splitChild? row27686Orientation.signs box27686_10_gram462_run0 0 0 1 10 (135756195730783) false = box27686_10_gram462_left := by decide +kernel

private def box27686_10_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram462_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram462_right : Option (Grid 12) := box27686_10_gram462_rightRows.map Grid.ofRows
private theorem box27686_10_gram462_right_eq : splitChild? row27686Orientation.signs box27686_10_gram462_run0 0 0 1 10 (135756195730783) true = box27686_10_gram462_right := by decide +kernel

private def box27686_10_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram462_left.bind (run row27686Orientation.signs 5 0x4351a34154a1a471a051))).map Grid.toRows)
private def box27686_10_gram463_run0 : Option (Grid 12) := box27686_10_gram463_run0Rows.map Grid.ofRows
private theorem box27686_10_gram463_run0_eq : (box27686_10_gram462_left.bind (run row27686Orientation.signs 5 0x4351a34154a1a471a051)) = box27686_10_gram463_run0 := by decide +kernel

private theorem box27686_10_gram463_run : box27686_10_gram462_left.bind (run row27686Orientation.signs 5 0x4351a34154a1a471a051) = box27686_10_gram463_run0 :=
  box27686_10_gram463_run0_eq

private def box27686_10_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram463_run0 0 0 1 7 (-133875689375146) false).map Grid.toRows)
private def box27686_10_gram463_left : Option (Grid 12) := box27686_10_gram463_leftRows.map Grid.ofRows
private theorem box27686_10_gram463_left_eq : splitChild? row27686Orientation.signs box27686_10_gram463_run0 0 0 1 7 (-133875689375146) false = box27686_10_gram463_left := by decide +kernel

private def box27686_10_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram463_run0 0 0 1 7 (-133875689375146) true).map Grid.toRows)
private def box27686_10_gram463_right : Option (Grid 12) := box27686_10_gram463_rightRows.map Grid.ofRows
private theorem box27686_10_gram463_right_eq : splitChild? row27686Orientation.signs box27686_10_gram463_run0 0 0 1 7 (-133875689375146) true = box27686_10_gram463_right := by decide +kernel

private def box27686_10_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram463_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_10_gram464_run0 : Option (Grid 12) := box27686_10_gram464_run0Rows.map Grid.ofRows
private theorem box27686_10_gram464_run0_eq : (box27686_10_gram463_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_10_gram464_run0 := by decide +kernel

private theorem box27686_10_gram464_run : box27686_10_gram463_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_10_gram464_run0 :=
  box27686_10_gram464_run0_eq

def box27686_10_gram464 : Tree 12 := .close 2 0x71a57531
private theorem box27686_10_gram464_checked : box27686_10_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram463_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram464_run (by decide +kernel)

private def box27686_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram463_right.bind (run row27686Orientation.signs 32 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341403187a08790a490a940974098a3a98380734351a3414031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031))).map Grid.toRows)
private def box27686_10_gram465_run0 : Option (Grid 12) := box27686_10_gram465_run0Rows.map Grid.ofRows
private theorem box27686_10_gram465_run0_eq : (box27686_10_gram463_right.bind (run row27686Orientation.signs 32 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341403187a08790a490a940974098a3a98380734351a3414031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031)) = box27686_10_gram465_run0 := by decide +kernel

private def box27686_10_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram465_run0.bind (run row27686Orientation.signs 19 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341))).map Grid.toRows)
private def box27686_10_gram465_run32 : Option (Grid 12) := box27686_10_gram465_run32Rows.map Grid.ofRows
private theorem box27686_10_gram465_run32_eq : (box27686_10_gram465_run0.bind (run row27686Orientation.signs 19 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341)) = box27686_10_gram465_run32 := by decide +kernel

private theorem box27686_10_gram465_run : box27686_10_gram463_right.bind (run row27686Orientation.signs 51 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341403187a08790a490a940974098a3a98380734351a3414031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031) = box27686_10_gram465_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341403187a08790a490a940974098a3a98380734351a3414031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031 box27686_10_gram465_run0_eq (box27686_10_gram465_run32_eq)

def box27686_10_gram465 : Tree 12 := .close 51 0xa983a34198a0a490a940a983a0739073a341a4909840974080a984a78493a983a0738073a341403187a08790a490a940974098a3a98380734351a3414031a940a37598a387a3a0735471537143517051a3414031a940a375a073507375a154a1a47143717031
private theorem box27686_10_gram465_checked : box27686_10_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram463_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram465_run (by decide +kernel)

def box27686_10_gram463 : Tree 12 := .split 5 0x4351a34154a1a471a051 1 7 (-133875689375146) box27686_10_gram464 box27686_10_gram465
private theorem box27686_10_gram463_checked : box27686_10_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram463_run box27686_10_gram463_left_eq box27686_10_gram463_right_eq box27686_10_gram464_checked box27686_10_gram465_checked

private def box27686_10_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram462_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5))).map Grid.toRows)
private def box27686_10_gram466_run0 : Option (Grid 12) := box27686_10_gram466_run0Rows.map Grid.ofRows
private theorem box27686_10_gram466_run0_eq : (box27686_10_gram462_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5)) = box27686_10_gram466_run0 := by decide +kernel

private theorem box27686_10_gram466_run : box27686_10_gram462_right.bind (run row27686Orientation.signs 5 0x753171a575a1753171a5) = box27686_10_gram466_run0 :=
  box27686_10_gram466_run0_eq

def box27686_10_gram466 : Tree 12 := .close 5 0x753171a575a1753171a5
private theorem box27686_10_gram466_checked : box27686_10_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram462_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram466_run (by decide +kernel)

def box27686_10_gram462 : Tree 12 := .split 4 0x5073437175317031 1 10 (135756195730783) box27686_10_gram463 box27686_10_gram466
private theorem box27686_10_gram462_checked : box27686_10_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram444_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram462_run box27686_10_gram462_left_eq box27686_10_gram462_right_eq box27686_10_gram463_checked box27686_10_gram466_checked

def box27686_10_gram444 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (37516303597493) box27686_10_gram445 box27686_10_gram462
private theorem box27686_10_gram444_checked : box27686_10_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram442_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram444_run box27686_10_gram444_left_eq box27686_10_gram444_right_eq box27686_10_gram445_checked box27686_10_gram462_checked

def box27686_10_gram442 : Tree 12 := .split 0 0x0 1 7 (-155349711318126) box27686_10_gram443 box27686_10_gram444
private theorem box27686_10_gram442_checked : box27686_10_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram441_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram442_run box27686_10_gram442_left_eq box27686_10_gram442_right_eq box27686_10_gram443_checked box27686_10_gram444_checked

private def box27686_10_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram441_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_10_gram467_run0 : Option (Grid 12) := box27686_10_gram467_run0Rows.map Grid.ofRows
private theorem box27686_10_gram467_run0_eq : (box27686_10_gram441_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_10_gram467_run0 := by decide +kernel

private theorem box27686_10_gram467_run : box27686_10_gram441_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_10_gram467_run0 :=
  box27686_10_gram467_run0_eq

private def box27686_10_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram467_run0 0 0 1 7 (-141024285757734) false).map Grid.toRows)
private def box27686_10_gram467_left : Option (Grid 12) := box27686_10_gram467_leftRows.map Grid.ofRows
private theorem box27686_10_gram467_left_eq : splitChild? row27686Orientation.signs box27686_10_gram467_run0 0 0 1 7 (-141024285757734) false = box27686_10_gram467_left := by decide +kernel

private def box27686_10_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram467_run0 0 0 1 7 (-141024285757734) true).map Grid.toRows)
private def box27686_10_gram467_right : Option (Grid 12) := box27686_10_gram467_rightRows.map Grid.ofRows
private theorem box27686_10_gram467_right_eq : splitChild? row27686Orientation.signs box27686_10_gram467_run0 0 0 1 7 (-141024285757734) true = box27686_10_gram467_right := by decide +kernel

private def box27686_10_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram467_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_10_gram468_run0 : Option (Grid 12) := box27686_10_gram468_run0Rows.map Grid.ofRows
private theorem box27686_10_gram468_run0_eq : (box27686_10_gram467_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_10_gram468_run0 := by decide +kernel

private theorem box27686_10_gram468_run : box27686_10_gram467_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_10_gram468_run0 :=
  box27686_10_gram468_run0_eq

def box27686_10_gram468 : Tree 12 := .close 1 0x7531
private theorem box27686_10_gram468_checked : box27686_10_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram467_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram468_run (by decide +kernel)

private def box27686_10_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram467_right.bind (run row27686Orientation.signs 2 0x50739741))).map Grid.toRows)
private def box27686_10_gram469_run0 : Option (Grid 12) := box27686_10_gram469_run0Rows.map Grid.ofRows
private theorem box27686_10_gram469_run0_eq : (box27686_10_gram467_right.bind (run row27686Orientation.signs 2 0x50739741)) = box27686_10_gram469_run0 := by decide +kernel

private theorem box27686_10_gram469_run : box27686_10_gram467_right.bind (run row27686Orientation.signs 2 0x50739741) = box27686_10_gram469_run0 :=
  box27686_10_gram469_run0_eq

private def box27686_10_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram469_run0 0 0 1 10 (182465252328023) false).map Grid.toRows)
private def box27686_10_gram469_left : Option (Grid 12) := box27686_10_gram469_leftRows.map Grid.ofRows
private theorem box27686_10_gram469_left_eq : splitChild? row27686Orientation.signs box27686_10_gram469_run0 0 0 1 10 (182465252328023) false = box27686_10_gram469_left := by decide +kernel

private def box27686_10_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram469_run0 0 0 1 10 (182465252328023) true).map Grid.toRows)
private def box27686_10_gram469_right : Option (Grid 12) := box27686_10_gram469_rightRows.map Grid.ofRows
private theorem box27686_10_gram469_right_eq : splitChild? row27686Orientation.signs box27686_10_gram469_run0 0 0 1 10 (182465252328023) true = box27686_10_gram469_right := by decide +kernel

private def box27686_10_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram469_left.bind (run row27686Orientation.signs 14 0x5371437575a3a3517351537175a35471a3517351a051a47153719230))).map Grid.toRows)
private def box27686_10_gram470_run0 : Option (Grid 12) := box27686_10_gram470_run0Rows.map Grid.ofRows
private theorem box27686_10_gram470_run0_eq : (box27686_10_gram469_left.bind (run row27686Orientation.signs 14 0x5371437575a3a3517351537175a35471a3517351a051a47153719230)) = box27686_10_gram470_run0 := by decide +kernel

private theorem box27686_10_gram470_run : box27686_10_gram469_left.bind (run row27686Orientation.signs 14 0x5371437575a3a3517351537175a35471a3517351a051a47153719230) = box27686_10_gram470_run0 :=
  box27686_10_gram470_run0_eq

private def box27686_10_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram470_run0 0 0 1 7 (-126712976594950) false).map Grid.toRows)
private def box27686_10_gram470_left : Option (Grid 12) := box27686_10_gram470_leftRows.map Grid.ofRows
private theorem box27686_10_gram470_left_eq : splitChild? row27686Orientation.signs box27686_10_gram470_run0 0 0 1 7 (-126712976594950) false = box27686_10_gram470_left := by decide +kernel

private def box27686_10_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram470_run0 0 0 1 7 (-126712976594950) true).map Grid.toRows)
private def box27686_10_gram470_right : Option (Grid 12) := box27686_10_gram470_rightRows.map Grid.ofRows
private theorem box27686_10_gram470_right_eq : splitChild? row27686Orientation.signs box27686_10_gram470_run0 0 0 1 7 (-126712976594950) true = box27686_10_gram470_right := by decide +kernel

private def box27686_10_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram470_left.bind (run row27686Orientation.signs 7 0xa17575a371535371a35173517531))).map Grid.toRows)
private def box27686_10_gram471_run0 : Option (Grid 12) := box27686_10_gram471_run0Rows.map Grid.ofRows
private theorem box27686_10_gram471_run0_eq : (box27686_10_gram470_left.bind (run row27686Orientation.signs 7 0xa17575a371535371a35173517531)) = box27686_10_gram471_run0 := by decide +kernel

private theorem box27686_10_gram471_run : box27686_10_gram470_left.bind (run row27686Orientation.signs 7 0xa17575a371535371a35173517531) = box27686_10_gram471_run0 :=
  box27686_10_gram471_run0_eq

def box27686_10_gram471 : Tree 12 := .close 7 0xa17575a371535371a35173517531
private theorem box27686_10_gram471_checked : box27686_10_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram470_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram471_run (by decide +kernel)

private def box27686_10_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram470_right.bind (run row27686Orientation.signs 32 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a375a380a38493a27353714371a3517351a05170315031403132a0984084a787a375a380a38493a27353714371a351735198a375a3a4715371a351a0515031a940))).map Grid.toRows)
private def box27686_10_gram472_run0 : Option (Grid 12) := box27686_10_gram472_run0Rows.map Grid.ofRows
private theorem box27686_10_gram472_run0_eq : (box27686_10_gram470_right.bind (run row27686Orientation.signs 32 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a375a380a38493a27353714371a3517351a05170315031403132a0984084a787a375a380a38493a27353714371a351735198a375a3a4715371a351a0515031a940)) = box27686_10_gram472_run0 := by decide +kernel

private def box27686_10_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram472_run0.bind (run row27686Orientation.signs 32 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a3))).map Grid.toRows)
private def box27686_10_gram472_run32 : Option (Grid 12) := box27686_10_gram472_run32Rows.map Grid.ofRows
private theorem box27686_10_gram472_run32_eq : (box27686_10_gram472_run0.bind (run row27686Orientation.signs 32 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a3)) = box27686_10_gram472_run32 := by decide +kernel

private def box27686_10_gram472_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram472_run32.bind (run row27686Orientation.signs 12 0x437587a375a3a27390735371a3517351a051705170315031))).map Grid.toRows)
private def box27686_10_gram472_run64 : Option (Grid 12) := box27686_10_gram472_run64Rows.map Grid.ofRows
private theorem box27686_10_gram472_run64_eq : (box27686_10_gram472_run32.bind (run row27686Orientation.signs 12 0x437587a375a3a27390735371a3517351a051705170315031)) = box27686_10_gram472_run64 := by decide +kernel

private theorem box27686_10_gram472_run : box27686_10_gram470_right.bind (run row27686Orientation.signs 76 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a375a380a38493a27353714371a3517351a05170315031403132a0984084a787a375a380a38493a27353714371a351735198a375a3a4715371a351a0515031a940) = box27686_10_gram472_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a375a380a38493a27353714371a3517351a05170315031403132a0984084a787a375a380a38493a27353714371a351735198a375a3a4715371a351a0515031a940 box27686_10_gram472_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a3 box27686_10_gram472_run32_eq (box27686_10_gram472_run64_eq))

private def box27686_10_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram472_run64 0 0 1 10 (170787988178713) false).map Grid.toRows)
private def box27686_10_gram472_left : Option (Grid 12) := box27686_10_gram472_leftRows.map Grid.ofRows
private theorem box27686_10_gram472_left_eq : splitChild? row27686Orientation.signs box27686_10_gram472_run64 0 0 1 10 (170787988178713) false = box27686_10_gram472_left := by decide +kernel

private def box27686_10_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram472_run64 0 0 1 10 (170787988178713) true).map Grid.toRows)
private def box27686_10_gram472_right : Option (Grid 12) := box27686_10_gram472_rightRows.map Grid.ofRows
private theorem box27686_10_gram472_right_eq : splitChild? row27686Orientation.signs box27686_10_gram472_run64 0 0 1 10 (170787988178713) true = box27686_10_gram472_right := by decide +kernel

private def box27686_10_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram472_left.bind (run row27686Orientation.signs 32 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5a675437587a375a39873a2732173547153717351a62132a061a5a67575a390a370a3a983a2732173a34132a0a940a2739173a4715371a3517351a05132a09740))).map Grid.toRows)
private def box27686_10_gram473_run0 : Option (Grid 12) := box27686_10_gram473_run0Rows.map Grid.ofRows
private theorem box27686_10_gram473_run0_eq : (box27686_10_gram472_left.bind (run row27686Orientation.signs 32 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5a675437587a375a39873a2732173547153717351a62132a061a5a67575a390a370a3a983a2732173a34132a0a940a2739173a4715371a3517351a05132a09740)) = box27686_10_gram473_run0 := by decide +kernel

private def box27686_10_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram473_run0.bind (run row27686Orientation.signs 32 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5))).map Grid.toRows)
private def box27686_10_gram473_run32 : Option (Grid 12) := box27686_10_gram473_run32Rows.map Grid.ofRows
private theorem box27686_10_gram473_run32_eq : (box27686_10_gram473_run0.bind (run row27686Orientation.signs 32 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5)) = box27686_10_gram473_run32 := by decide +kernel

private def box27686_10_gram473_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram473_run32.bind (run row27686Orientation.signs 6 0xa965a69395739562632192a0))).map Grid.toRows)
private def box27686_10_gram473_run64 : Option (Grid 12) := box27686_10_gram473_run64Rows.map Grid.ofRows
private theorem box27686_10_gram473_run64_eq : (box27686_10_gram473_run32.bind (run row27686Orientation.signs 6 0xa965a69395739562632192a0)) = box27686_10_gram473_run64 := by decide +kernel

private theorem box27686_10_gram473_run : box27686_10_gram472_left.bind (run row27686Orientation.signs 70 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5a675437587a375a39873a2732173547153717351a62132a061a5a67575a390a370a3a983a2732173a34132a0a940a2739173a4715371a3517351a05132a09740) = box27686_10_gram473_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5a675437587a375a39873a2732173547153717351a62132a061a5a67575a390a370a3a983a2732173a34132a0a940a2739173a4715371a3517351a05132a09740 box27686_10_gram473_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5 box27686_10_gram473_run32_eq (box27686_10_gram473_run64_eq))

def box27686_10_gram473 : Tree 12 := .close 70 0xa965a69395739562632192a096b861a596a396716371a651a62186217621632132a09740914061a590a376a2a651a051703150314031a62161a5a2738273527321736372a62132a0a94061a5a675437587a375a39873a2732173547153717351a62132a061a5a67575a390a370a3a983a2732173a34132a0a940a2739173a4715371a3517351a05132a09740
private theorem box27686_10_gram473_checked : box27686_10_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram473_run (by decide +kernel)

private def box27686_10_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram472_right.bind (run row27686Orientation.signs 32 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a27352739173637254715371a3517351a05170315031403132a0a94097409140b3a8b398437587a375a390a370a3a9839873a273a4715371a3517351a05170315031403132a0a9409740))).map Grid.toRows)
private def box27686_10_gram474_run0 : Option (Grid 12) := box27686_10_gram474_run0Rows.map Grid.ofRows
private theorem box27686_10_gram474_run0_eq : (box27686_10_gram472_right.bind (run row27686Orientation.signs 32 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a27352739173637254715371a3517351a05170315031403132a0a94097409140b3a8b398437587a375a390a370a3a9839873a273a4715371a3517351a05170315031403132a0a9409740)) = box27686_10_gram474_run0 := by decide +kernel

private def box27686_10_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram474_run0.bind (run row27686Orientation.signs 32 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a2735273917363725471))).map Grid.toRows)
private def box27686_10_gram474_run32 : Option (Grid 12) := box27686_10_gram474_run32Rows.map Grid.ofRows
private theorem box27686_10_gram474_run32_eq : (box27686_10_gram474_run0.bind (run row27686Orientation.signs 32 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a2735273917363725471)) = box27686_10_gram474_run32 := by decide +kernel

private def box27686_10_gram474_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram474_run32.bind (run row27686Orientation.signs 20 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873))).map Grid.toRows)
private def box27686_10_gram474_run64 : Option (Grid 12) := box27686_10_gram474_run64Rows.map Grid.ofRows
private theorem box27686_10_gram474_run64_eq : (box27686_10_gram474_run32.bind (run row27686Orientation.signs 20 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873)) = box27686_10_gram474_run64 := by decide +kernel

private theorem box27686_10_gram474_run : box27686_10_gram472_right.bind (run row27686Orientation.signs 84 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a27352739173637254715371a3517351a05170315031403132a0a94097409140b3a8b398437587a375a390a370a3a9839873a273a4715371a3517351a05170315031403132a0a9409740) = box27686_10_gram474_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a27352739173637254715371a3517351a05170315031403132a0a94097409140b3a8b398437587a375a390a370a3a9839873a273a4715371a3517351a05170315031403132a0a9409740 box27686_10_gram474_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a2735273917363725471 box27686_10_gram474_run32_eq (box27686_10_gram474_run64_eq))

def box27686_10_gram474 : Tree 12 := .close 84 0xb1626152b132b26132a0b3a9b1a8b398b19852b661a5a675b26575a3b2a381a3b193ba83a9839873b573a27352732173a65391436352b7815371a3517351a051503132a0a9409740b7a8b3a8b398437587a375a381a390a38793b1939873a27352739173637254715371a3517351a05170315031403132a0a94097409140b3a8b398437587a375a390a370a3a9839873a273a4715371a3517351a05170315031403132a0a9409740
private theorem box27686_10_gram474_checked : box27686_10_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram472_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram474_run (by decide +kernel)

def box27686_10_gram472 : Tree 12 := .split 76 0x437587a375a3a27390735371a3517351a051705170315031403132a09740437575a38793a27354715371a3517351703132a075a3a2735371a35132a0974075a3a2735371a35132a075a3a2735371a35132a0984084a787a375a380a38493a27353714371a3517351a05170315031403132a0984084a787a375a380a38493a27353714371a351735198a375a3a4715371a351a0515031a940 1 10 (170787988178713) box27686_10_gram473 box27686_10_gram474
private theorem box27686_10_gram472_checked : box27686_10_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram470_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram472_run box27686_10_gram472_left_eq box27686_10_gram472_right_eq box27686_10_gram473_checked box27686_10_gram474_checked

def box27686_10_gram470 : Tree 12 := .split 14 0x5371437575a3a3517351537175a35471a3517351a051a47153719230 1 7 (-126712976594950) box27686_10_gram471 box27686_10_gram472
private theorem box27686_10_gram470_checked : box27686_10_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram469_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram470_run box27686_10_gram470_left_eq box27686_10_gram470_right_eq box27686_10_gram471_checked box27686_10_gram472_checked

private def box27686_10_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram469_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_10_gram475_run0 : Option (Grid 12) := box27686_10_gram475_run0Rows.map Grid.ofRows
private theorem box27686_10_gram475_run0_eq : (box27686_10_gram469_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_10_gram475_run0 := by decide +kernel

private theorem box27686_10_gram475_run : box27686_10_gram469_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_10_gram475_run0 :=
  box27686_10_gram475_run0_eq

def box27686_10_gram475 : Tree 12 := .close 1 0xa031
private theorem box27686_10_gram475_checked : box27686_10_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram469_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram475_run (by decide +kernel)

def box27686_10_gram469 : Tree 12 := .split 2 0x50739741 1 10 (182465252328023) box27686_10_gram470 box27686_10_gram475
private theorem box27686_10_gram469_checked : box27686_10_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram467_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram469_run box27686_10_gram469_left_eq box27686_10_gram469_right_eq box27686_10_gram470_checked box27686_10_gram475_checked

def box27686_10_gram467 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-141024285757734) box27686_10_gram468 box27686_10_gram469
private theorem box27686_10_gram467_checked : box27686_10_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram467_run box27686_10_gram467_left_eq box27686_10_gram467_right_eq box27686_10_gram468_checked box27686_10_gram469_checked

def box27686_10_gram441 : Tree 12 := .split 2 0x71307031 1 10 (159110724029403) box27686_10_gram442 box27686_10_gram467
private theorem box27686_10_gram441_checked : box27686_10_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram440_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram441_run box27686_10_gram441_left_eq box27686_10_gram441_right_eq box27686_10_gram442_checked box27686_10_gram467_checked

private def box27686_10_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram440_right.bind (run row27686Orientation.signs 3 0x307171a57531))).map Grid.toRows)
private def box27686_10_gram476_run0 : Option (Grid 12) := box27686_10_gram476_run0Rows.map Grid.ofRows
private theorem box27686_10_gram476_run0_eq : (box27686_10_gram440_right.bind (run row27686Orientation.signs 3 0x307171a57531)) = box27686_10_gram476_run0 := by decide +kernel

private theorem box27686_10_gram476_run : box27686_10_gram440_right.bind (run row27686Orientation.signs 3 0x307171a57531) = box27686_10_gram476_run0 :=
  box27686_10_gram476_run0_eq

def box27686_10_gram476 : Tree 12 := .close 3 0x307171a57531
private theorem box27686_10_gram476_checked : box27686_10_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram440_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram476_run (by decide +kernel)

def box27686_10_gram440 : Tree 12 := .split 0 0x0 3 7 (61559657458800) box27686_10_gram441 box27686_10_gram476
theorem box27686_10_gram440_checked : box27686_10_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram394_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram440_run box27686_10_gram440_left_eq box27686_10_gram440_right_eq box27686_10_gram441_checked box27686_10_gram476_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
