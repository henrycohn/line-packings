module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram437_run : box27686_19_gram436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram436_left

private def box27686_19_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram436_left 0 0 3 7 (5276488015076) false).map Grid.toRows)
private def box27686_19_gram437_left : Option (Grid 12) := box27686_19_gram437_leftRows.map Grid.ofRows
private theorem box27686_19_gram437_left_eq : splitChild? row27686Orientation.signs box27686_19_gram436_left 0 0 3 7 (5276488015076) false = box27686_19_gram437_left := by decide +kernel

private def box27686_19_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram436_left 0 0 3 7 (5276488015076) true).map Grid.toRows)
private def box27686_19_gram437_right : Option (Grid 12) := box27686_19_gram437_rightRows.map Grid.ofRows
private theorem box27686_19_gram437_right_eq : splitChild? row27686Orientation.signs box27686_19_gram436_left 0 0 3 7 (5276488015076) true = box27686_19_gram437_right := by decide +kernel

private def box27686_19_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram437_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_19_gram438_run0 : Option (Grid 12) := box27686_19_gram438_run0Rows.map Grid.ofRows
private theorem box27686_19_gram438_run0_eq : (box27686_19_gram437_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_19_gram438_run0 := by decide +kernel

private theorem box27686_19_gram438_run : box27686_19_gram437_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_19_gram438_run0 :=
  box27686_19_gram438_run0_eq

private def box27686_19_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram438_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram438_left : Option (Grid 12) := box27686_19_gram438_leftRows.map Grid.ofRows
private theorem box27686_19_gram438_left_eq : splitChild? row27686Orientation.signs box27686_19_gram438_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram438_left := by decide +kernel

private def box27686_19_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram438_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram438_right : Option (Grid 12) := box27686_19_gram438_rightRows.map Grid.ofRows
private theorem box27686_19_gram438_right_eq : splitChild? row27686Orientation.signs box27686_19_gram438_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram438_right := by decide +kernel

private def box27686_19_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram438_left.bind (run row27686Orientation.signs 24 0x9073987397a38793a9839840974084a7879384938073809198714031a940974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram439_run0 : Option (Grid 12) := box27686_19_gram439_run0Rows.map Grid.ofRows
private theorem box27686_19_gram439_run0_eq : (box27686_19_gram438_left.bind (run row27686Orientation.signs 24 0x9073987397a38793a9839840974084a7879384938073809198714031a940974087a3a0739143a471a371437197417031)) = box27686_19_gram439_run0 := by decide +kernel

private theorem box27686_19_gram439_run : box27686_19_gram438_left.bind (run row27686Orientation.signs 24 0x9073987397a38793a9839840974084a7879384938073809198714031a940974087a3a0739143a471a371437197417031) = box27686_19_gram439_run0 :=
  box27686_19_gram439_run0_eq

private def box27686_19_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram439_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram439_left : Option (Grid 12) := box27686_19_gram439_leftRows.map Grid.ofRows
private theorem box27686_19_gram439_left_eq : splitChild? row27686Orientation.signs box27686_19_gram439_run0 0 0 1 10 (127148088925996) false = box27686_19_gram439_left := by decide +kernel

private def box27686_19_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram439_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram439_right : Option (Grid 12) := box27686_19_gram439_rightRows.map Grid.ofRows
private theorem box27686_19_gram439_right_eq : splitChild? row27686Orientation.signs box27686_19_gram439_run0 0 0 1 10 (127148088925996) true = box27686_19_gram439_right := by decide +kernel

private def box27686_19_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram439_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341))).map Grid.toRows)
private def box27686_19_gram440_run0 : Option (Grid 12) := box27686_19_gram440_run0Rows.map Grid.ofRows
private theorem box27686_19_gram440_run0_eq : (box27686_19_gram439_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341)) = box27686_19_gram440_run0 := by decide +kernel

private theorem box27686_19_gram440_run : box27686_19_gram439_left.bind (run row27686Orientation.signs 5 0xa094a983a471a371a341) = box27686_19_gram440_run0 :=
  box27686_19_gram440_run0_eq

def box27686_19_gram440 : Tree 12 := .close 5 0xa094a983a471a371a341
private theorem box27686_19_gram440_checked : box27686_19_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram439_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram440_run (by decide +kernel)

private def box27686_19_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram439_right.bind (run row27686Orientation.signs 16 0xa983a341a490a370a940a09490a3a983a341a041a490a094a983a471a371a041))).map Grid.toRows)
private def box27686_19_gram441_run0 : Option (Grid 12) := box27686_19_gram441_run0Rows.map Grid.ofRows
private theorem box27686_19_gram441_run0_eq : (box27686_19_gram439_right.bind (run row27686Orientation.signs 16 0xa983a341a490a370a940a09490a3a983a341a041a490a094a983a471a371a041)) = box27686_19_gram441_run0 := by decide +kernel

private theorem box27686_19_gram441_run : box27686_19_gram439_right.bind (run row27686Orientation.signs 16 0xa983a341a490a370a940a09490a3a983a341a041a490a094a983a471a371a041) = box27686_19_gram441_run0 :=
  box27686_19_gram441_run0_eq

def box27686_19_gram441 : Tree 12 := .close 16 0xa983a341a490a370a940a09490a3a983a341a041a490a094a983a471a371a041
private theorem box27686_19_gram441_checked : box27686_19_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram439_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram441_run (by decide +kernel)

def box27686_19_gram439 : Tree 12 := .split 24 0x9073987397a38793a9839840974084a7879384938073809198714031a940974087a3a0739143a471a371437197417031 1 10 (127148088925996) box27686_19_gram440 box27686_19_gram441
private theorem box27686_19_gram439_checked : box27686_19_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram438_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram439_run box27686_19_gram439_left_eq box27686_19_gram439_right_eq box27686_19_gram440_checked box27686_19_gram441_checked

private def box27686_19_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram438_right.bind (run row27686Orientation.signs 21 0x879384939840847184a7879384939871a9409740807397314031327087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram442_run0 : Option (Grid 12) := box27686_19_gram442_run0Rows.map Grid.ofRows
private theorem box27686_19_gram442_run0_eq : (box27686_19_gram438_right.bind (run row27686Orientation.signs 21 0x879384939840847184a7879384939871a9409740807397314031327087a3a0739143a471a37143717031)) = box27686_19_gram442_run0 := by decide +kernel

private theorem box27686_19_gram442_run : box27686_19_gram438_right.bind (run row27686Orientation.signs 21 0x879384939840847184a7879384939871a9409740807397314031327087a3a0739143a471a37143717031) = box27686_19_gram442_run0 :=
  box27686_19_gram442_run0_eq

private def box27686_19_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram442_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram442_left : Option (Grid 12) := box27686_19_gram442_leftRows.map Grid.ofRows
private theorem box27686_19_gram442_left_eq : splitChild? row27686Orientation.signs box27686_19_gram442_run0 0 0 1 10 (127148088925996) false = box27686_19_gram442_left := by decide +kernel

private def box27686_19_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram442_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram442_right : Option (Grid 12) := box27686_19_gram442_rightRows.map Grid.ofRows
private theorem box27686_19_gram442_right_eq : splitChild? row27686Orientation.signs box27686_19_gram442_run0 0 0 1 10 (127148088925996) true = box27686_19_gram442_right := by decide +kernel

private def box27686_19_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram442_left.bind (run row27686Orientation.signs 30 0xa094a084a983a0738073809184717051a341a4909140981050a991a490a4a094957497a387a395a390a380a3a983a073507375a154a1a471a371a341))).map Grid.toRows)
private def box27686_19_gram443_run0 : Option (Grid 12) := box27686_19_gram443_run0Rows.map Grid.ofRows
private theorem box27686_19_gram443_run0_eq : (box27686_19_gram442_left.bind (run row27686Orientation.signs 30 0xa094a084a983a0738073809184717051a341a4909140981050a991a490a4a094957497a387a395a390a380a3a983a073507375a154a1a471a371a341)) = box27686_19_gram443_run0 := by decide +kernel

private theorem box27686_19_gram443_run : box27686_19_gram442_left.bind (run row27686Orientation.signs 30 0xa094a084a983a0738073809184717051a341a4909140981050a991a490a4a094957497a387a395a390a380a3a983a073507375a154a1a471a371a341) = box27686_19_gram443_run0 :=
  box27686_19_gram443_run0_eq

def box27686_19_gram443 : Tree 12 := .close 30 0xa094a084a983a0738073809184717051a341a4909140981050a991a490a4a094957497a387a395a390a380a3a983a073507375a154a1a471a371a341
private theorem box27686_19_gram443_checked : box27686_19_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram443_run (by decide +kernel)

private def box27686_19_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram442_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b57381738471874192a0a940b3a9b398b79490a3b783978398738173a05187415031a940b39887a392a390a3a9839873a2735273817350735371a341a041a94087a375a1a471a371))).map Grid.toRows)
private def box27686_19_gram444_run0 : Option (Grid 12) := box27686_19_gram444_run0Rows.map Grid.ofRows
private theorem box27686_19_gram444_run0_eq : (box27686_19_gram442_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b57381738471874192a0a940b3a9b398b79490a3b783978398738173a05187415031a940b39887a392a390a3a9839873a2735273817350735371a341a041a94087a375a1a471a371)) = box27686_19_gram444_run0 := by decide +kernel

private def box27686_19_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram444_run0.bind (run row27686Orientation.signs 18 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b573817384718741))).map Grid.toRows)
private def box27686_19_gram444_run32 : Option (Grid 12) := box27686_19_gram444_run32Rows.map Grid.ofRows
private theorem box27686_19_gram444_run32_eq : (box27686_19_gram444_run0.bind (run row27686Orientation.signs 18 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b573817384718741)) = box27686_19_gram444_run32 := by decide +kernel

private theorem box27686_19_gram444_run : box27686_19_gram442_right.bind (run row27686Orientation.signs 50 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b57381738471874192a0a940b3a9b398b79490a3b783978398738173a05187415031a940b39887a392a390a3a9839873a2735273817350735371a341a041a94087a375a1a471a371) = box27686_19_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b57381738471874192a0a940b3a9b398b79490a3b783978398738173a05187415031a940b39887a392a390a3a9839873a2735273817350735371a341a041a94087a375a1a471a371 box27686_19_gram444_run0_eq (box27686_19_gram444_run32_eq)

def box27686_19_gram444 : Tree 12 := .close 50 0x52b6b573b273b732b7a8b2a8b265b5738273b792ba328741b3a9b265b57381738471874192a0a940b3a9b398b79490a3b783978398738173a05187415031a940b39887a392a390a3a9839873a2735273817350735371a341a041a94087a375a1a471a371
private theorem box27686_19_gram444_checked : box27686_19_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram442_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram444_run (by decide +kernel)

def box27686_19_gram442 : Tree 12 := .split 21 0x879384939840847184a7879384939871a9409740807397314031327087a3a0739143a471a37143717031 1 10 (127148088925996) box27686_19_gram443 box27686_19_gram444
private theorem box27686_19_gram442_checked : box27686_19_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram438_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram442_run box27686_19_gram442_left_eq box27686_19_gram442_right_eq box27686_19_gram443_checked box27686_19_gram444_checked

def box27686_19_gram438 : Tree 12 := .split 2 0x91434371 1 7 (-104195473702613) box27686_19_gram439 box27686_19_gram442
private theorem box27686_19_gram438_checked : box27686_19_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram437_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram438_run box27686_19_gram438_left_eq box27686_19_gram438_right_eq box27686_19_gram439_checked box27686_19_gram442_checked

private theorem box27686_19_gram445_run : box27686_19_gram437_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram437_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram437_right

private def box27686_19_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram437_right 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram445_left : Option (Grid 12) := box27686_19_gram445_leftRows.map Grid.ofRows
private theorem box27686_19_gram445_left_eq : splitChild? row27686Orientation.signs box27686_19_gram437_right 0 0 1 7 (-104195473702613) false = box27686_19_gram445_left := by decide +kernel

private def box27686_19_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram437_right 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram445_right : Option (Grid 12) := box27686_19_gram445_rightRows.map Grid.ofRows
private theorem box27686_19_gram445_right_eq : splitChild? row27686Orientation.signs box27686_19_gram437_right 0 0 1 7 (-104195473702613) true = box27686_19_gram445_right := by decide +kernel

private def box27686_19_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram445_left.bind (run row27686Orientation.signs 32 0xa094a0848493a9838073a371437173a884a7a38787a38793a37173a8a38787a38793a341a490a9409740a983987390739740981087a3a0738073a341403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram446_run0 : Option (Grid 12) := box27686_19_gram446_run0Rows.map Grid.ofRows
private theorem box27686_19_gram446_run0_eq : (box27686_19_gram445_left.bind (run row27686Orientation.signs 32 0xa094a0848493a9838073a371437173a884a7a38787a38793a37173a8a38787a38793a341a490a9409740a983987390739740981087a3a0738073a341403187a39143a471a371437197417031)) = box27686_19_gram446_run0 := by decide +kernel

private def box27686_19_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram446_run0.bind (run row27686Orientation.signs 6 0xa094a0848493a9838073a371))).map Grid.toRows)
private def box27686_19_gram446_run32 : Option (Grid 12) := box27686_19_gram446_run32Rows.map Grid.ofRows
private theorem box27686_19_gram446_run32_eq : (box27686_19_gram446_run0.bind (run row27686Orientation.signs 6 0xa094a0848493a9838073a371)) = box27686_19_gram446_run32 := by decide +kernel

private theorem box27686_19_gram446_run : box27686_19_gram445_left.bind (run row27686Orientation.signs 38 0xa094a0848493a9838073a371437173a884a7a38787a38793a37173a8a38787a38793a341a490a9409740a983987390739740981087a3a0738073a341403187a39143a471a371437197417031) = box27686_19_gram446_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa094a0848493a9838073a371437173a884a7a38787a38793a37173a8a38787a38793a341a490a9409740a983987390739740981087a3a0738073a341403187a39143a471a371437197417031 box27686_19_gram446_run0_eq (box27686_19_gram446_run32_eq)

def box27686_19_gram446 : Tree 12 := .close 38 0xa094a0848493a9838073a371437173a884a7a38787a38793a37173a8a38787a38793a341a490a9409740a983987390739740981087a3a0738073a341403187a39143a471a371437197417031
private theorem box27686_19_gram446_checked : box27686_19_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram446_run (by decide +kernel)

private def box27686_19_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram445_right.bind (run row27686Orientation.signs 22 0xa9409073b39897a38793a98398739871a9409740914087a3a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram447_run0 : Option (Grid 12) := box27686_19_gram447_run0Rows.map Grid.ofRows
private theorem box27686_19_gram447_run0_eq : (box27686_19_gram445_right.bind (run row27686Orientation.signs 22 0xa9409073b39897a38793a98398739871a9409740914087a3a073a3419731403132709143a471a37143717031)) = box27686_19_gram447_run0 := by decide +kernel

private theorem box27686_19_gram447_run : box27686_19_gram445_right.bind (run row27686Orientation.signs 22 0xa9409073b39897a38793a98398739871a9409740914087a3a073a3419731403132709143a471a37143717031) = box27686_19_gram447_run0 :=
  box27686_19_gram447_run0_eq

private def box27686_19_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram447_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram447_left : Option (Grid 12) := box27686_19_gram447_leftRows.map Grid.ofRows
private theorem box27686_19_gram447_left_eq : splitChild? row27686Orientation.signs box27686_19_gram447_run0 0 0 1 10 (127148088925996) false = box27686_19_gram447_left := by decide +kernel

private def box27686_19_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram447_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram447_right : Option (Grid 12) := box27686_19_gram447_rightRows.map Grid.ofRows
private theorem box27686_19_gram447_right_eq : splitChild? row27686Orientation.signs box27686_19_gram447_run0 0 0 1 10 (127148088925996) true = box27686_19_gram447_right := by decide +kernel

private def box27686_19_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram447_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a390a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_19_gram448_run0 : Option (Grid 12) := box27686_19_gram448_run0Rows.map Grid.ofRows
private theorem box27686_19_gram448_run0_eq : (box27686_19_gram447_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a390a3a983a073a471a371a341)) = box27686_19_gram448_run0 := by decide +kernel

private theorem box27686_19_gram448_run : box27686_19_gram447_left.bind (run row27686Orientation.signs 10 0x30a7a387a09487a390a3a983a073a471a371a341) = box27686_19_gram448_run0 :=
  box27686_19_gram448_run0_eq

def box27686_19_gram448 : Tree 12 := .close 10 0x30a7a387a09487a390a3a983a073a471a371a341
private theorem box27686_19_gram448_checked : box27686_19_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram448_run (by decide +kernel)

private def box27686_19_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram447_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba81b781a341a490b398b198b794917498a397a390a38793b193a9839873527391738173a0735371a341a9409740917497a387a390a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_19_gram449_run0 : Option (Grid 12) := box27686_19_gram449_run0Rows.map Grid.ofRows
private theorem box27686_19_gram449_run0_eq : (box27686_19_gram447_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273ba81b781a341a490b398b198b794917498a397a390a38793b193a9839873527391738173a0735371a341a9409740917497a387a390a3a983a07375a1a471a341)) = box27686_19_gram449_run0 := by decide +kernel

private def box27686_19_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram449_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573a273))).map Grid.toRows)
private def box27686_19_gram449_run32 : Option (Grid 12) := box27686_19_gram449_run32Rows.map Grid.ofRows
private theorem box27686_19_gram449_run32_eq : (box27686_19_gram449_run0.bind (run row27686Orientation.signs 5 0x52b6b265b2a3b573a273)) = box27686_19_gram449_run32 := by decide +kernel

private theorem box27686_19_gram449_run : box27686_19_gram447_right.bind (run row27686Orientation.signs 37 0x52b6b265b2a3b573a273ba81b781a341a490b398b198b794917498a397a390a38793b193a9839873527391738173a0735371a341a9409740917497a387a390a3a983a07375a1a471a341) = box27686_19_gram449_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b2a3b573a273ba81b781a341a490b398b198b794917498a397a390a38793b193a9839873527391738173a0735371a341a9409740917497a387a390a3a983a07375a1a471a341 box27686_19_gram449_run0_eq (box27686_19_gram449_run32_eq)

def box27686_19_gram449 : Tree 12 := .close 37 0x52b6b265b2a3b573a273ba81b781a341a490b398b198b794917498a397a390a38793b193a9839873527391738173a0735371a341a9409740917497a387a390a3a983a07375a1a471a341
private theorem box27686_19_gram449_checked : box27686_19_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram449_run (by decide +kernel)

def box27686_19_gram447 : Tree 12 := .split 22 0xa9409073b39897a38793a98398739871a9409740914087a3a073a3419731403132709143a471a37143717031 1 10 (127148088925996) box27686_19_gram448 box27686_19_gram449
private theorem box27686_19_gram447_checked : box27686_19_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram447_run box27686_19_gram447_left_eq box27686_19_gram447_right_eq box27686_19_gram448_checked box27686_19_gram449_checked

def box27686_19_gram445 : Tree 12 := .split 0 0x0 1 7 (-104195473702613) box27686_19_gram446 box27686_19_gram447
private theorem box27686_19_gram445_checked : box27686_19_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram437_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram445_run box27686_19_gram445_left_eq box27686_19_gram445_right_eq box27686_19_gram446_checked box27686_19_gram447_checked

def box27686_19_gram437 : Tree 12 := .split 0 0x0 3 7 (5276488015076) box27686_19_gram438 box27686_19_gram445
theorem box27686_19_gram437_checked : box27686_19_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram436_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram437_run box27686_19_gram437_left_eq box27686_19_gram437_right_eq box27686_19_gram438_checked box27686_19_gram445_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
