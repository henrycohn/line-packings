module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram507_left.bind (run row27686Orientation.signs 4 0xa9419541a4714371))).map Grid.toRows)
private def box27686_2_gram508_run0 : Option (Grid 12) := box27686_2_gram508_run0Rows.map Grid.ofRows
private theorem box27686_2_gram508_run0_eq : (box27686_2_gram507_left.bind (run row27686Orientation.signs 4 0xa9419541a4714371)) = box27686_2_gram508_run0 := by decide +kernel

private theorem box27686_2_gram508_run : box27686_2_gram507_left.bind (run row27686Orientation.signs 4 0xa9419541a4714371) = box27686_2_gram508_run0 :=
  box27686_2_gram508_run0_eq

private def box27686_2_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram508_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram508_left : Option (Grid 12) := box27686_2_gram508_leftRows.map Grid.ofRows
private theorem box27686_2_gram508_left_eq : splitChild? row27686Orientation.signs box27686_2_gram508_run0 0 0 1 10 (133219048460435) false = box27686_2_gram508_left := by decide +kernel

private def box27686_2_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram508_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram508_right : Option (Grid 12) := box27686_2_gram508_rightRows.map Grid.ofRows
private theorem box27686_2_gram508_right_eq : splitChild? row27686Orientation.signs box27686_2_gram508_run0 0 0 1 10 (133219048460435) true = box27686_2_gram508_right := by decide +kernel

private def box27686_2_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram508_left.bind (run row27686Orientation.signs 4 0x5471a34175a1a471))).map Grid.toRows)
private def box27686_2_gram509_run0 : Option (Grid 12) := box27686_2_gram509_run0Rows.map Grid.ofRows
private theorem box27686_2_gram509_run0_eq : (box27686_2_gram508_left.bind (run row27686Orientation.signs 4 0x5471a34175a1a471)) = box27686_2_gram509_run0 := by decide +kernel

private theorem box27686_2_gram509_run : box27686_2_gram508_left.bind (run row27686Orientation.signs 4 0x5471a34175a1a471) = box27686_2_gram509_run0 :=
  box27686_2_gram509_run0_eq

private def box27686_2_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram509_run0 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram509_left : Option (Grid 12) := box27686_2_gram509_leftRows.map Grid.ofRows
private theorem box27686_2_gram509_left_eq : splitChild? row27686Orientation.signs box27686_2_gram509_run0 0 0 3 7 (22388331805466) false = box27686_2_gram509_left := by decide +kernel

private def box27686_2_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram509_run0 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram509_right : Option (Grid 12) := box27686_2_gram509_rightRows.map Grid.ofRows
private theorem box27686_2_gram509_right_eq : splitChild? row27686Orientation.signs box27686_2_gram509_run0 0 0 3 7 (22388331805466) true = box27686_2_gram509_right := by decide +kernel

private def box27686_2_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram509_left.bind (run row27686Orientation.signs 32 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a940984084a587a3a9838573a07380738741a341a4908493a98398408493984084a5849385738073a940981087a3a0738073a051a341403187a350739143a37143717031))).map Grid.toRows)
private def box27686_2_gram510_run0 : Option (Grid 12) := box27686_2_gram510_run0Rows.map Grid.ofRows
private theorem box27686_2_gram510_run0_eq : (box27686_2_gram509_left.bind (run row27686Orientation.signs 32 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a940984084a587a3a9838573a07380738741a341a4908493a98398408493984084a5849385738073a940981087a3a0738073a051a341403187a350739143a37143717031)) = box27686_2_gram510_run0 := by decide +kernel

private def box27686_2_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram510_run0.bind (run row27686Orientation.signs 32 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a9409840))).map Grid.toRows)
private def box27686_2_gram510_run32 : Option (Grid 12) := box27686_2_gram510_run32Rows.map Grid.ofRows
private theorem box27686_2_gram510_run32_eq : (box27686_2_gram510_run0.bind (run row27686Orientation.signs 32 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a9409840)) = box27686_2_gram510_run32 := by decide +kernel

private def box27686_2_gram510_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram510_run32.bind (run row27686Orientation.signs 27 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a5))).map Grid.toRows)
private def box27686_2_gram510_run64 : Option (Grid 12) := box27686_2_gram510_run64Rows.map Grid.ofRows
private theorem box27686_2_gram510_run64_eq : (box27686_2_gram510_run32.bind (run row27686Orientation.signs 27 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a5)) = box27686_2_gram510_run64 := by decide +kernel

private theorem box27686_2_gram510_run : box27686_2_gram509_left.bind (run row27686Orientation.signs 91 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a940984084a587a3a9838573a07380738741a341a4908493a98398408493984084a5849385738073a940981087a3a0738073a051a341403187a350739143a37143717031) = box27686_2_gram510_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a940984084a587a3a9838573a07380738741a341a4908493a98398408493984084a5849385738073a940981087a3a0738073a051a341403187a350739143a37143717031 box27686_2_gram510_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a9409840 box27686_2_gram510_run32_eq (box27686_2_gram510_run64_eq))

private def box27686_2_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram510_run64 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram510_left : Option (Grid 12) := box27686_2_gram510_leftRows.map Grid.ofRows
private theorem box27686_2_gram510_left_eq : splitChild? row27686Orientation.signs box27686_2_gram510_run64 0 0 1 7 (-97657554191197) false = box27686_2_gram510_left := by decide +kernel

private def box27686_2_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram510_run64 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram510_right : Option (Grid 12) := box27686_2_gram510_rightRows.map Grid.ofRows
private theorem box27686_2_gram510_right_eq : splitChild? row27686Orientation.signs box27686_2_gram510_run64 0 0 1 7 (-97657554191197) true = box27686_2_gram510_right := by decide +kernel

private def box27686_2_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram510_left.bind (run row27686Orientation.signs 15 0xa0848493a0839873807387a18091a4718471a371437197317031a4909810))).map Grid.toRows)
private def box27686_2_gram511_run0 : Option (Grid 12) := box27686_2_gram511_run0Rows.map Grid.ofRows
private theorem box27686_2_gram511_run0_eq : (box27686_2_gram510_left.bind (run row27686Orientation.signs 15 0xa0848493a0839873807387a18091a4718471a371437197317031a4909810)) = box27686_2_gram511_run0 := by decide +kernel

private theorem box27686_2_gram511_run : box27686_2_gram510_left.bind (run row27686Orientation.signs 15 0xa0848493a0839873807387a18091a4718471a371437197317031a4909810) = box27686_2_gram511_run0 :=
  box27686_2_gram511_run0_eq

def box27686_2_gram511 : Tree 12 := .close 15 0xa0848493a0839873807387a18091a4718471a371437197317031a4909810
private theorem box27686_2_gram511_checked : box27686_2_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram511_run (by decide +kernel)

private def box27686_2_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram510_right.bind (run row27686Orientation.signs 14 0x30a880a4a0948493a983a07380738091a4718471a371437170319810))).map Grid.toRows)
private def box27686_2_gram512_run0 : Option (Grid 12) := box27686_2_gram512_run0Rows.map Grid.ofRows
private theorem box27686_2_gram512_run0_eq : (box27686_2_gram510_right.bind (run row27686Orientation.signs 14 0x30a880a4a0948493a983a07380738091a4718471a371437170319810)) = box27686_2_gram512_run0 := by decide +kernel

private theorem box27686_2_gram512_run : box27686_2_gram510_right.bind (run row27686Orientation.signs 14 0x30a880a4a0948493a983a07380738091a4718471a371437170319810) = box27686_2_gram512_run0 :=
  box27686_2_gram512_run0_eq

def box27686_2_gram512 : Tree 12 := .close 14 0x30a880a4a0948493a983a07380738091a4718471a371437170319810
private theorem box27686_2_gram512_checked : box27686_2_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram510_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram512_run (by decide +kernel)

def box27686_2_gram510 : Tree 12 := .split 91 0x84a59174a9839783857387a1984084a587a385739173a07380738741a341a49084a597a387a38493a9838573a341a490a940984084a587a3a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490984084a587a38493a9838573a07380738741a341a490a940984084a587a3a9838573a07380738741a341a4908493a98398408493984084a5849385738073a940981087a3a0738073a051a341403187a350739143a37143717031 1 7 (-97657554191197) box27686_2_gram511 box27686_2_gram512
private theorem box27686_2_gram510_checked : box27686_2_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram509_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram510_run box27686_2_gram510_left_eq box27686_2_gram510_right_eq box27686_2_gram511_checked box27686_2_gram512_checked

private def box27686_2_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram509_right.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a1874187a3849384718741a341a490849098408493a98384a0a9409840981084a58573a0738073a051a34187a3849350739143a37143717031))).map Grid.toRows)
private def box27686_2_gram513_run0 : Option (Grid 12) := box27686_2_gram513_run0Rows.map Grid.ofRows
private theorem box27686_2_gram513_run0_eq : (box27686_2_gram509_right.bind (run row27686Orientation.signs 32 0x91749783917387a18190981091749783807387a1874187a3849384718741a341a490849098408493a98384a0a9409840981084a58573a0738073a051a34187a3849350739143a37143717031)) = box27686_2_gram513_run0 := by decide +kernel

private def box27686_2_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram513_run0.bind (run row27686Orientation.signs 6 0x91749783917387a181909810))).map Grid.toRows)
private def box27686_2_gram513_run32 : Option (Grid 12) := box27686_2_gram513_run32Rows.map Grid.ofRows
private theorem box27686_2_gram513_run32_eq : (box27686_2_gram513_run0.bind (run row27686Orientation.signs 6 0x91749783917387a181909810)) = box27686_2_gram513_run32 := by decide +kernel

private theorem box27686_2_gram513_run : box27686_2_gram509_right.bind (run row27686Orientation.signs 38 0x91749783917387a18190981091749783807387a1874187a3849384718741a341a490849098408493a98384a0a9409840981084a58573a0738073a051a34187a3849350739143a37143717031) = box27686_2_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x91749783917387a18190981091749783807387a1874187a3849384718741a341a490849098408493a98384a0a9409840981084a58573a0738073a051a34187a3849350739143a37143717031 box27686_2_gram513_run0_eq (box27686_2_gram513_run32_eq)

def box27686_2_gram513 : Tree 12 := .close 38 0x91749783917387a18190981091749783807387a1874187a3849384718741a341a490849098408493a98384a0a9409840981084a58573a0738073a051a34187a3849350739143a37143717031
private theorem box27686_2_gram513_checked : box27686_2_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram513_run (by decide +kernel)

def box27686_2_gram509 : Tree 12 := .split 4 0x5471a34175a1a471 3 7 (22388331805466) box27686_2_gram510 box27686_2_gram513
private theorem box27686_2_gram509_checked : box27686_2_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram508_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram509_run box27686_2_gram509_left_eq box27686_2_gram509_right_eq box27686_2_gram510_checked box27686_2_gram513_checked

private theorem box27686_2_gram514_run : box27686_2_gram508_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram508_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram508_right

private def box27686_2_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram508_right 0 0 3 7 (22388331805466) false).map Grid.toRows)
private def box27686_2_gram514_left : Option (Grid 12) := box27686_2_gram514_leftRows.map Grid.ofRows
private theorem box27686_2_gram514_left_eq : splitChild? row27686Orientation.signs box27686_2_gram508_right 0 0 3 7 (22388331805466) false = box27686_2_gram514_left := by decide +kernel

private def box27686_2_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram508_right 0 0 3 7 (22388331805466) true).map Grid.toRows)
private def box27686_2_gram514_right : Option (Grid 12) := box27686_2_gram514_rightRows.map Grid.ofRows
private theorem box27686_2_gram514_right_eq : splitChild? row27686Orientation.signs box27686_2_gram508_right 0 0 3 7 (22388331805466) true = box27686_2_gram514_right := by decide +kernel

private def box27686_2_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram514_left.bind (run row27686Orientation.signs 1 0x9143))).map Grid.toRows)
private def box27686_2_gram515_run0 : Option (Grid 12) := box27686_2_gram515_run0Rows.map Grid.ofRows
private theorem box27686_2_gram515_run0_eq : (box27686_2_gram514_left.bind (run row27686Orientation.signs 1 0x9143)) = box27686_2_gram515_run0 := by decide +kernel

private theorem box27686_2_gram515_run : box27686_2_gram514_left.bind (run row27686Orientation.signs 1 0x9143) = box27686_2_gram515_run0 :=
  box27686_2_gram515_run0_eq

private def box27686_2_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram515_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram515_left : Option (Grid 12) := box27686_2_gram515_leftRows.map Grid.ofRows
private theorem box27686_2_gram515_left_eq : splitChild? row27686Orientation.signs box27686_2_gram515_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram515_left := by decide +kernel

private def box27686_2_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram515_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram515_right : Option (Grid 12) := box27686_2_gram515_rightRows.map Grid.ofRows
private theorem box27686_2_gram515_right_eq : splitChild? row27686Orientation.signs box27686_2_gram515_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram515_right := by decide +kernel

private def box27686_2_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram515_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879352739073807398715371a05140313270974087a3a0735073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_2_gram516_run0 : Option (Grid 12) := box27686_2_gram516_run0Rows.map Grid.ofRows
private theorem box27686_2_gram516_run0_eq : (box27686_2_gram515_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879352739073807398715371a05140313270974087a3a0735073914375a1a471a371437197417031)) = box27686_2_gram516_run0 := by decide +kernel

private def box27686_2_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram516_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573))).map Grid.toRows)
private def box27686_2_gram516_run32 : Option (Grid 12) := box27686_2_gram516_run32Rows.map Grid.ofRows
private theorem box27686_2_gram516_run32_eq : (box27686_2_gram516_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573)) = box27686_2_gram516_run32 := by decide +kernel

private theorem box27686_2_gram516_run : box27686_2_gram515_left.bind (run row27686Orientation.signs 35 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879352739073807398715371a05140313270974087a3a0735073914375a1a471a371437197417031) = box27686_2_gram516_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879352739073807398715371a05140313270974087a3a0735073914375a1a471a371437197417031 box27686_2_gram516_run0_eq (box27686_2_gram516_run32_eq)

def box27686_2_gram516 : Tree 12 := .close 35 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879352739073807398715371a05140313270974087a3a0735073914375a1a471a371437197417031
private theorem box27686_2_gram516_checked : box27686_2_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram516_run (by decide +kernel)

private def box27686_2_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram515_right.bind (run row27686Orientation.signs 27 0x984084a761a58793849380739871a9409740914087a3a2732173a073765363725371a341973140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram517_run0 : Option (Grid 12) := box27686_2_gram517_run0Rows.map Grid.ofRows
private theorem box27686_2_gram517_run0_eq : (box27686_2_gram515_right.bind (run row27686Orientation.signs 27 0x984084a761a58793849380739871a9409740914087a3a2732173a073765363725371a341973140313270914375a1a471a37143717031)) = box27686_2_gram517_run0 := by decide +kernel

private theorem box27686_2_gram517_run : box27686_2_gram515_right.bind (run row27686Orientation.signs 27 0x984084a761a58793849380739871a9409740914087a3a2732173a073765363725371a341973140313270914375a1a471a37143717031) = box27686_2_gram517_run0 :=
  box27686_2_gram517_run0_eq

private def box27686_2_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram517_run0 0 0 1 10 (145072879883514) false).map Grid.toRows)
private def box27686_2_gram517_left : Option (Grid 12) := box27686_2_gram517_leftRows.map Grid.ofRows
private theorem box27686_2_gram517_left_eq : splitChild? row27686Orientation.signs box27686_2_gram517_run0 0 0 1 10 (145072879883514) false = box27686_2_gram517_left := by decide +kernel

private def box27686_2_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram517_run0 0 0 1 10 (145072879883514) true).map Grid.toRows)
private def box27686_2_gram517_right : Option (Grid 12) := box27686_2_gram517_rightRows.map Grid.ofRows
private theorem box27686_2_gram517_right_eq : splitChild? row27686Orientation.signs box27686_2_gram517_run0 0 0 1 10 (145072879883514) true = box27686_2_gram517_right := by decide +kernel

private def box27686_2_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram517_left.bind (run row27686Orientation.signs 10 0x40a880a7a09490a380a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_2_gram518_run0 : Option (Grid 12) := box27686_2_gram518_run0Rows.map Grid.ofRows
private theorem box27686_2_gram518_run0_eq : (box27686_2_gram517_left.bind (run row27686Orientation.signs 10 0x40a880a7a09490a380a3a983a073a471a371a341)) = box27686_2_gram518_run0 := by decide +kernel

private theorem box27686_2_gram518_run : box27686_2_gram517_left.bind (run row27686Orientation.signs 10 0x40a880a7a09490a380a3a983a073a471a371a341) = box27686_2_gram518_run0 :=
  box27686_2_gram518_run0_eq

def box27686_2_gram518 : Tree 12 := .close 10 0x40a880a7a09490a380a3a983a073a471a371a341
private theorem box27686_2_gram518_checked : box27686_2_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram518_run (by decide +kernel)

private def box27686_2_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram517_right.bind (run row27686Orientation.signs 32 0x96b898b696a5987395739671a651a6218621a9409740914061a5917497a387a390a3a983a27382735371a051a341a62161a587a3a273507375a1a471a341a621))).map Grid.toRows)
private def box27686_2_gram519_run0 : Option (Grid 12) := box27686_2_gram519_run0Rows.map Grid.ofRows
private theorem box27686_2_gram519_run0_eq : (box27686_2_gram517_right.bind (run row27686Orientation.signs 32 0x96b898b696a5987395739671a651a6218621a9409740914061a5917497a387a390a3a983a27382735371a051a341a62161a587a3a273507375a1a471a341a621)) = box27686_2_gram519_run0 := by decide +kernel

private theorem box27686_2_gram519_run : box27686_2_gram517_right.bind (run row27686Orientation.signs 32 0x96b898b696a5987395739671a651a6218621a9409740914061a5917497a387a390a3a983a27382735371a051a341a62161a587a3a273507375a1a471a341a621) = box27686_2_gram519_run0 :=
  box27686_2_gram519_run0_eq

def box27686_2_gram519 : Tree 12 := .close 32 0x96b898b696a5987395739671a651a6218621a9409740914061a5917497a387a390a3a983a27382735371a051a341a62161a587a3a273507375a1a471a341a621
private theorem box27686_2_gram519_checked : box27686_2_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram517_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram519_run (by decide +kernel)

def box27686_2_gram517 : Tree 12 := .split 27 0x984084a761a58793849380739871a9409740914087a3a2732173a073765363725371a341973140313270914375a1a471a37143717031 1 10 (145072879883514) box27686_2_gram518 box27686_2_gram519
private theorem box27686_2_gram517_checked : box27686_2_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram515_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram517_run box27686_2_gram517_left_eq box27686_2_gram517_right_eq box27686_2_gram518_checked box27686_2_gram519_checked

def box27686_2_gram515 : Tree 12 := .split 1 0x9143 1 7 (-97657554191197) box27686_2_gram516 box27686_2_gram517
private theorem box27686_2_gram515_checked : box27686_2_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram514_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram515_run box27686_2_gram515_left_eq box27686_2_gram515_right_eq box27686_2_gram516_checked box27686_2_gram517_checked

private def box27686_2_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram514_right.bind (run row27686Orientation.signs 4 0x4031917391434371))).map Grid.toRows)
private def box27686_2_gram520_run0 : Option (Grid 12) := box27686_2_gram520_run0Rows.map Grid.ofRows
private theorem box27686_2_gram520_run0_eq : (box27686_2_gram514_right.bind (run row27686Orientation.signs 4 0x4031917391434371)) = box27686_2_gram520_run0 := by decide +kernel

private theorem box27686_2_gram520_run : box27686_2_gram514_right.bind (run row27686Orientation.signs 4 0x4031917391434371) = box27686_2_gram520_run0 :=
  box27686_2_gram520_run0_eq

private def box27686_2_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram520_run0 0 0 1 7 (-97657554191197) false).map Grid.toRows)
private def box27686_2_gram520_left : Option (Grid 12) := box27686_2_gram520_leftRows.map Grid.ofRows
private theorem box27686_2_gram520_left_eq : splitChild? row27686Orientation.signs box27686_2_gram520_run0 0 0 1 7 (-97657554191197) false = box27686_2_gram520_left := by decide +kernel

private def box27686_2_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram520_run0 0 0 1 7 (-97657554191197) true).map Grid.toRows)
private def box27686_2_gram520_right : Option (Grid 12) := box27686_2_gram520_rightRows.map Grid.ofRows
private theorem box27686_2_gram520_right_eq : splitChild? row27686Orientation.signs box27686_2_gram520_run0 0 0 1 7 (-97657554191197) true = box27686_2_gram520_right := by decide +kernel

private def box27686_2_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram520_left.bind (run row27686Orientation.signs 31 0xa094a983a073a38787a387939073a341a490a9409840974084a78793a983a073907380739871a051a3414031974087a350739143a471a371437197417031))).map Grid.toRows)
private def box27686_2_gram521_run0 : Option (Grid 12) := box27686_2_gram521_run0Rows.map Grid.ofRows
private theorem box27686_2_gram521_run0_eq : (box27686_2_gram520_left.bind (run row27686Orientation.signs 31 0xa094a983a073a38787a387939073a341a490a9409840974084a78793a983a073907380739871a051a3414031974087a350739143a471a371437197417031)) = box27686_2_gram521_run0 := by decide +kernel

private theorem box27686_2_gram521_run : box27686_2_gram520_left.bind (run row27686Orientation.signs 31 0xa094a983a073a38787a387939073a341a490a9409840974084a78793a983a073907380739871a051a3414031974087a350739143a471a371437197417031) = box27686_2_gram521_run0 :=
  box27686_2_gram521_run0_eq

def box27686_2_gram521 : Tree 12 := .close 31 0xa094a983a073a38787a387939073a341a490a9409840974084a78793a983a073907380739871a051a3414031974087a350739143a471a371437197417031
private theorem box27686_2_gram521_checked : box27686_2_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram521_run (by decide +kernel)

private def box27686_2_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram520_right.bind (run row27686Orientation.signs 17 0x984084a787938493a0738073507398714031974087a39143a471a371437197417031))).map Grid.toRows)
private def box27686_2_gram522_run0 : Option (Grid 12) := box27686_2_gram522_run0Rows.map Grid.ofRows
private theorem box27686_2_gram522_run0_eq : (box27686_2_gram520_right.bind (run row27686Orientation.signs 17 0x984084a787938493a0738073507398714031974087a39143a471a371437197417031)) = box27686_2_gram522_run0 := by decide +kernel

private theorem box27686_2_gram522_run : box27686_2_gram520_right.bind (run row27686Orientation.signs 17 0x984084a787938493a0738073507398714031974087a39143a471a371437197417031) = box27686_2_gram522_run0 :=
  box27686_2_gram522_run0_eq

private def box27686_2_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram522_run0 0 0 1 10 (145072879883514) false).map Grid.toRows)
private def box27686_2_gram522_left : Option (Grid 12) := box27686_2_gram522_leftRows.map Grid.ofRows
private theorem box27686_2_gram522_left_eq : splitChild? row27686Orientation.signs box27686_2_gram522_run0 0 0 1 10 (145072879883514) false = box27686_2_gram522_left := by decide +kernel

private def box27686_2_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram522_run0 0 0 1 10 (145072879883514) true).map Grid.toRows)
private def box27686_2_gram522_right : Option (Grid 12) := box27686_2_gram522_rightRows.map Grid.ofRows
private theorem box27686_2_gram522_right_eq : splitChild? row27686Orientation.signs box27686_2_gram522_run0 0 0 1 10 (145072879883514) true = box27686_2_gram522_right := by decide +kernel

private def box27686_2_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram522_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_2_gram523_run0 : Option (Grid 12) := box27686_2_gram523_run0Rows.map Grid.ofRows
private theorem box27686_2_gram523_run0_eq : (box27686_2_gram522_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_2_gram523_run0 := by decide +kernel

private theorem box27686_2_gram523_run : box27686_2_gram522_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_2_gram523_run0 :=
  box27686_2_gram523_run0_eq

def box27686_2_gram523 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_2_gram523_checked : box27686_2_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram523_run (by decide +kernel)

private def box27686_2_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram522_right.bind (run row27686Orientation.signs 16 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341a940))).map Grid.toRows)
private def box27686_2_gram524_run0 : Option (Grid 12) := box27686_2_gram524_run0Rows.map Grid.ofRows
private theorem box27686_2_gram524_run0_eq : (box27686_2_gram522_right.bind (run row27686Orientation.signs 16 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341a940)) = box27686_2_gram524_run0 := by decide +kernel

private theorem box27686_2_gram524_run : box27686_2_gram522_right.bind (run row27686Orientation.signs 16 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341a940) = box27686_2_gram524_run0 :=
  box27686_2_gram524_run0_eq

def box27686_2_gram524 : Tree 12 := .close 16 0x93a898a3a9839873a341a490a940974087a390a3a983a073a471a051a341a940
private theorem box27686_2_gram524_checked : box27686_2_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram522_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram524_run (by decide +kernel)

def box27686_2_gram522 : Tree 12 := .split 17 0x984084a787938493a0738073507398714031974087a39143a471a371437197417031 1 10 (145072879883514) box27686_2_gram523 box27686_2_gram524
private theorem box27686_2_gram522_checked : box27686_2_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram520_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram522_run box27686_2_gram522_left_eq box27686_2_gram522_right_eq box27686_2_gram523_checked box27686_2_gram524_checked

def box27686_2_gram520 : Tree 12 := .split 4 0x4031917391434371 1 7 (-97657554191197) box27686_2_gram521 box27686_2_gram522
private theorem box27686_2_gram520_checked : box27686_2_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram514_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram520_run box27686_2_gram520_left_eq box27686_2_gram520_right_eq box27686_2_gram521_checked box27686_2_gram522_checked

def box27686_2_gram514 : Tree 12 := .split 0 0x0 3 7 (22388331805466) box27686_2_gram515 box27686_2_gram520
private theorem box27686_2_gram514_checked : box27686_2_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram514_run box27686_2_gram514_left_eq box27686_2_gram514_right_eq box27686_2_gram515_checked box27686_2_gram520_checked

def box27686_2_gram508 : Tree 12 := .split 4 0xa9419541a4714371 1 10 (133219048460435) box27686_2_gram509 box27686_2_gram514
theorem box27686_2_gram508_checked : box27686_2_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram508_run box27686_2_gram508_left_eq box27686_2_gram508_right_eq box27686_2_gram509_checked box27686_2_gram514_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
