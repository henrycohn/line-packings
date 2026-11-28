module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram506_run : box27686_14_gram460_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram460_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram460_right

private def box27686_14_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram460_right 0 0 3 7 (62969043803326) false).map Grid.toRows)
private def box27686_14_gram506_left : Option (Grid 12) := box27686_14_gram506_leftRows.map Grid.ofRows
private theorem box27686_14_gram506_left_eq : splitChild? row27686Orientation.signs box27686_14_gram460_right 0 0 3 7 (62969043803326) false = box27686_14_gram506_left := by decide +kernel

private def box27686_14_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram460_right 0 0 3 7 (62969043803326) true).map Grid.toRows)
private def box27686_14_gram506_right : Option (Grid 12) := box27686_14_gram506_rightRows.map Grid.ofRows
private theorem box27686_14_gram506_right_eq : splitChild? row27686Orientation.signs box27686_14_gram460_right 0 0 3 7 (62969043803326) true = box27686_14_gram506_right := by decide +kernel

private def box27686_14_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram506_left.bind (run row27686Orientation.signs 3 0x713091737031))).map Grid.toRows)
private def box27686_14_gram507_run0 : Option (Grid 12) := box27686_14_gram507_run0Rows.map Grid.ofRows
private theorem box27686_14_gram507_run0_eq : (box27686_14_gram506_left.bind (run row27686Orientation.signs 3 0x713091737031)) = box27686_14_gram507_run0 := by decide +kernel

private theorem box27686_14_gram507_run : box27686_14_gram506_left.bind (run row27686Orientation.signs 3 0x713091737031) = box27686_14_gram507_run0 :=
  box27686_14_gram507_run0_eq

private def box27686_14_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram507_run0 0 0 1 10 (160205639698576) false).map Grid.toRows)
private def box27686_14_gram507_left : Option (Grid 12) := box27686_14_gram507_leftRows.map Grid.ofRows
private theorem box27686_14_gram507_left_eq : splitChild? row27686Orientation.signs box27686_14_gram507_run0 0 0 1 10 (160205639698576) false = box27686_14_gram507_left := by decide +kernel

private def box27686_14_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram507_run0 0 0 1 10 (160205639698576) true).map Grid.toRows)
private def box27686_14_gram507_right : Option (Grid 12) := box27686_14_gram507_rightRows.map Grid.ofRows
private theorem box27686_14_gram507_right_eq : splitChild? row27686Orientation.signs box27686_14_gram507_run0 0 0 1 10 (160205639698576) true = box27686_14_gram507_right := by decide +kernel

private theorem box27686_14_gram508_run : box27686_14_gram507_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram507_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram507_left

private def box27686_14_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram507_left 0 0 1 7 (-153822790157273) false).map Grid.toRows)
private def box27686_14_gram508_left : Option (Grid 12) := box27686_14_gram508_leftRows.map Grid.ofRows
private theorem box27686_14_gram508_left_eq : splitChild? row27686Orientation.signs box27686_14_gram507_left 0 0 1 7 (-153822790157273) false = box27686_14_gram508_left := by decide +kernel

private def box27686_14_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram507_left 0 0 1 7 (-153822790157273) true).map Grid.toRows)
private def box27686_14_gram508_right : Option (Grid 12) := box27686_14_gram508_rightRows.map Grid.ofRows
private theorem box27686_14_gram508_right_eq : splitChild? row27686Orientation.signs box27686_14_gram507_left 0 0 1 7 (-153822790157273) true = box27686_14_gram508_right := by decide +kernel

private def box27686_14_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram508_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531))).map Grid.toRows)
private def box27686_14_gram509_run0 : Option (Grid 12) := box27686_14_gram509_run0Rows.map Grid.ofRows
private theorem box27686_14_gram509_run0_eq : (box27686_14_gram508_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531)) = box27686_14_gram509_run0 := by decide +kernel

private theorem box27686_14_gram509_run : box27686_14_gram508_left.bind (run row27686Orientation.signs 6 0x321021a771a575a132717531) = box27686_14_gram509_run0 :=
  box27686_14_gram509_run0_eq

def box27686_14_gram509 : Tree 12 := .close 6 0x321021a771a575a132717531
private theorem box27686_14_gram509_checked : box27686_14_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram509_run (by decide +kernel)

private def box27686_14_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram508_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_14_gram510_run0 : Option (Grid 12) := box27686_14_gram510_run0Rows.map Grid.ofRows
private theorem box27686_14_gram510_run0_eq : (box27686_14_gram508_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_14_gram510_run0 := by decide +kernel

private theorem box27686_14_gram510_run : box27686_14_gram508_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_14_gram510_run0 :=
  box27686_14_gram510_run0_eq

private def box27686_14_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram510_run0 0 0 3 7 (39037442363796) false).map Grid.toRows)
private def box27686_14_gram510_left : Option (Grid 12) := box27686_14_gram510_leftRows.map Grid.ofRows
private theorem box27686_14_gram510_left_eq : splitChild? row27686Orientation.signs box27686_14_gram510_run0 0 0 3 7 (39037442363796) false = box27686_14_gram510_left := by decide +kernel

private def box27686_14_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram510_run0 0 0 3 7 (39037442363796) true).map Grid.toRows)
private def box27686_14_gram510_right : Option (Grid 12) := box27686_14_gram510_rightRows.map Grid.ofRows
private theorem box27686_14_gram510_right_eq : splitChild? row27686Orientation.signs box27686_14_gram510_run0 0 0 3 7 (39037442363796) true = box27686_14_gram510_right := by decide +kernel

private def box27686_14_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram510_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_14_gram511_run0 : Option (Grid 12) := box27686_14_gram511_run0Rows.map Grid.ofRows
private theorem box27686_14_gram511_run0_eq : (box27686_14_gram510_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram511_run0 := by decide +kernel

private theorem box27686_14_gram511_run : box27686_14_gram510_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram511_run0 :=
  box27686_14_gram511_run0_eq

private def box27686_14_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram511_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram511_left : Option (Grid 12) := box27686_14_gram511_leftRows.map Grid.ofRows
private theorem box27686_14_gram511_left_eq : splitChild? row27686Orientation.signs box27686_14_gram511_run0 0 0 1 10 (137029133327610) false = box27686_14_gram511_left := by decide +kernel

private def box27686_14_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram511_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram511_right : Option (Grid 12) := box27686_14_gram511_rightRows.map Grid.ofRows
private theorem box27686_14_gram511_right_eq : splitChild? row27686Orientation.signs box27686_14_gram511_run0 0 0 1 10 (137029133327610) true = box27686_14_gram511_right := by decide +kernel

private def box27686_14_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram511_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_14_gram512_run0 : Option (Grid 12) := box27686_14_gram512_run0Rows.map Grid.ofRows
private theorem box27686_14_gram512_run0_eq : (box27686_14_gram511_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_14_gram512_run0 := by decide +kernel

private theorem box27686_14_gram512_run : box27686_14_gram511_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_14_gram512_run0 :=
  box27686_14_gram512_run0_eq

private def box27686_14_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram512_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram512_left : Option (Grid 12) := box27686_14_gram512_leftRows.map Grid.ofRows
private theorem box27686_14_gram512_left_eq : splitChild? row27686Orientation.signs box27686_14_gram512_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram512_left := by decide +kernel

private def box27686_14_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram512_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram512_right : Option (Grid 12) := box27686_14_gram512_rightRows.map Grid.ofRows
private theorem box27686_14_gram512_right_eq : splitChild? row27686Orientation.signs box27686_14_gram512_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram512_right := by decide +kernel

private def box27686_14_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram512_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a94097408793a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031))).map Grid.toRows)
private def box27686_14_gram513_run0 : Option (Grid 12) := box27686_14_gram513_run0Rows.map Grid.ofRows
private theorem box27686_14_gram513_run0_eq : (box27686_14_gram512_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a94097408793a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031)) = box27686_14_gram513_run0 := by decide +kernel

private theorem box27686_14_gram513_run : box27686_14_gram512_left.bind (run row27686Orientation.signs 31 0xa983a34198a0a4909870a94097408793a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031) = box27686_14_gram513_run0 :=
  box27686_14_gram513_run0_eq

def box27686_14_gram513 : Tree 12 := .close 31 0xa983a34198a0a4909870a94097408793a98390738073435140319870974087a380a3a073907354714351a3414031a370974075a1a4715471437175317031
private theorem box27686_14_gram513_checked : box27686_14_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram513_run (by decide +kernel)

private def box27686_14_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram512_right.bind (run row27686Orientation.signs 7 0x87a3a34140319740a47143717031))).map Grid.toRows)
private def box27686_14_gram514_run0 : Option (Grid 12) := box27686_14_gram514_run0Rows.map Grid.ofRows
private theorem box27686_14_gram514_run0_eq : (box27686_14_gram512_right.bind (run row27686Orientation.signs 7 0x87a3a34140319740a47143717031)) = box27686_14_gram514_run0 := by decide +kernel

private theorem box27686_14_gram514_run : box27686_14_gram512_right.bind (run row27686Orientation.signs 7 0x87a3a34140319740a47143717031) = box27686_14_gram514_run0 :=
  box27686_14_gram514_run0_eq

private def box27686_14_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram514_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram514_left : Option (Grid 12) := box27686_14_gram514_leftRows.map Grid.ofRows
private theorem box27686_14_gram514_left_eq : splitChild? row27686Orientation.signs box27686_14_gram514_run0 0 0 3 7 (27071641644031) false = box27686_14_gram514_left := by decide +kernel

private def box27686_14_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram514_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram514_right : Option (Grid 12) := box27686_14_gram514_rightRows.map Grid.ofRows
private theorem box27686_14_gram514_right_eq : splitChild? row27686Orientation.signs box27686_14_gram514_run0 0 0 3 7 (27071641644031) true = box27686_14_gram514_right := by decide +kernel

private def box27686_14_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram514_left.bind (run row27686Orientation.signs 29 0xa09790a4a094a98398739073a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a39173907343717031))).map Grid.toRows)
private def box27686_14_gram515_run0 : Option (Grid 12) := box27686_14_gram515_run0Rows.map Grid.ofRows
private theorem box27686_14_gram515_run0_eq : (box27686_14_gram514_left.bind (run row27686Orientation.signs 29 0xa09790a4a094a98398739073a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a39173907343717031)) = box27686_14_gram515_run0 := by decide +kernel

private theorem box27686_14_gram515_run : box27686_14_gram514_left.bind (run row27686Orientation.signs 29 0xa09790a4a094a98398739073a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a39173907343717031) = box27686_14_gram515_run0 :=
  box27686_14_gram515_run0_eq

def box27686_14_gram515 : Tree 12 := .close 29 0xa09790a4a094a98398739073a34198a0a490a9409840974084a787a387938493a983a073907380739871a3414031974087a39173907343717031
private theorem box27686_14_gram515_checked : box27686_14_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram514_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram515_run (by decide +kernel)

private def box27686_14_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram514_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031))).map Grid.toRows)
private def box27686_14_gram516_run0 : Option (Grid 12) := box27686_14_gram516_run0Rows.map Grid.ofRows
private theorem box27686_14_gram516_run0_eq : (box27686_14_gram514_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031)) = box27686_14_gram516_run0 := by decide +kernel

private theorem box27686_14_gram516_run : box27686_14_gram514_right.bind (run row27686Orientation.signs 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031) = box27686_14_gram516_run0 :=
  box27686_14_gram516_run0_eq

def box27686_14_gram516 : Tree 12 := .close 20 0xa983a34198a0a490a940984084a787a38493a983a0739073a3414031879098709740807343717031
private theorem box27686_14_gram516_checked : box27686_14_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram514_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram516_run (by decide +kernel)

def box27686_14_gram514 : Tree 12 := .split 7 0x87a3a34140319740a47143717031 3 7 (27071641644031) box27686_14_gram515 box27686_14_gram516
private theorem box27686_14_gram514_checked : box27686_14_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram512_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram514_run box27686_14_gram514_left_eq box27686_14_gram514_right_eq box27686_14_gram515_checked box27686_14_gram516_checked

def box27686_14_gram512 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133837708556959) box27686_14_gram513 box27686_14_gram514
private theorem box27686_14_gram512_checked : box27686_14_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram512_run box27686_14_gram512_left_eq box27686_14_gram512_right_eq box27686_14_gram513_checked box27686_14_gram514_checked

private def box27686_14_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram511_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1))).map Grid.toRows)
private def box27686_14_gram517_run0 : Option (Grid 12) := box27686_14_gram517_run0Rows.map Grid.ofRows
private theorem box27686_14_gram517_run0_eq : (box27686_14_gram511_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1)) = box27686_14_gram517_run0 := by decide +kernel

private theorem box27686_14_gram517_run : box27686_14_gram511_right.bind (run row27686Orientation.signs 5 0xa0514375507375a154a1) = box27686_14_gram517_run0 :=
  box27686_14_gram517_run0_eq

private def box27686_14_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram517_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram517_left : Option (Grid 12) := box27686_14_gram517_leftRows.map Grid.ofRows
private theorem box27686_14_gram517_left_eq : splitChild? row27686Orientation.signs box27686_14_gram517_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram517_left := by decide +kernel

private def box27686_14_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram517_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram517_right : Option (Grid 12) := box27686_14_gram517_rightRows.map Grid.ofRows
private theorem box27686_14_gram517_right_eq : splitChild? row27686Orientation.signs box27686_14_gram517_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram517_right := by decide +kernel

private def box27686_14_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram517_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_14_gram518_run0 : Option (Grid 12) := box27686_14_gram518_run0Rows.map Grid.ofRows
private theorem box27686_14_gram518_run0_eq : (box27686_14_gram517_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_14_gram518_run0 := by decide +kernel

private theorem box27686_14_gram518_run : box27686_14_gram517_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_14_gram518_run0 :=
  box27686_14_gram518_run0_eq

def box27686_14_gram518 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_14_gram518_checked : box27686_14_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram518_run (by decide +kernel)

private def box27686_14_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram517_right.bind (run row27686Orientation.signs 6 0x87a3a341403175a1a4714371))).map Grid.toRows)
private def box27686_14_gram519_run0 : Option (Grid 12) := box27686_14_gram519_run0Rows.map Grid.ofRows
private theorem box27686_14_gram519_run0_eq : (box27686_14_gram517_right.bind (run row27686Orientation.signs 6 0x87a3a341403175a1a4714371)) = box27686_14_gram519_run0 := by decide +kernel

private theorem box27686_14_gram519_run : box27686_14_gram517_right.bind (run row27686Orientation.signs 6 0x87a3a341403175a1a4714371) = box27686_14_gram519_run0 :=
  box27686_14_gram519_run0_eq

private def box27686_14_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram519_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram519_left : Option (Grid 12) := box27686_14_gram519_leftRows.map Grid.ofRows
private theorem box27686_14_gram519_left_eq : splitChild? row27686Orientation.signs box27686_14_gram519_run0 0 0 3 7 (27071641644031) false = box27686_14_gram519_left := by decide +kernel

private def box27686_14_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram519_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram519_right : Option (Grid 12) := box27686_14_gram519_rightRows.map Grid.ofRows
private theorem box27686_14_gram519_right_eq : splitChild? row27686Orientation.signs box27686_14_gram519_run0 0 0 3 7 (27071641644031) true = box27686_14_gram519_right := by decide +kernel

private def box27686_14_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram519_left.bind (run row27686Orientation.signs 15 0x984084a787939740981084939173907380739870974087a3807343717031))).map Grid.toRows)
private def box27686_14_gram520_run0 : Option (Grid 12) := box27686_14_gram520_run0Rows.map Grid.ofRows
private theorem box27686_14_gram520_run0_eq : (box27686_14_gram519_left.bind (run row27686Orientation.signs 15 0x984084a787939740981084939173907380739870974087a3807343717031)) = box27686_14_gram520_run0 := by decide +kernel

private theorem box27686_14_gram520_run : box27686_14_gram519_left.bind (run row27686Orientation.signs 15 0x984084a787939740981084939173907380739870974087a3807343717031) = box27686_14_gram520_run0 :=
  box27686_14_gram520_run0_eq

private def box27686_14_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram520_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram520_left : Option (Grid 12) := box27686_14_gram520_leftRows.map Grid.ofRows
private theorem box27686_14_gram520_left_eq : splitChild? row27686Orientation.signs box27686_14_gram520_run0 0 0 1 10 (148617386513093) false = box27686_14_gram520_left := by decide +kernel

private def box27686_14_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram520_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram520_right : Option (Grid 12) := box27686_14_gram520_rightRows.map Grid.ofRows
private theorem box27686_14_gram520_right_eq : splitChild? row27686Orientation.signs box27686_14_gram520_run0 0 0 1 10 (148617386513093) true = box27686_14_gram520_right := by decide +kernel

private def box27686_14_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram520_left.bind (run row27686Orientation.signs 11 0xa09490a3a983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_14_gram521_run0 : Option (Grid 12) := box27686_14_gram521_run0Rows.map Grid.ofRows
private theorem box27686_14_gram521_run0_eq : (box27686_14_gram520_left.bind (run row27686Orientation.signs 11 0xa09490a3a983a341a490a940a983a073a471a051a341)) = box27686_14_gram521_run0 := by decide +kernel

private theorem box27686_14_gram521_run : box27686_14_gram520_left.bind (run row27686Orientation.signs 11 0xa09490a3a983a341a490a940a983a073a471a051a341) = box27686_14_gram521_run0 :=
  box27686_14_gram521_run0_eq

def box27686_14_gram521 : Tree 12 := .close 11 0xa09490a3a983a341a490a940a983a073a471a051a341
private theorem box27686_14_gram521_checked : box27686_14_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram520_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram521_run (by decide +kernel)

private def box27686_14_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram520_right.bind (run row27686Orientation.signs 6 0x87939873879387a3a341a471))).map Grid.toRows)
private def box27686_14_gram522_run0 : Option (Grid 12) := box27686_14_gram522_run0Rows.map Grid.ofRows
private theorem box27686_14_gram522_run0_eq : (box27686_14_gram520_right.bind (run row27686Orientation.signs 6 0x87939873879387a3a341a471)) = box27686_14_gram522_run0 := by decide +kernel

private theorem box27686_14_gram522_run : box27686_14_gram520_right.bind (run row27686Orientation.signs 6 0x87939873879387a3a341a471) = box27686_14_gram522_run0 :=
  box27686_14_gram522_run0_eq

private def box27686_14_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram522_run0 0 0 1 7 (-123845167756802) false).map Grid.toRows)
private def box27686_14_gram522_left : Option (Grid 12) := box27686_14_gram522_leftRows.map Grid.ofRows
private theorem box27686_14_gram522_left_eq : splitChild? row27686Orientation.signs box27686_14_gram522_run0 0 0 1 7 (-123845167756802) false = box27686_14_gram522_left := by decide +kernel

private def box27686_14_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram522_run0 0 0 1 7 (-123845167756802) true).map Grid.toRows)
private def box27686_14_gram522_right : Option (Grid 12) := box27686_14_gram522_rightRows.map Grid.ofRows
private theorem box27686_14_gram522_right_eq : splitChild? row27686Orientation.signs box27686_14_gram522_run0 0 0 1 7 (-123845167756802) true = box27686_14_gram522_right := by decide +kernel

private def box27686_14_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram522_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531))).map Grid.toRows)
private def box27686_14_gram523_run0 : Option (Grid 12) := box27686_14_gram523_run0Rows.map Grid.ofRows
private theorem box27686_14_gram523_run0_eq : (box27686_14_gram522_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531)) = box27686_14_gram523_run0 := by decide +kernel

private theorem box27686_14_gram523_run : box27686_14_gram522_left.bind (run row27686Orientation.signs 5 0x73a8a37575a153717531) = box27686_14_gram523_run0 :=
  box27686_14_gram523_run0_eq

def box27686_14_gram523 : Tree 12 := .close 5 0x73a8a37575a153717531
private theorem box27686_14_gram523_checked : box27686_14_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram522_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram523_run (by decide +kernel)

private def box27686_14_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram522_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a490a940a983a0739073a341a47143717031))).map Grid.toRows)
private def box27686_14_gram524_run0 : Option (Grid 12) := box27686_14_gram524_run0Rows.map Grid.ofRows
private theorem box27686_14_gram524_run0_eq : (box27686_14_gram522_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a490a940a983a0739073a341a47143717031)) = box27686_14_gram524_run0 := by decide +kernel

private theorem box27686_14_gram524_run : box27686_14_gram522_right.bind (run row27686Orientation.signs 13 0xa09490a3a983a341a490a940a983a0739073a341a47143717031) = box27686_14_gram524_run0 :=
  box27686_14_gram524_run0_eq

def box27686_14_gram524 : Tree 12 := .close 13 0xa09490a3a983a341a490a940a983a0739073a341a47143717031
private theorem box27686_14_gram524_checked : box27686_14_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram522_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram524_run (by decide +kernel)

def box27686_14_gram522 : Tree 12 := .split 6 0x87939873879387a3a341a471 1 7 (-123845167756802) box27686_14_gram523 box27686_14_gram524
private theorem box27686_14_gram522_checked : box27686_14_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram520_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram522_run box27686_14_gram522_left_eq box27686_14_gram522_right_eq box27686_14_gram523_checked box27686_14_gram524_checked

def box27686_14_gram520 : Tree 12 := .split 15 0x984084a787939740981084939173907380739870974087a3807343717031 1 10 (148617386513093) box27686_14_gram521 box27686_14_gram522
private theorem box27686_14_gram520_checked : box27686_14_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram519_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram520_run box27686_14_gram520_left_eq box27686_14_gram520_right_eq box27686_14_gram521_checked box27686_14_gram522_checked

private def box27686_14_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram519_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341a490a94098409740321084a7a37587a375a387938493a983a07390737051a341503140319870974021303210a37587a32173807353714371327175317031))).map Grid.toRows)
private def box27686_14_gram525_run0 : Option (Grid 12) := box27686_14_gram525_run0Rows.map Grid.ofRows
private theorem box27686_14_gram525_run0_eq : (box27686_14_gram519_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341a490a94098409740321084a7a37587a375a387938493a983a07390737051a341503140319870974021303210a37587a32173807353714371327175317031)) = box27686_14_gram525_run0 := by decide +kernel

private def box27686_14_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram525_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051))).map Grid.toRows)
private def box27686_14_gram525_run32 : Option (Grid 12) := box27686_14_gram525_run32Rows.map Grid.ofRows
private theorem box27686_14_gram525_run32_eq : (box27686_14_gram525_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051)) = box27686_14_gram525_run32 := by decide +kernel

private def box27686_14_gram525_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram525_run32.bind (run row27686Orientation.signs 10 0x52b6b265b2a3ba73b573a273527353713271a341))).map Grid.toRows)
private def box27686_14_gram525_run64 : Option (Grid 12) := box27686_14_gram525_run64Rows.map Grid.ofRows
private theorem box27686_14_gram525_run64_eq : (box27686_14_gram525_run32.bind (run row27686Orientation.signs 10 0x52b6b265b2a3ba73b573a273527353713271a341)) = box27686_14_gram525_run64 := by decide +kernel

private theorem box27686_14_gram525_run : box27686_14_gram519_right.bind (run row27686Orientation.signs 74 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341a490a94098409740321084a7a37587a375a387938493a983a07390737051a341503140319870974021303210a37587a32173807353714371327175317031) = box27686_14_gram525_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341a490a94098409740321084a7a37587a375a387938493a983a07390737051a341503140319870974021303210a37587a32173807353714371327175317031 box27686_14_gram525_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051 box27686_14_gram525_run32_eq (box27686_14_gram525_run64_eq))

def box27686_14_gram525 : Tree 12 := .close 74 0x52b6b265b2a3ba73b573a273527353713271a34132a0a490b3a9b7a873a8a37587a375a38793ba83a983b783a273a0735371a34132a0a490a9409740b3a9b398a37575a38793a9839873a273a073907353717051a341a490a94098409740321084a7a37587a375a387938493a983a07390737051a341503140319870974021303210a37587a32173807353714371327175317031
private theorem box27686_14_gram525_checked : box27686_14_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram525_run (by decide +kernel)

def box27686_14_gram519 : Tree 12 := .split 6 0x87a3a341403175a1a4714371 3 7 (27071641644031) box27686_14_gram520 box27686_14_gram525
private theorem box27686_14_gram519_checked : box27686_14_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram519_run box27686_14_gram519_left_eq box27686_14_gram519_right_eq box27686_14_gram520_checked box27686_14_gram525_checked

def box27686_14_gram517 : Tree 12 := .split 5 0xa0514375507375a154a1 1 7 (-133837708556959) box27686_14_gram518 box27686_14_gram519
private theorem box27686_14_gram517_checked : box27686_14_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram517_run box27686_14_gram517_left_eq box27686_14_gram517_right_eq box27686_14_gram518_checked box27686_14_gram519_checked

def box27686_14_gram511 : Tree 12 := .split 1 0x7031 1 10 (137029133327610) box27686_14_gram512 box27686_14_gram517
private theorem box27686_14_gram511_checked : box27686_14_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram510_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram511_run box27686_14_gram511_left_eq box27686_14_gram511_right_eq box27686_14_gram512_checked box27686_14_gram517_checked

private def box27686_14_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram510_right.bind (run row27686Orientation.signs 4 0x5073437175317031))).map Grid.toRows)
private def box27686_14_gram526_run0 : Option (Grid 12) := box27686_14_gram526_run0Rows.map Grid.ofRows
private theorem box27686_14_gram526_run0_eq : (box27686_14_gram510_right.bind (run row27686Orientation.signs 4 0x5073437175317031)) = box27686_14_gram526_run0 := by decide +kernel

private theorem box27686_14_gram526_run : box27686_14_gram510_right.bind (run row27686Orientation.signs 4 0x5073437175317031) = box27686_14_gram526_run0 :=
  box27686_14_gram526_run0_eq

private def box27686_14_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram526_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram526_left : Option (Grid 12) := box27686_14_gram526_leftRows.map Grid.ofRows
private theorem box27686_14_gram526_left_eq : splitChild? row27686Orientation.signs box27686_14_gram526_run0 0 0 1 10 (137029133327610) false = box27686_14_gram526_left := by decide +kernel

private def box27686_14_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram526_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram526_right : Option (Grid 12) := box27686_14_gram526_rightRows.map Grid.ofRows
private theorem box27686_14_gram526_right_eq : splitChild? row27686Orientation.signs box27686_14_gram526_run0 0 0 1 10 (137029133327610) true = box27686_14_gram526_right := by decide +kernel

private def box27686_14_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram526_left.bind (run row27686Orientation.signs 3 0x435154a1a051))).map Grid.toRows)
private def box27686_14_gram527_run0 : Option (Grid 12) := box27686_14_gram527_run0Rows.map Grid.ofRows
private theorem box27686_14_gram527_run0_eq : (box27686_14_gram526_left.bind (run row27686Orientation.signs 3 0x435154a1a051)) = box27686_14_gram527_run0 := by decide +kernel

private theorem box27686_14_gram527_run : box27686_14_gram526_left.bind (run row27686Orientation.signs 3 0x435154a1a051) = box27686_14_gram527_run0 :=
  box27686_14_gram527_run0_eq

private def box27686_14_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram527_run0 0 0 1 7 (-133837708556959) false).map Grid.toRows)
private def box27686_14_gram527_left : Option (Grid 12) := box27686_14_gram527_leftRows.map Grid.ofRows
private theorem box27686_14_gram527_left_eq : splitChild? row27686Orientation.signs box27686_14_gram527_run0 0 0 1 7 (-133837708556959) false = box27686_14_gram527_left := by decide +kernel

private def box27686_14_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram527_run0 0 0 1 7 (-133837708556959) true).map Grid.toRows)
private def box27686_14_gram527_right : Option (Grid 12) := box27686_14_gram527_rightRows.map Grid.ofRows
private theorem box27686_14_gram527_right_eq : splitChild? row27686Orientation.signs box27686_14_gram527_run0 0 0 1 7 (-133837708556959) true = box27686_14_gram527_right := by decide +kernel

private def box27686_14_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram527_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_14_gram528_run0 : Option (Grid 12) := box27686_14_gram528_run0Rows.map Grid.ofRows
private theorem box27686_14_gram528_run0_eq : (box27686_14_gram527_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_14_gram528_run0 := by decide +kernel

private theorem box27686_14_gram528_run : box27686_14_gram527_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_14_gram528_run0 :=
  box27686_14_gram528_run0_eq

def box27686_14_gram528 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_14_gram528_checked : box27686_14_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram527_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram528_run (by decide +kernel)

private def box27686_14_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram527_right.bind (run row27686Orientation.signs 28 0xa09490a3a983a34198a0a490a940a983a07380734351a3414031987087a380a3a073547143517051a3419740a37575a154a1a47143717031))).map Grid.toRows)
private def box27686_14_gram529_run0 : Option (Grid 12) := box27686_14_gram529_run0Rows.map Grid.ofRows
private theorem box27686_14_gram529_run0_eq : (box27686_14_gram527_right.bind (run row27686Orientation.signs 28 0xa09490a3a983a34198a0a490a940a983a07380734351a3414031987087a380a3a073547143517051a3419740a37575a154a1a47143717031)) = box27686_14_gram529_run0 := by decide +kernel

private theorem box27686_14_gram529_run : box27686_14_gram527_right.bind (run row27686Orientation.signs 28 0xa09490a3a983a34198a0a490a940a983a07380734351a3414031987087a380a3a073547143517051a3419740a37575a154a1a47143717031) = box27686_14_gram529_run0 :=
  box27686_14_gram529_run0_eq

def box27686_14_gram529 : Tree 12 := .close 28 0xa09490a3a983a34198a0a490a940a983a07380734351a3414031987087a380a3a073547143517051a3419740a37575a154a1a47143717031
private theorem box27686_14_gram529_checked : box27686_14_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram529_run (by decide +kernel)

def box27686_14_gram527 : Tree 12 := .split 3 0x435154a1a051 1 7 (-133837708556959) box27686_14_gram528 box27686_14_gram529
private theorem box27686_14_gram527_checked : box27686_14_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram527_run box27686_14_gram527_left_eq box27686_14_gram527_right_eq box27686_14_gram528_checked box27686_14_gram529_checked

private def box27686_14_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram526_right.bind (run row27686Orientation.signs 10 0x75a35371a341753171a5a375437575a154a1a471))).map Grid.toRows)
private def box27686_14_gram530_run0 : Option (Grid 12) := box27686_14_gram530_run0Rows.map Grid.ofRows
private theorem box27686_14_gram530_run0_eq : (box27686_14_gram526_right.bind (run row27686Orientation.signs 10 0x75a35371a341753171a5a375437575a154a1a471)) = box27686_14_gram530_run0 := by decide +kernel

private theorem box27686_14_gram530_run : box27686_14_gram526_right.bind (run row27686Orientation.signs 10 0x75a35371a341753171a5a375437575a154a1a471) = box27686_14_gram530_run0 :=
  box27686_14_gram530_run0_eq

def box27686_14_gram530 : Tree 12 := .close 10 0x75a35371a341753171a5a375437575a154a1a471
private theorem box27686_14_gram530_checked : box27686_14_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram530_run (by decide +kernel)

def box27686_14_gram526 : Tree 12 := .split 4 0x5073437175317031 1 10 (137029133327610) box27686_14_gram527 box27686_14_gram530
private theorem box27686_14_gram526_checked : box27686_14_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram510_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram526_run box27686_14_gram526_left_eq box27686_14_gram526_right_eq box27686_14_gram527_checked box27686_14_gram530_checked

def box27686_14_gram510 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (39037442363796) box27686_14_gram511 box27686_14_gram526
private theorem box27686_14_gram510_checked : box27686_14_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram510_run box27686_14_gram510_left_eq box27686_14_gram510_right_eq box27686_14_gram511_checked box27686_14_gram526_checked

def box27686_14_gram508 : Tree 12 := .split 0 0x0 1 7 (-153822790157273) box27686_14_gram509 box27686_14_gram510
private theorem box27686_14_gram508_checked : box27686_14_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram508_run box27686_14_gram508_left_eq box27686_14_gram508_right_eq box27686_14_gram509_checked box27686_14_gram510_checked

private def box27686_14_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram507_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_14_gram531_run0 : Option (Grid 12) := box27686_14_gram531_run0Rows.map Grid.ofRows
private theorem box27686_14_gram531_run0_eq : (box27686_14_gram507_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_14_gram531_run0 := by decide +kernel

private theorem box27686_14_gram531_run : box27686_14_gram507_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_14_gram531_run0 :=
  box27686_14_gram531_run0_eq

private def box27686_14_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram531_run0 0 0 1 7 (-141134325675370) false).map Grid.toRows)
private def box27686_14_gram531_left : Option (Grid 12) := box27686_14_gram531_leftRows.map Grid.ofRows
private theorem box27686_14_gram531_left_eq : splitChild? row27686Orientation.signs box27686_14_gram531_run0 0 0 1 7 (-141134325675370) false = box27686_14_gram531_left := by decide +kernel

private def box27686_14_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram531_run0 0 0 1 7 (-141134325675370) true).map Grid.toRows)
private def box27686_14_gram531_right : Option (Grid 12) := box27686_14_gram531_rightRows.map Grid.ofRows
private theorem box27686_14_gram531_right_eq : splitChild? row27686Orientation.signs box27686_14_gram531_run0 0 0 1 7 (-141134325675370) true = box27686_14_gram531_right := by decide +kernel

private def box27686_14_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram531_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_14_gram532_run0 : Option (Grid 12) := box27686_14_gram532_run0Rows.map Grid.ofRows
private theorem box27686_14_gram532_run0_eq : (box27686_14_gram531_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_14_gram532_run0 := by decide +kernel

private theorem box27686_14_gram532_run : box27686_14_gram531_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_14_gram532_run0 :=
  box27686_14_gram532_run0_eq

def box27686_14_gram532 : Tree 12 := .close 1 0x7531
private theorem box27686_14_gram532_checked : box27686_14_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram531_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram532_run (by decide +kernel)

private def box27686_14_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram531_right.bind (run row27686Orientation.signs 14 0x98a3a94092303210a47575a35471a351a05150312173507353719741))).map Grid.toRows)
private def box27686_14_gram533_run0 : Option (Grid 12) := box27686_14_gram533_run0Rows.map Grid.ofRows
private theorem box27686_14_gram533_run0_eq : (box27686_14_gram531_right.bind (run row27686Orientation.signs 14 0x98a3a94092303210a47575a35471a351a05150312173507353719741)) = box27686_14_gram533_run0 := by decide +kernel

private theorem box27686_14_gram533_run : box27686_14_gram531_right.bind (run row27686Orientation.signs 14 0x98a3a94092303210a47575a35471a351a05150312173507353719741) = box27686_14_gram533_run0 :=
  box27686_14_gram533_run0_eq

private def box27686_14_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram533_run0 0 0 1 10 (182245407631242) false).map Grid.toRows)
private def box27686_14_gram533_left : Option (Grid 12) := box27686_14_gram533_leftRows.map Grid.ofRows
private theorem box27686_14_gram533_left_eq : splitChild? row27686Orientation.signs box27686_14_gram533_run0 0 0 1 10 (182245407631242) false = box27686_14_gram533_left := by decide +kernel

private def box27686_14_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram533_run0 0 0 1 10 (182245407631242) true).map Grid.toRows)
private def box27686_14_gram533_right : Option (Grid 12) := box27686_14_gram533_rightRows.map Grid.ofRows
private theorem box27686_14_gram533_right_eq : splitChild? row27686Orientation.signs box27686_14_gram533_run0 0 0 1 10 (182245407631242) true = box27686_14_gram533_right := by decide +kernel

private def box27686_14_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram533_left.bind (run row27686Orientation.signs 32 0x84a78793984084a787a375a387938493a273984097408493984080a370a38493a351a05170315031403184a7437587a375a354715371735175a3a351537175a3a351537175a380a1a47153717351a051))).map Grid.toRows)
private def box27686_14_gram534_run0 : Option (Grid 12) := box27686_14_gram534_run0Rows.map Grid.ofRows
private theorem box27686_14_gram534_run0_eq : (box27686_14_gram533_left.bind (run row27686Orientation.signs 32 0x84a78793984084a787a375a387938493a273984097408493984080a370a38493a351a05170315031403184a7437587a375a354715371735175a3a351537175a3a351537175a380a1a47153717351a051)) = box27686_14_gram534_run0 := by decide +kernel

private def box27686_14_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram534_run0.bind (run row27686Orientation.signs 8 0x84a78793984084a787a375a387938493))).map Grid.toRows)
private def box27686_14_gram534_run32 : Option (Grid 12) := box27686_14_gram534_run32Rows.map Grid.ofRows
private theorem box27686_14_gram534_run32_eq : (box27686_14_gram534_run0.bind (run row27686Orientation.signs 8 0x84a78793984084a787a375a387938493)) = box27686_14_gram534_run32 := by decide +kernel

private theorem box27686_14_gram534_run : box27686_14_gram533_left.bind (run row27686Orientation.signs 40 0x84a78793984084a787a375a387938493a273984097408493984080a370a38493a351a05170315031403184a7437587a375a354715371735175a3a351537175a3a351537175a380a1a47153717351a051) = box27686_14_gram534_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x84a78793984084a787a375a387938493a273984097408493984080a370a38493a351a05170315031403184a7437587a375a354715371735175a3a351537175a3a351537175a380a1a47153717351a051 box27686_14_gram534_run0_eq (box27686_14_gram534_run32_eq)

private def box27686_14_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram534_run32 0 0 1 7 (-127493476316008) false).map Grid.toRows)
private def box27686_14_gram534_left : Option (Grid 12) := box27686_14_gram534_leftRows.map Grid.ofRows
private theorem box27686_14_gram534_left_eq : splitChild? row27686Orientation.signs box27686_14_gram534_run32 0 0 1 7 (-127493476316008) false = box27686_14_gram534_left := by decide +kernel

private def box27686_14_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram534_run32 0 0 1 7 (-127493476316008) true).map Grid.toRows)
private def box27686_14_gram534_right : Option (Grid 12) := box27686_14_gram534_rightRows.map Grid.ofRows
private theorem box27686_14_gram534_right_eq : splitChild? row27686Orientation.signs box27686_14_gram534_run32 0 0 1 7 (-127493476316008) true = box27686_14_gram534_right := by decide +kernel

private def box27686_14_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram534_left.bind (run row27686Orientation.signs 4 0xa573537173517531))).map Grid.toRows)
private def box27686_14_gram535_run0 : Option (Grid 12) := box27686_14_gram535_run0Rows.map Grid.ofRows
private theorem box27686_14_gram535_run0_eq : (box27686_14_gram534_left.bind (run row27686Orientation.signs 4 0xa573537173517531)) = box27686_14_gram535_run0 := by decide +kernel

private theorem box27686_14_gram535_run : box27686_14_gram534_left.bind (run row27686Orientation.signs 4 0xa573537173517531) = box27686_14_gram535_run0 :=
  box27686_14_gram535_run0_eq

def box27686_14_gram535 : Tree 12 := .close 4 0xa573537173517531
private theorem box27686_14_gram535_checked : box27686_14_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram534_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram535_run (by decide +kernel)

private def box27686_14_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram534_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a273907354715371a3517351a051705170315031403132a09740437575a3a27354715371a3517351705170315031403132a0984075a3a273a471847153714371735132a0))).map Grid.toRows)
private def box27686_14_gram536_run0 : Option (Grid 12) := box27686_14_gram536_run0Rows.map Grid.ofRows
private theorem box27686_14_gram536_run0_eq : (box27686_14_gram534_right.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a273907354715371a3517351a051705170315031403132a09740437575a3a27354715371a3517351705170315031403132a0984075a3a273a471847153714371735132a0)) = box27686_14_gram536_run0 := by decide +kernel

private def box27686_14_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram536_run0.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a2739073))).map Grid.toRows)
private def box27686_14_gram536_run32 : Option (Grid 12) := box27686_14_gram536_run32Rows.map Grid.ofRows
private theorem box27686_14_gram536_run32_eq : (box27686_14_gram536_run0.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a2739073)) = box27686_14_gram536_run32 := by decide +kernel

private def box27686_14_gram536_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram536_run32.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273))).map Grid.toRows)
private def box27686_14_gram536_run64 : Option (Grid 12) := box27686_14_gram536_run64Rows.map Grid.ofRows
private theorem box27686_14_gram536_run64_eq : (box27686_14_gram536_run32.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273)) = box27686_14_gram536_run64 := by decide +kernel

private def box27686_14_gram536_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram536_run64.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031))).map Grid.toRows)
private def box27686_14_gram536_run96 : Option (Grid 12) := box27686_14_gram536_run96Rows.map Grid.ofRows
private theorem box27686_14_gram536_run96_eq : (box27686_14_gram536_run64.bind (run row27686Orientation.signs 32 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031)) = box27686_14_gram536_run96 := by decide +kernel

private def box27686_14_gram536_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram536_run96.bind (run row27686Orientation.signs 24 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073))).map Grid.toRows)
private def box27686_14_gram536_run128 : Option (Grid 12) := box27686_14_gram536_run128Rows.map Grid.ofRows
private theorem box27686_14_gram536_run128_eq : (box27686_14_gram536_run96.bind (run row27686Orientation.signs 24 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073)) = box27686_14_gram536_run128 := by decide +kernel

private theorem box27686_14_gram536_run : box27686_14_gram534_right.bind (run row27686Orientation.signs 152 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a273907354715371a3517351a051705170315031403132a09740437575a3a27354715371a3517351705170315031403132a0984075a3a273a471847153714371735132a0) = box27686_14_gram536_run128 :=
  run_from_eq row27686Orientation.signs 32 120 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a273907354715371a3517351a051705170315031403132a09740437575a3a27354715371a3517351705170315031403132a0984075a3a273a471847153714371735132a0 box27686_14_gram536_run0_eq (run_from_eq row27686Orientation.signs 32 88 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a2739073 box27686_14_gram536_run32_eq (run_from_eq row27686Orientation.signs 32 56 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273 box27686_14_gram536_run64_eq (run_from_eq row27686Orientation.signs 32 24 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031 box27686_14_gram536_run96_eq (box27686_14_gram536_run128_eq))))

def box27686_14_gram536 : Tree 12 := .close 152 0xa3b9a3b8b397b375ba93b793b7a8b375b793b792ba329740b7a8b398b375b26575a392a3a9839873b573a27352739073b792ba325371a351735192a032a0a9409740b7a8b398b375b26587a375a392a38793ba83a983b7839873b573a273527390735371a3517351a051705170315031403132a09740b7a8b398437587a375a38793ba83b7839873a273907354715371a3517351a051705170315031403132a09740b398437587a375a387939873a273907354715371a3517351a051705170315031403132a09740437587a375a3a273907354715371a3517351a051705170315031403132a09740437575a3a273907354715371a3517351a051705170315031403132a09740437575a3a27354715371a3517351705170315031403132a0984075a3a273a471847153714371735132a0
private theorem box27686_14_gram536_checked : box27686_14_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram534_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram536_run (by decide +kernel)

def box27686_14_gram534 : Tree 12 := .split 40 0x84a78793984084a787a375a387938493a273984097408493984080a370a38493a351a05170315031403184a7437587a375a354715371735175a3a351537175a3a351537175a380a1a47153717351a051 1 7 (-127493476316008) box27686_14_gram535 box27686_14_gram536
private theorem box27686_14_gram534_checked : box27686_14_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram534_run box27686_14_gram534_left_eq box27686_14_gram534_right_eq box27686_14_gram535_checked box27686_14_gram536_checked

private def box27686_14_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram533_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram537_run0 : Option (Grid 12) := box27686_14_gram537_run0Rows.map Grid.ofRows
private theorem box27686_14_gram537_run0_eq : (box27686_14_gram533_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram537_run0 := by decide +kernel

private theorem box27686_14_gram537_run : box27686_14_gram533_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram537_run0 :=
  box27686_14_gram537_run0_eq

def box27686_14_gram537 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram537_checked : box27686_14_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram537_run (by decide +kernel)

def box27686_14_gram533 : Tree 12 := .split 14 0x98a3a94092303210a47575a35471a351a05150312173507353719741 1 10 (182245407631242) box27686_14_gram534 box27686_14_gram537
private theorem box27686_14_gram533_checked : box27686_14_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram533_run box27686_14_gram533_left_eq box27686_14_gram533_right_eq box27686_14_gram534_checked box27686_14_gram537_checked

def box27686_14_gram531 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-141134325675370) box27686_14_gram532 box27686_14_gram533
private theorem box27686_14_gram531_checked : box27686_14_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram531_run box27686_14_gram531_left_eq box27686_14_gram531_right_eq box27686_14_gram532_checked box27686_14_gram533_checked

def box27686_14_gram507 : Tree 12 := .split 3 0x713091737031 1 10 (160205639698576) box27686_14_gram508 box27686_14_gram531
private theorem box27686_14_gram507_checked : box27686_14_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram506_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram507_run box27686_14_gram507_left_eq box27686_14_gram507_right_eq box27686_14_gram508_checked box27686_14_gram531_checked

private def box27686_14_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram506_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531))).map Grid.toRows)
private def box27686_14_gram538_run0 : Option (Grid 12) := box27686_14_gram538_run0Rows.map Grid.ofRows
private theorem box27686_14_gram538_run0_eq : (box27686_14_gram506_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531)) = box27686_14_gram538_run0 := by decide +kernel

private theorem box27686_14_gram538_run : box27686_14_gram506_right.bind (run row27686Orientation.signs 7 0x73212130321071a5217332717531) = box27686_14_gram538_run0 :=
  box27686_14_gram538_run0_eq

def box27686_14_gram538 : Tree 12 := .close 7 0x73212130321071a5217332717531
private theorem box27686_14_gram538_checked : box27686_14_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram506_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram538_run (by decide +kernel)

def box27686_14_gram506 : Tree 12 := .split 0 0x0 3 7 (62969043803326) box27686_14_gram507 box27686_14_gram538
theorem box27686_14_gram506_checked : box27686_14_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram460_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram506_run box27686_14_gram506_left_eq box27686_14_gram506_right_eq box27686_14_gram507_checked box27686_14_gram538_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
