module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_9_gram505_run : box36653_9_gram461_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram461_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram461_right

private def box36653_9_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram461_right 0 0 0 5 (173368048372834) false).map Grid.toRows)
private def box36653_9_gram505_left : Option (Grid 11) := box36653_9_gram505_leftRows.map Grid.ofRows
private theorem box36653_9_gram505_left_eq : splitChild? row36653Orientation.signs box36653_9_gram461_right 0 0 0 5 (173368048372834) false = box36653_9_gram505_left := by decide +kernel

private def box36653_9_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram461_right 0 0 0 5 (173368048372834) true).map Grid.toRows)
private def box36653_9_gram505_right : Option (Grid 11) := box36653_9_gram505_rightRows.map Grid.ofRows
private theorem box36653_9_gram505_right_eq : splitChild? row36653Orientation.signs box36653_9_gram461_right 0 0 0 5 (173368048372834) true = box36653_9_gram505_right := by decide +kernel

private def box36653_9_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram505_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram506_run0 : Option (Grid 11) := box36653_9_gram506_run0Rows.map Grid.ofRows
private theorem box36653_9_gram506_run0_eq : (box36653_9_gram505_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram506_run0 := by decide +kernel

private theorem box36653_9_gram506_run : box36653_9_gram505_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram506_run0 :=
  box36653_9_gram506_run0_eq

private def box36653_9_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram506_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram506_left : Option (Grid 11) := box36653_9_gram506_leftRows.map Grid.ofRows
private theorem box36653_9_gram506_left_eq : splitChild? row36653Orientation.signs box36653_9_gram506_run0 0 0 0 8 (123071375937892) false = box36653_9_gram506_left := by decide +kernel

private def box36653_9_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram506_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram506_right : Option (Grid 11) := box36653_9_gram506_rightRows.map Grid.ofRows
private theorem box36653_9_gram506_right_eq : splitChild? row36653Orientation.signs box36653_9_gram506_run0 0 0 0 8 (123071375937892) true = box36653_9_gram506_right := by decide +kernel

private def box36653_9_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram506_left.bind (run row36653Orientation.signs 8 0x54a1438053104210a185408131808150))).map Grid.toRows)
private def box36653_9_gram507_run0 : Option (Grid 11) := box36653_9_gram507_run0Rows.map Grid.ofRows
private theorem box36653_9_gram507_run0_eq : (box36653_9_gram506_left.bind (run row36653Orientation.signs 8 0x54a1438053104210a185408131808150)) = box36653_9_gram507_run0 := by decide +kernel

private theorem box36653_9_gram507_run : box36653_9_gram506_left.bind (run row36653Orientation.signs 8 0x54a1438053104210a185408131808150) = box36653_9_gram507_run0 :=
  box36653_9_gram507_run0_eq

private def box36653_9_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram507_run0 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram507_left : Option (Grid 11) := box36653_9_gram507_leftRows.map Grid.ofRows
private theorem box36653_9_gram507_left_eq : splitChild? row36653Orientation.signs box36653_9_gram507_run0 0 0 5 8 (-22478031068009) false = box36653_9_gram507_left := by decide +kernel

private def box36653_9_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram507_run0 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram507_right : Option (Grid 11) := box36653_9_gram507_rightRows.map Grid.ofRows
private theorem box36653_9_gram507_right_eq : splitChild? row36653Orientation.signs box36653_9_gram507_run0 0 0 5 8 (-22478031068009) true = box36653_9_gram507_right := by decide +kernel

private def box36653_9_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram507_left.bind (run row36653Orientation.signs 5 0x53a8a340a052a2858250))).map Grid.toRows)
private def box36653_9_gram508_run0 : Option (Grid 11) := box36653_9_gram508_run0Rows.map Grid.ofRows
private theorem box36653_9_gram508_run0_eq : (box36653_9_gram507_left.bind (run row36653Orientation.signs 5 0x53a8a340a052a2858250)) = box36653_9_gram508_run0 := by decide +kernel

private theorem box36653_9_gram508_run : box36653_9_gram507_left.bind (run row36653Orientation.signs 5 0x53a8a340a052a2858250) = box36653_9_gram508_run0 :=
  box36653_9_gram508_run0_eq

private def box36653_9_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram508_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram508_left : Option (Grid 11) := box36653_9_gram508_leftRows.map Grid.ofRows
private theorem box36653_9_gram508_left_eq : splitChild? row36653Orientation.signs box36653_9_gram508_run0 0 0 0 5 (160793880264098) false = box36653_9_gram508_left := by decide +kernel

private def box36653_9_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram508_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram508_right : Option (Grid 11) := box36653_9_gram508_rightRows.map Grid.ofRows
private theorem box36653_9_gram508_right_eq : splitChild? row36653Orientation.signs box36653_9_gram508_run0 0 0 0 5 (160793880264098) true = box36653_9_gram508_right := by decide +kernel

private def box36653_9_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram508_left.bind (run row36653Orientation.signs 8 0x3241438032404286645365824051548082502150))).map Grid.toRows)
private def box36653_9_gram509_run0 : Option (Grid 11) := box36653_9_gram509_run0Rows.map Grid.ofRows
private theorem box36653_9_gram509_run0_eq : (box36653_9_gram508_left.bind (run row36653Orientation.signs 8 0x3241438032404286645365824051548082502150)) = box36653_9_gram509_run0 := by decide +kernel

private def box36653_9_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram509_run0.bind (run row36653Orientation.signs 2 0x32414380))).map Grid.toRows)
private def box36653_9_gram509_run8 : Option (Grid 11) := box36653_9_gram509_run8Rows.map Grid.ofRows
private theorem box36653_9_gram509_run8_eq : (box36653_9_gram509_run0.bind (run row36653Orientation.signs 2 0x32414380)) = box36653_9_gram509_run8 := by decide +kernel

private theorem box36653_9_gram509_run : box36653_9_gram508_left.bind (run row36653Orientation.signs 10 0x3241438032404286645365824051548082502150) = box36653_9_gram509_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x3241438032404286645365824051548082502150 box36653_9_gram509_run0_eq (box36653_9_gram509_run8_eq)

def box36653_9_gram509 : Tree 11 := .close 10 0x3241438032404286645365824051548082502150
private theorem box36653_9_gram509_checked : box36653_9_gram509.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram508_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram509_run (by decide +kernel)

private def box36653_9_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram508_right.bind (run row36653Orientation.signs 8 0x40324051324142314380324054204286645365824081825081502150))).map Grid.toRows)
private def box36653_9_gram510_run0 : Option (Grid 11) := box36653_9_gram510_run0Rows.map Grid.ofRows
private theorem box36653_9_gram510_run0_eq : (box36653_9_gram508_right.bind (run row36653Orientation.signs 8 0x40324051324142314380324054204286645365824081825081502150)) = box36653_9_gram510_run0 := by decide +kernel

private def box36653_9_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram510_run0.bind (run row36653Orientation.signs 6 0x403240513241423143803240))).map Grid.toRows)
private def box36653_9_gram510_run8 : Option (Grid 11) := box36653_9_gram510_run8Rows.map Grid.ofRows
private theorem box36653_9_gram510_run8_eq : (box36653_9_gram510_run0.bind (run row36653Orientation.signs 6 0x403240513241423143803240)) = box36653_9_gram510_run8 := by decide +kernel

private theorem box36653_9_gram510_run : box36653_9_gram508_right.bind (run row36653Orientation.signs 14 0x40324051324142314380324054204286645365824081825081502150) = box36653_9_gram510_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40324051324142314380324054204286645365824081825081502150 box36653_9_gram510_run0_eq (box36653_9_gram510_run8_eq)

def box36653_9_gram510 : Tree 11 := .close 14 0x40324051324142314380324054204286645365824081825081502150
private theorem box36653_9_gram510_checked : box36653_9_gram510.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram508_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram510_run (by decide +kernel)

def box36653_9_gram508 : Tree 11 := .split 5 0x53a8a340a052a2858250 0 5 (160793880264098) box36653_9_gram509 box36653_9_gram510
private theorem box36653_9_gram508_checked : box36653_9_gram508.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram507_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram508_run box36653_9_gram508_left_eq box36653_9_gram508_right_eq box36653_9_gram509_checked box36653_9_gram510_checked

private def box36653_9_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram507_right.bind (run row36653Orientation.signs 8 0x6321324061844263216361436432613242314380324061204286438561846453604365824051548053808250))).map Grid.toRows)
private def box36653_9_gram511_run0 : Option (Grid 11) := box36653_9_gram511_run0Rows.map Grid.ofRows
private theorem box36653_9_gram511_run0_eq : (box36653_9_gram507_right.bind (run row36653Orientation.signs 8 0x6321324061844263216361436432613242314380324061204286438561846453604365824051548053808250)) = box36653_9_gram511_run0 := by decide +kernel

private def box36653_9_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram511_run0.bind (run row36653Orientation.signs 8 0x63213240618442632163614364326132423143803240612042864385))).map Grid.toRows)
private def box36653_9_gram511_run8 : Option (Grid 11) := box36653_9_gram511_run8Rows.map Grid.ofRows
private theorem box36653_9_gram511_run8_eq : (box36653_9_gram511_run0.bind (run row36653Orientation.signs 8 0x63213240618442632163614364326132423143803240612042864385)) = box36653_9_gram511_run8 := by decide +kernel

private def box36653_9_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram511_run8.bind (run row36653Orientation.signs 6 0x632132406184426321636143))).map Grid.toRows)
private def box36653_9_gram511_run16 : Option (Grid 11) := box36653_9_gram511_run16Rows.map Grid.ofRows
private theorem box36653_9_gram511_run16_eq : (box36653_9_gram511_run8.bind (run row36653Orientation.signs 6 0x632132406184426321636143)) = box36653_9_gram511_run16 := by decide +kernel

private theorem box36653_9_gram511_run : box36653_9_gram507_right.bind (run row36653Orientation.signs 22 0x6321324061844263216361436432613242314380324061204286438561846453604365824051548053808250) = box36653_9_gram511_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x6321324061844263216361436432613242314380324061204286438561846453604365824051548053808250 box36653_9_gram511_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x63213240618442632163614364326132423143803240612042864385 box36653_9_gram511_run8_eq (box36653_9_gram511_run16_eq))

def box36653_9_gram511 : Tree 11 := .close 22 0x6321324061844263216361436432613242314380324061204286438561846453604365824051548053808250
private theorem box36653_9_gram511_checked : box36653_9_gram511.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram507_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram511_run (by decide +kernel)

def box36653_9_gram507 : Tree 11 := .split 8 0x54a1438053104210a185408131808150 5 8 (-22478031068009) box36653_9_gram508 box36653_9_gram511
private theorem box36653_9_gram507_checked : box36653_9_gram507.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram506_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram507_run box36653_9_gram507_left_eq box36653_9_gram507_right_eq box36653_9_gram508_checked box36653_9_gram511_checked

private def box36653_9_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram506_right.bind (run row36653Orientation.signs 8 0xa3844380326053203210608340833180))).map Grid.toRows)
private def box36653_9_gram512_run0 : Option (Grid 11) := box36653_9_gram512_run0Rows.map Grid.ofRows
private theorem box36653_9_gram512_run0_eq : (box36653_9_gram506_right.bind (run row36653Orientation.signs 8 0xa3844380326053203210608340833180)) = box36653_9_gram512_run0 := by decide +kernel

private theorem box36653_9_gram512_run : box36653_9_gram506_right.bind (run row36653Orientation.signs 8 0xa3844380326053203210608340833180) = box36653_9_gram512_run0 :=
  box36653_9_gram512_run0_eq

private def box36653_9_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram512_run0 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram512_left : Option (Grid 11) := box36653_9_gram512_leftRows.map Grid.ofRows
private theorem box36653_9_gram512_left_eq : splitChild? row36653Orientation.signs box36653_9_gram512_run0 0 0 5 8 (-22478031068009) false = box36653_9_gram512_left := by decide +kernel

private def box36653_9_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram512_run0 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram512_right : Option (Grid 11) := box36653_9_gram512_rightRows.map Grid.ofRows
private theorem box36653_9_gram512_right_eq : splitChild? row36653Orientation.signs box36653_9_gram512_run0 0 0 5 8 (-22478031068009) true = box36653_9_gram512_right := by decide +kernel

private def box36653_9_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram512_left.bind (run row36653Orientation.signs 8 0x53a8a3844051438554a153a8a18553808150))).map Grid.toRows)
private def box36653_9_gram513_run0 : Option (Grid 11) := box36653_9_gram513_run0Rows.map Grid.ofRows
private theorem box36653_9_gram513_run0_eq : (box36653_9_gram512_left.bind (run row36653Orientation.signs 8 0x53a8a3844051438554a153a8a18553808150)) = box36653_9_gram513_run0 := by decide +kernel

private def box36653_9_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram513_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_9_gram513_run8 : Option (Grid 11) := box36653_9_gram513_run8Rows.map Grid.ofRows
private theorem box36653_9_gram513_run8_eq : (box36653_9_gram513_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_9_gram513_run8 := by decide +kernel

private theorem box36653_9_gram513_run : box36653_9_gram512_left.bind (run row36653Orientation.signs 9 0x53a8a3844051438554a153a8a18553808150) = box36653_9_gram513_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8a3844051438554a153a8a18553808150 box36653_9_gram513_run0_eq (box36653_9_gram513_run8_eq)

private def box36653_9_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram513_run8 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram513_left : Option (Grid 11) := box36653_9_gram513_leftRows.map Grid.ofRows
private theorem box36653_9_gram513_left_eq : splitChild? row36653Orientation.signs box36653_9_gram513_run8 0 0 0 5 (160793880264098) false = box36653_9_gram513_left := by decide +kernel

private def box36653_9_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram513_run8 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram513_right : Option (Grid 11) := box36653_9_gram513_rightRows.map Grid.ofRows
private theorem box36653_9_gram513_right_eq : splitChild? row36653Orientation.signs box36653_9_gram513_run8 0 0 0 5 (160793880264098) true = box36653_9_gram513_right := by decide +kernel

private def box36653_9_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram513_left.bind (run row36653Orientation.signs 8 0x2165658461845463645361536582824154316120421053a84286a3854385645365824081538031808250815021505410))).map Grid.toRows)
private def box36653_9_gram514_run0 : Option (Grid 11) := box36653_9_gram514_run0Rows.map Grid.ofRows
private theorem box36653_9_gram514_run0_eq : (box36653_9_gram513_left.bind (run row36653Orientation.signs 8 0x2165658461845463645361536582824154316120421053a84286a3854385645365824081538031808250815021505410)) = box36653_9_gram514_run0 := by decide +kernel

private def box36653_9_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram514_run0.bind (run row36653Orientation.signs 8 0x2165658461845463645361536582824154316120421053a84286a38543856453))).map Grid.toRows)
private def box36653_9_gram514_run8 : Option (Grid 11) := box36653_9_gram514_run8Rows.map Grid.ofRows
private theorem box36653_9_gram514_run8_eq : (box36653_9_gram514_run0.bind (run row36653Orientation.signs 8 0x2165658461845463645361536582824154316120421053a84286a38543856453)) = box36653_9_gram514_run8 := by decide +kernel

private def box36653_9_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram514_run8.bind (run row36653Orientation.signs 8 0x21656584618454636453615365828241))).map Grid.toRows)
private def box36653_9_gram514_run16 : Option (Grid 11) := box36653_9_gram514_run16Rows.map Grid.ofRows
private theorem box36653_9_gram514_run16_eq : (box36653_9_gram514_run8.bind (run row36653Orientation.signs 8 0x21656584618454636453615365828241)) = box36653_9_gram514_run16 := by decide +kernel

private theorem box36653_9_gram514_run : box36653_9_gram513_left.bind (run row36653Orientation.signs 24 0x2165658461845463645361536582824154316120421053a84286a3854385645365824081538031808250815021505410) = box36653_9_gram514_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x2165658461845463645361536582824154316120421053a84286a3854385645365824081538031808250815021505410 box36653_9_gram514_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x2165658461845463645361536582824154316120421053a84286a38543856453 box36653_9_gram514_run8_eq (box36653_9_gram514_run16_eq))

def box36653_9_gram514 : Tree 11 := .close 24 0x2165658461845463645361536582824154316120421053a84286a3854385645365824081538031808250815021505410
private theorem box36653_9_gram514_checked : box36653_9_gram514.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram513_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram514_run (by decide +kernel)

private def box36653_9_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram513_right.bind (run row36653Orientation.signs 8 0x421042864085826521656584618454636453615365828241543142316120421042864385645365824081538031808250815021505410))).map Grid.toRows)
private def box36653_9_gram515_run0 : Option (Grid 11) := box36653_9_gram515_run0Rows.map Grid.ofRows
private theorem box36653_9_gram515_run0_eq : (box36653_9_gram513_right.bind (run row36653Orientation.signs 8 0x421042864085826521656584618454636453615365828241543142316120421042864385645365824081538031808250815021505410)) = box36653_9_gram515_run0 := by decide +kernel

private def box36653_9_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram515_run0.bind (run row36653Orientation.signs 8 0x4210428640858265216565846184546364536153658282415431423161204210428643856453))).map Grid.toRows)
private def box36653_9_gram515_run8 : Option (Grid 11) := box36653_9_gram515_run8Rows.map Grid.ofRows
private theorem box36653_9_gram515_run8_eq : (box36653_9_gram515_run0.bind (run row36653Orientation.signs 8 0x4210428640858265216565846184546364536153658282415431423161204210428643856453)) = box36653_9_gram515_run8 := by decide +kernel

private def box36653_9_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram515_run8.bind (run row36653Orientation.signs 8 0x42104286408582652165658461845463645361536582))).map Grid.toRows)
private def box36653_9_gram515_run16 : Option (Grid 11) := box36653_9_gram515_run16Rows.map Grid.ofRows
private theorem box36653_9_gram515_run16_eq : (box36653_9_gram515_run8.bind (run row36653Orientation.signs 8 0x42104286408582652165658461845463645361536582)) = box36653_9_gram515_run16 := by decide +kernel

private def box36653_9_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram515_run16.bind (run row36653Orientation.signs 3 0x421042864085))).map Grid.toRows)
private def box36653_9_gram515_run24 : Option (Grid 11) := box36653_9_gram515_run24Rows.map Grid.ofRows
private theorem box36653_9_gram515_run24_eq : (box36653_9_gram515_run16.bind (run row36653Orientation.signs 3 0x421042864085)) = box36653_9_gram515_run24 := by decide +kernel

private theorem box36653_9_gram515_run : box36653_9_gram513_right.bind (run row36653Orientation.signs 27 0x421042864085826521656584618454636453615365828241543142316120421042864385645365824081538031808250815021505410) = box36653_9_gram515_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x421042864085826521656584618454636453615365828241543142316120421042864385645365824081538031808250815021505410 box36653_9_gram515_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x4210428640858265216565846184546364536153658282415431423161204210428643856453 box36653_9_gram515_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x42104286408582652165658461845463645361536582 box36653_9_gram515_run16_eq (box36653_9_gram515_run24_eq)))

def box36653_9_gram515 : Tree 11 := .close 27 0x421042864085826521656584618454636453615365828241543142316120421042864385645365824081538031808250815021505410
private theorem box36653_9_gram515_checked : box36653_9_gram515.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram513_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram515_run (by decide +kernel)

def box36653_9_gram513 : Tree 11 := .split 9 0x53a8a3844051438554a153a8a18553808150 0 5 (160793880264098) box36653_9_gram514 box36653_9_gram515
private theorem box36653_9_gram513_checked : box36653_9_gram513.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram512_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram513_run box36653_9_gram513_left_eq box36653_9_gram513_right_eq box36653_9_gram514_checked box36653_9_gram515_checked

private def box36653_9_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram512_right.bind (run row36653Orientation.signs 8 0x504154204210428682656584645340514380541054a853a865824051548053808250))).map Grid.toRows)
private def box36653_9_gram516_run0 : Option (Grid 11) := box36653_9_gram516_run0Rows.map Grid.ofRows
private theorem box36653_9_gram516_run0_eq : (box36653_9_gram512_right.bind (run row36653Orientation.signs 8 0x504154204210428682656584645340514380541054a853a865824051548053808250)) = box36653_9_gram516_run0 := by decide +kernel

private def box36653_9_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram516_run0.bind (run row36653Orientation.signs 8 0x504154204210428682656584645340514380))).map Grid.toRows)
private def box36653_9_gram516_run8 : Option (Grid 11) := box36653_9_gram516_run8Rows.map Grid.ofRows
private theorem box36653_9_gram516_run8_eq : (box36653_9_gram516_run0.bind (run row36653Orientation.signs 8 0x504154204210428682656584645340514380)) = box36653_9_gram516_run8 := by decide +kernel

private def box36653_9_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram516_run8.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_9_gram516_run16 : Option (Grid 11) := box36653_9_gram516_run16Rows.map Grid.ofRows
private theorem box36653_9_gram516_run16_eq : (box36653_9_gram516_run8.bind (run row36653Orientation.signs 1 0x5041)) = box36653_9_gram516_run16 := by decide +kernel

private theorem box36653_9_gram516_run : box36653_9_gram512_right.bind (run row36653Orientation.signs 17 0x504154204210428682656584645340514380541054a853a865824051548053808250) = box36653_9_gram516_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x504154204210428682656584645340514380541054a853a865824051548053808250 box36653_9_gram516_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x504154204210428682656584645340514380 box36653_9_gram516_run8_eq (box36653_9_gram516_run16_eq))

def box36653_9_gram516 : Tree 11 := .close 17 0x504154204210428682656584645340514380541054a853a865824051548053808250
private theorem box36653_9_gram516_checked : box36653_9_gram516.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram512_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram516_run (by decide +kernel)

def box36653_9_gram512 : Tree 11 := .split 8 0xa3844380326053203210608340833180 5 8 (-22478031068009) box36653_9_gram513 box36653_9_gram516
private theorem box36653_9_gram512_checked : box36653_9_gram512.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram506_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram512_run box36653_9_gram512_left_eq box36653_9_gram512_right_eq box36653_9_gram513_checked box36653_9_gram516_checked

def box36653_9_gram506 : Tree 11 := .split 1 0x2150 0 8 (123071375937892) box36653_9_gram507 box36653_9_gram512
private theorem box36653_9_gram506_checked : box36653_9_gram506.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram505_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram506_run box36653_9_gram506_left_eq box36653_9_gram506_right_eq box36653_9_gram507_checked box36653_9_gram512_checked

private def box36653_9_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram505_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_9_gram517_run0 : Option (Grid 11) := box36653_9_gram517_run0Rows.map Grid.ofRows
private theorem box36653_9_gram517_run0_eq : (box36653_9_gram505_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_9_gram517_run0 := by decide +kernel

private theorem box36653_9_gram517_run : box36653_9_gram505_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_9_gram517_run0 :=
  box36653_9_gram517_run0_eq

private def box36653_9_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram517_run0 0 0 0 8 (123071375937892) false).map Grid.toRows)
private def box36653_9_gram517_left : Option (Grid 11) := box36653_9_gram517_leftRows.map Grid.ofRows
private theorem box36653_9_gram517_left_eq : splitChild? row36653Orientation.signs box36653_9_gram517_run0 0 0 0 8 (123071375937892) false = box36653_9_gram517_left := by decide +kernel

private def box36653_9_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram517_run0 0 0 0 8 (123071375937892) true).map Grid.toRows)
private def box36653_9_gram517_right : Option (Grid 11) := box36653_9_gram517_rightRows.map Grid.ofRows
private theorem box36653_9_gram517_right_eq : splitChild? row36653Orientation.signs box36653_9_gram517_run0 0 0 0 8 (123071375937892) true = box36653_9_gram517_right := by decide +kernel

private def box36653_9_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram517_left.bind (run row36653Orientation.signs 6 0x54a15310a185438031808150))).map Grid.toRows)
private def box36653_9_gram518_run0 : Option (Grid 11) := box36653_9_gram518_run0Rows.map Grid.ofRows
private theorem box36653_9_gram518_run0_eq : (box36653_9_gram517_left.bind (run row36653Orientation.signs 6 0x54a15310a185438031808150)) = box36653_9_gram518_run0 := by decide +kernel

private theorem box36653_9_gram518_run : box36653_9_gram517_left.bind (run row36653Orientation.signs 6 0x54a15310a185438031808150) = box36653_9_gram518_run0 :=
  box36653_9_gram518_run0_eq

private def box36653_9_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram518_run0 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram518_left : Option (Grid 11) := box36653_9_gram518_leftRows.map Grid.ofRows
private theorem box36653_9_gram518_left_eq : splitChild? row36653Orientation.signs box36653_9_gram518_run0 0 0 5 8 (-22478031068009) false = box36653_9_gram518_left := by decide +kernel

private def box36653_9_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram518_run0 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram518_right : Option (Grid 11) := box36653_9_gram518_rightRows.map Grid.ofRows
private theorem box36653_9_gram518_right_eq : splitChild? row36653Orientation.signs box36653_9_gram518_run0 0 0 5 8 (-22478031068009) true = box36653_9_gram518_right := by decide +kernel

private def box36653_9_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram518_left.bind (run row36653Orientation.signs 3 0x53a8a3844210))).map Grid.toRows)
private def box36653_9_gram519_run0 : Option (Grid 11) := box36653_9_gram519_run0Rows.map Grid.ofRows
private theorem box36653_9_gram519_run0_eq : (box36653_9_gram518_left.bind (run row36653Orientation.signs 3 0x53a8a3844210)) = box36653_9_gram519_run0 := by decide +kernel

private theorem box36653_9_gram519_run : box36653_9_gram518_left.bind (run row36653Orientation.signs 3 0x53a8a3844210) = box36653_9_gram519_run0 :=
  box36653_9_gram519_run0_eq

private def box36653_9_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram519_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram519_left : Option (Grid 11) := box36653_9_gram519_leftRows.map Grid.ofRows
private theorem box36653_9_gram519_left_eq : splitChild? row36653Orientation.signs box36653_9_gram519_run0 0 0 0 5 (185942216481569) false = box36653_9_gram519_left := by decide +kernel

private def box36653_9_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram519_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram519_right : Option (Grid 11) := box36653_9_gram519_rightRows.map Grid.ofRows
private theorem box36653_9_gram519_right_eq : splitChild? row36653Orientation.signs box36653_9_gram519_run0 0 0 0 5 (185942216481569) true = box36653_9_gram519_right := by decide +kernel

private def box36653_9_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram519_left.bind (run row36653Orientation.signs 8 0x3241432132404286645365828241423153a84286a3846453438032106582408153803180825081502150))).map Grid.toRows)
private def box36653_9_gram520_run0 : Option (Grid 11) := box36653_9_gram520_run0Rows.map Grid.ofRows
private theorem box36653_9_gram520_run0_eq : (box36653_9_gram519_left.bind (run row36653Orientation.signs 8 0x3241432132404286645365828241423153a84286a3846453438032106582408153803180825081502150)) = box36653_9_gram520_run0 := by decide +kernel

private def box36653_9_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram520_run0.bind (run row36653Orientation.signs 8 0x3241432132404286645365828241423153a84286a38464534380))).map Grid.toRows)
private def box36653_9_gram520_run8 : Option (Grid 11) := box36653_9_gram520_run8Rows.map Grid.ofRows
private theorem box36653_9_gram520_run8_eq : (box36653_9_gram520_run0.bind (run row36653Orientation.signs 8 0x3241432132404286645365828241423153a84286a38464534380)) = box36653_9_gram520_run8 := by decide +kernel

private def box36653_9_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram520_run8.bind (run row36653Orientation.signs 5 0x32414321324042866453))).map Grid.toRows)
private def box36653_9_gram520_run16 : Option (Grid 11) := box36653_9_gram520_run16Rows.map Grid.ofRows
private theorem box36653_9_gram520_run16_eq : (box36653_9_gram520_run8.bind (run row36653Orientation.signs 5 0x32414321324042866453)) = box36653_9_gram520_run16 := by decide +kernel

private theorem box36653_9_gram520_run : box36653_9_gram519_left.bind (run row36653Orientation.signs 21 0x3241432132404286645365828241423153a84286a3846453438032106582408153803180825081502150) = box36653_9_gram520_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x3241432132404286645365828241423153a84286a3846453438032106582408153803180825081502150 box36653_9_gram520_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x3241432132404286645365828241423153a84286a38464534380 box36653_9_gram520_run8_eq (box36653_9_gram520_run16_eq))

def box36653_9_gram520 : Tree 11 := .close 21 0x3241432132404286645365828241423153a84286a3846453438032106582408153803180825081502150
private theorem box36653_9_gram520_checked : box36653_9_gram520.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram519_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram520_run (by decide +kernel)

private def box36653_9_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram519_right.bind (run row36653Orientation.signs 8 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_9_gram521_run0 : Option (Grid 11) := box36653_9_gram521_run0Rows.map Grid.ofRows
private theorem box36653_9_gram521_run0_eq : (box36653_9_gram519_right.bind (run row36653Orientation.signs 8 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210a1856582408153803180825081502150)) = box36653_9_gram521_run0 := by decide +kernel

private def box36653_9_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram521_run0.bind (run row36653Orientation.signs 8 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210))).map Grid.toRows)
private def box36653_9_gram521_run8 : Option (Grid 11) := box36653_9_gram521_run8Rows.map Grid.ofRows
private theorem box36653_9_gram521_run8_eq : (box36653_9_gram521_run0.bind (run row36653Orientation.signs 8 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210)) = box36653_9_gram521_run8 := by decide +kernel

private def box36653_9_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram521_run8.bind (run row36653Orientation.signs 8 0x403242514051324143215486428664536582824132414286645365828241))).map Grid.toRows)
private def box36653_9_gram521_run16 : Option (Grid 11) := box36653_9_gram521_run16Rows.map Grid.ofRows
private theorem box36653_9_gram521_run16_eq : (box36653_9_gram521_run8.bind (run row36653Orientation.signs 8 0x403242514051324143215486428664536582824132414286645365828241)) = box36653_9_gram521_run16 := by decide +kernel

private def box36653_9_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram521_run16.bind (run row36653Orientation.signs 7 0x4032425140513241432154864286))).map Grid.toRows)
private def box36653_9_gram521_run24 : Option (Grid 11) := box36653_9_gram521_run24Rows.map Grid.ofRows
private theorem box36653_9_gram521_run24_eq : (box36653_9_gram521_run16.bind (run row36653Orientation.signs 7 0x4032425140513241432154864286)) = box36653_9_gram521_run24 := by decide +kernel

private theorem box36653_9_gram521_run : box36653_9_gram519_right.bind (run row36653Orientation.signs 31 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210a1856582408153803180825081502150) = box36653_9_gram521_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210a1856582408153803180825081502150 box36653_9_gram521_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210 box36653_9_gram521_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x403242514051324143215486428664536582824132414286645365828241 box36653_9_gram521_run16_eq (box36653_9_gram521_run24_eq)))

def box36653_9_gram521 : Tree 11 := .close 31 0x4032425140513241432154864286645365828241324142866453658282414286645354a142314380531042103210a1856582408153803180825081502150
private theorem box36653_9_gram521_checked : box36653_9_gram521.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram519_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram521_run (by decide +kernel)

def box36653_9_gram519 : Tree 11 := .split 3 0x53a8a3844210 0 5 (185942216481569) box36653_9_gram520 box36653_9_gram521
private theorem box36653_9_gram519_checked : box36653_9_gram519.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram518_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram519_run box36653_9_gram519_left_eq box36653_9_gram519_right_eq box36653_9_gram520_checked box36653_9_gram521_checked

private def box36653_9_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram518_right.bind (run row36653Orientation.signs 8 0x43203264426364324051423143803240421042866453658254a1405154a882a54385a1855380318082508150))).map Grid.toRows)
private def box36653_9_gram522_run0 : Option (Grid 11) := box36653_9_gram522_run0Rows.map Grid.ofRows
private theorem box36653_9_gram522_run0_eq : (box36653_9_gram518_right.bind (run row36653Orientation.signs 8 0x43203264426364324051423143803240421042866453658254a1405154a882a54385a1855380318082508150)) = box36653_9_gram522_run0 := by decide +kernel

private def box36653_9_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram522_run0.bind (run row36653Orientation.signs 8 0x43203264426364324051423143803240421042866453658254a14051))).map Grid.toRows)
private def box36653_9_gram522_run8 : Option (Grid 11) := box36653_9_gram522_run8Rows.map Grid.ofRows
private theorem box36653_9_gram522_run8_eq : (box36653_9_gram522_run0.bind (run row36653Orientation.signs 8 0x43203264426364324051423143803240421042866453658254a14051)) = box36653_9_gram522_run8 := by decide +kernel

private def box36653_9_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram522_run8.bind (run row36653Orientation.signs 6 0x432032644263643240514231))).map Grid.toRows)
private def box36653_9_gram522_run16 : Option (Grid 11) := box36653_9_gram522_run16Rows.map Grid.ofRows
private theorem box36653_9_gram522_run16_eq : (box36653_9_gram522_run8.bind (run row36653Orientation.signs 6 0x432032644263643240514231)) = box36653_9_gram522_run16 := by decide +kernel

private theorem box36653_9_gram522_run : box36653_9_gram518_right.bind (run row36653Orientation.signs 22 0x43203264426364324051423143803240421042866453658254a1405154a882a54385a1855380318082508150) = box36653_9_gram522_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x43203264426364324051423143803240421042866453658254a1405154a882a54385a1855380318082508150 box36653_9_gram522_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x43203264426364324051423143803240421042866453658254a14051 box36653_9_gram522_run8_eq (box36653_9_gram522_run16_eq))

def box36653_9_gram522 : Tree 11 := .close 22 0x43203264426364324051423143803240421042866453658254a1405154a882a54385a1855380318082508150
private theorem box36653_9_gram522_checked : box36653_9_gram522.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram518_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram522_run (by decide +kernel)

def box36653_9_gram518 : Tree 11 := .split 6 0x54a15310a185438031808150 5 8 (-22478031068009) box36653_9_gram519 box36653_9_gram522
private theorem box36653_9_gram518_checked : box36653_9_gram518.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram517_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram518_run box36653_9_gram518_left_eq box36653_9_gram518_right_eq box36653_9_gram519_checked box36653_9_gram522_checked

private def box36653_9_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram517_right.bind (run row36653Orientation.signs 8 0x405154104051541053203210608340833180))).map Grid.toRows)
private def box36653_9_gram523_run0 : Option (Grid 11) := box36653_9_gram523_run0Rows.map Grid.ofRows
private theorem box36653_9_gram523_run0_eq : (box36653_9_gram517_right.bind (run row36653Orientation.signs 8 0x405154104051541053203210608340833180)) = box36653_9_gram523_run0 := by decide +kernel

private def box36653_9_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram523_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_9_gram523_run8 : Option (Grid 11) := box36653_9_gram523_run8Rows.map Grid.ofRows
private theorem box36653_9_gram523_run8_eq : (box36653_9_gram523_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_9_gram523_run8 := by decide +kernel

private theorem box36653_9_gram523_run : box36653_9_gram517_right.bind (run row36653Orientation.signs 9 0x405154104051541053203210608340833180) = box36653_9_gram523_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x405154104051541053203210608340833180 box36653_9_gram523_run0_eq (box36653_9_gram523_run8_eq)

private def box36653_9_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram523_run8 0 0 5 8 (-22478031068009) false).map Grid.toRows)
private def box36653_9_gram523_left : Option (Grid 11) := box36653_9_gram523_leftRows.map Grid.ofRows
private theorem box36653_9_gram523_left_eq : splitChild? row36653Orientation.signs box36653_9_gram523_run8 0 0 5 8 (-22478031068009) false = box36653_9_gram523_left := by decide +kernel

private def box36653_9_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram523_run8 0 0 5 8 (-22478031068009) true).map Grid.toRows)
private def box36653_9_gram523_right : Option (Grid 11) := box36653_9_gram523_rightRows.map Grid.ofRows
private theorem box36653_9_gram523_right_eq : splitChild? row36653Orientation.signs box36653_9_gram523_run8 0 0 5 8 (-22478031068009) true = box36653_9_gram523_right := by decide +kernel

private def box36653_9_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram523_left.bind (run row36653Orientation.signs 3 0x53a8a3844380))).map Grid.toRows)
private def box36653_9_gram524_run0 : Option (Grid 11) := box36653_9_gram524_run0Rows.map Grid.ofRows
private theorem box36653_9_gram524_run0_eq : (box36653_9_gram523_left.bind (run row36653Orientation.signs 3 0x53a8a3844380)) = box36653_9_gram524_run0 := by decide +kernel

private theorem box36653_9_gram524_run : box36653_9_gram523_left.bind (run row36653Orientation.signs 3 0x53a8a3844380) = box36653_9_gram524_run0 :=
  box36653_9_gram524_run0_eq

private def box36653_9_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram524_run0 0 0 0 5 (185942216481569) false).map Grid.toRows)
private def box36653_9_gram524_left : Option (Grid 11) := box36653_9_gram524_leftRows.map Grid.ofRows
private theorem box36653_9_gram524_left_eq : splitChild? row36653Orientation.signs box36653_9_gram524_run0 0 0 0 5 (185942216481569) false = box36653_9_gram524_left := by decide +kernel

private def box36653_9_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram524_run0 0 0 0 5 (185942216481569) true).map Grid.toRows)
private def box36653_9_gram524_right : Option (Grid 11) := box36653_9_gram524_rightRows.map Grid.ofRows
private theorem box36653_9_gram524_right_eq : splitChild? row36653Orientation.signs box36653_9_gram524_run0 0 0 0 5 (185942216481569) true = box36653_9_gram524_right := by decide +kernel

private def box36653_9_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram524_left.bind (run row36653Orientation.signs 8 0x218682652165658461848164546364536153658282415431423153a842866184a3546431612031204210438561846453658253808250815021505410))).map Grid.toRows)
private def box36653_9_gram525_run0 : Option (Grid 11) := box36653_9_gram525_run0Rows.map Grid.ofRows
private theorem box36653_9_gram525_run0_eq : (box36653_9_gram524_left.bind (run row36653Orientation.signs 8 0x218682652165658461848164546364536153658282415431423153a842866184a3546431612031204210438561846453658253808250815021505410)) = box36653_9_gram525_run0 := by decide +kernel

private def box36653_9_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram525_run0.bind (run row36653Orientation.signs 8 0x218682652165658461848164546364536153658282415431423153a842866184a35464316120312042104385))).map Grid.toRows)
private def box36653_9_gram525_run8 : Option (Grid 11) := box36653_9_gram525_run8Rows.map Grid.ofRows
private theorem box36653_9_gram525_run8_eq : (box36653_9_gram525_run0.bind (run row36653Orientation.signs 8 0x218682652165658461848164546364536153658282415431423153a842866184a35464316120312042104385)) = box36653_9_gram525_run8 := by decide +kernel

private def box36653_9_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram525_run8.bind (run row36653Orientation.signs 8 0x218682652165658461848164546364536153658282415431423153a8))).map Grid.toRows)
private def box36653_9_gram525_run16 : Option (Grid 11) := box36653_9_gram525_run16Rows.map Grid.ofRows
private theorem box36653_9_gram525_run16_eq : (box36653_9_gram525_run8.bind (run row36653Orientation.signs 8 0x218682652165658461848164546364536153658282415431423153a8)) = box36653_9_gram525_run16 := by decide +kernel

private def box36653_9_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram525_run16.bind (run row36653Orientation.signs 6 0x218682652165658461848164))).map Grid.toRows)
private def box36653_9_gram525_run24 : Option (Grid 11) := box36653_9_gram525_run24Rows.map Grid.ofRows
private theorem box36653_9_gram525_run24_eq : (box36653_9_gram525_run16.bind (run row36653Orientation.signs 6 0x218682652165658461848164)) = box36653_9_gram525_run24 := by decide +kernel

private theorem box36653_9_gram525_run : box36653_9_gram524_left.bind (run row36653Orientation.signs 30 0x218682652165658461848164546364536153658282415431423153a842866184a3546431612031204210438561846453658253808250815021505410) = box36653_9_gram525_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x218682652165658461848164546364536153658282415431423153a842866184a3546431612031204210438561846453658253808250815021505410 box36653_9_gram525_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x218682652165658461848164546364536153658282415431423153a842866184a35464316120312042104385 box36653_9_gram525_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x218682652165658461848164546364536153658282415431423153a8 box36653_9_gram525_run16_eq (box36653_9_gram525_run24_eq)))

def box36653_9_gram525 : Tree 11 := .close 30 0x218682652165658461848164546364536153658282415431423153a842866184a3546431612031204210438561846453658253808250815021505410
private theorem box36653_9_gram525_checked : box36653_9_gram525.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram524_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram525_run (by decide +kernel)

private def box36653_9_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram524_right.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a354645365434051438081508130612031205410421053a8a354658240515380825021505410))).map Grid.toRows)
private def box36653_9_gram526_run0 : Option (Grid 11) := box36653_9_gram526_run0Rows.map Grid.ofRows
private theorem box36653_9_gram526_run0_eq : (box36653_9_gram524_right.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a354645365434051438081508130612031205410421053a8a354658240515380825021505410)) = box36653_9_gram526_run0 := by decide +kernel

private def box36653_9_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run0.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a3546453654340514380815081306120312054104210))).map Grid.toRows)
private def box36653_9_gram526_run8 : Option (Grid 11) := box36653_9_gram526_run8Rows.map Grid.ofRows
private theorem box36653_9_gram526_run8_eq : (box36653_9_gram526_run0.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a3546453654340514380815081306120312054104210)) = box36653_9_gram526_run8 := by decide +kernel

private def box36653_9_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run8.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a35464536543))).map Grid.toRows)
private def box36653_9_gram526_run16 : Option (Grid 11) := box36653_9_gram526_run16Rows.map Grid.ofRows
private theorem box36653_9_gram526_run16_eq : (box36653_9_gram526_run8.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a35464536543)) = box36653_9_gram526_run16 := by decide +kernel

private def box36653_9_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run16.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a35465436052))).map Grid.toRows)
private def box36653_9_gram526_run24 : Option (Grid 11) := box36653_9_gram526_run24Rows.map Grid.ofRows
private theorem box36653_9_gram526_run24_eq : (box36653_9_gram526_run16.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a35465436052)) = box36653_9_gram526_run24 := by decide +kernel

private def box36653_9_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run24.bind (run row36653Orientation.signs 8 0x4321316032403120428643856184605232614051643154313260823065205320312065104385613260323261532061203120618460523261643154314380))).map Grid.toRows)
private def box36653_9_gram526_run32 : Option (Grid 11) := box36653_9_gram526_run32Rows.map Grid.ofRows
private theorem box36653_9_gram526_run32_eq : (box36653_9_gram526_run24.bind (run row36653Orientation.signs 8 0x4321316032403120428643856184605232614051643154313260823065205320312065104385613260323261532061203120618460523261643154314380)) = box36653_9_gram526_run32 := by decide +kernel

private def box36653_9_gram526_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run32.bind (run row36653Orientation.signs 8 0x43213160324031204286438561846052326140516431543132608230652053203120651043856132603232615320))).map Grid.toRows)
private def box36653_9_gram526_run40 : Option (Grid 11) := box36653_9_gram526_run40Rows.map Grid.ofRows
private theorem box36653_9_gram526_run40_eq : (box36653_9_gram526_run32.bind (run row36653Orientation.signs 8 0x43213160324031204286438561846052326140516431543132608230652053203120651043856132603232615320)) = box36653_9_gram526_run40 := by decide +kernel

private def box36653_9_gram526_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run40.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520))).map Grid.toRows)
private def box36653_9_gram526_run48 : Option (Grid 11) := box36653_9_gram526_run48Rows.map Grid.ofRows
private theorem box36653_9_gram526_run48_eq : (box36653_9_gram526_run40.bind (run row36653Orientation.signs 8 0x432131603240312042864385618460523261405164315431326082306520)) = box36653_9_gram526_run48 := by decide +kernel

private def box36653_9_gram526_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram526_run48.bind (run row36653Orientation.signs 7 0x4321316032403120428643856184))).map Grid.toRows)
private def box36653_9_gram526_run56 : Option (Grid 11) := box36653_9_gram526_run56Rows.map Grid.ofRows
private theorem box36653_9_gram526_run56_eq : (box36653_9_gram526_run48.bind (run row36653Orientation.signs 7 0x4321316032403120428643856184)) = box36653_9_gram526_run56 := by decide +kernel

private theorem box36653_9_gram526_run : box36653_9_gram524_right.bind (run row36653Orientation.signs 63 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a354645365434051438081508130612031205410421053a8a354658240515380825021505410) = box36653_9_gram526_run56 :=
  run_from_eq row36653Orientation.signs 8 55 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a354645365434051438081508130612031205410421053a8a354658240515380825021505410 box36653_9_gram526_run0_eq (run_from_eq row36653Orientation.signs 8 47 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a3546453654340514380815081306120312054104210 box36653_9_gram526_run8_eq (run_from_eq row36653Orientation.signs 8 39 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a35464536543 box36653_9_gram526_run16_eq (run_from_eq row36653Orientation.signs 8 31 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a35465436052 box36653_9_gram526_run24_eq (run_from_eq row36653Orientation.signs 8 23 0x4321316032403120428643856184605232614051643154313260823065205320312065104385613260323261532061203120618460523261643154314380 box36653_9_gram526_run32_eq (run_from_eq row36653Orientation.signs 8 15 0x43213160324031204286438561846052326140516431543132608230652053203120651043856132603232615320 box36653_9_gram526_run40_eq (run_from_eq row36653Orientation.signs 8 7 0x432131603240312042864385618460523261405164315431326082306520 box36653_9_gram526_run48_eq (box36653_9_gram526_run56_eq)))))))

def box36653_9_gram526 : Tree 11 := .close 63 0x432131603240312042864385618460523261405164315431326082306520532031206510438561326032326153206120312061846052326164315431438032606520612053a86184a3546543605240516431541053a86184a354645365434051438081508130612031205410421053a8a354658240515380825021505410
private theorem box36653_9_gram526_checked : box36653_9_gram526.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram524_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram526_run (by decide +kernel)

def box36653_9_gram524 : Tree 11 := .split 3 0x53a8a3844380 0 5 (185942216481569) box36653_9_gram525 box36653_9_gram526
private theorem box36653_9_gram524_checked : box36653_9_gram524.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram523_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram524_run box36653_9_gram524_left_eq box36653_9_gram524_right_eq box36653_9_gram525_checked box36653_9_gram526_checked

private def box36653_9_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram523_right.bind (run row36653Orientation.signs 8 0x504154606520604340515041541054a843854051538043805410))).map Grid.toRows)
private def box36653_9_gram527_run0 : Option (Grid 11) := box36653_9_gram527_run0Rows.map Grid.ofRows
private theorem box36653_9_gram527_run0_eq : (box36653_9_gram523_right.bind (run row36653Orientation.signs 8 0x504154606520604340515041541054a843854051538043805410)) = box36653_9_gram527_run0 := by decide +kernel

private def box36653_9_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram527_run0.bind (run row36653Orientation.signs 5 0x50415460652060434051))).map Grid.toRows)
private def box36653_9_gram527_run8 : Option (Grid 11) := box36653_9_gram527_run8Rows.map Grid.ofRows
private theorem box36653_9_gram527_run8_eq : (box36653_9_gram527_run0.bind (run row36653Orientation.signs 5 0x50415460652060434051)) = box36653_9_gram527_run8 := by decide +kernel

private theorem box36653_9_gram527_run : box36653_9_gram523_right.bind (run row36653Orientation.signs 13 0x504154606520604340515041541054a843854051538043805410) = box36653_9_gram527_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x504154606520604340515041541054a843854051538043805410 box36653_9_gram527_run0_eq (box36653_9_gram527_run8_eq)

def box36653_9_gram527 : Tree 11 := .close 13 0x504154606520604340515041541054a843854051538043805410
private theorem box36653_9_gram527_checked : box36653_9_gram527.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram523_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram527_run (by decide +kernel)

def box36653_9_gram523 : Tree 11 := .split 9 0x405154104051541053203210608340833180 5 8 (-22478031068009) box36653_9_gram524 box36653_9_gram527
private theorem box36653_9_gram523_checked : box36653_9_gram523.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram517_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram523_run box36653_9_gram523_left_eq box36653_9_gram523_right_eq box36653_9_gram524_checked box36653_9_gram527_checked

def box36653_9_gram517 : Tree 11 := .split 1 0x2150 0 8 (123071375937892) box36653_9_gram518 box36653_9_gram523
private theorem box36653_9_gram517_checked : box36653_9_gram517.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram505_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram517_run box36653_9_gram517_left_eq box36653_9_gram517_right_eq box36653_9_gram518_checked box36653_9_gram523_checked

def box36653_9_gram505 : Tree 11 := .split 0 0x0 0 5 (173368048372834) box36653_9_gram506 box36653_9_gram517
theorem box36653_9_gram505_checked : box36653_9_gram505.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram461_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram505_run box36653_9_gram505_left_eq box36653_9_gram505_right_eq box36653_9_gram506_checked box36653_9_gram517_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
