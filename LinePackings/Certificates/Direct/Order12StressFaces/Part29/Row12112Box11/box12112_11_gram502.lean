module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_11_gram502_run : box12112_11_gram501_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram501_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram501_left

private def box12112_11_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram501_left 0 0 3 6 (61910807446432) false).map Grid.toRows)
private def box12112_11_gram502_left : Option (Grid 12) := box12112_11_gram502_leftRows.map Grid.ofRows
private theorem box12112_11_gram502_left_eq : splitChild? row12112Orientation.signs box12112_11_gram501_left 0 0 3 6 (61910807446432) false = box12112_11_gram502_left := by decide +kernel

private def box12112_11_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram501_left 0 0 3 6 (61910807446432) true).map Grid.toRows)
private def box12112_11_gram502_right : Option (Grid 12) := box12112_11_gram502_rightRows.map Grid.ofRows
private theorem box12112_11_gram502_right_eq : splitChild? row12112Orientation.signs box12112_11_gram501_left 0 0 3 6 (61910807446432) true = box12112_11_gram502_right := by decide +kernel

private def box12112_11_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram502_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_11_gram503_run0 : Option (Grid 12) := box12112_11_gram503_run0Rows.map Grid.ofRows
private theorem box12112_11_gram503_run0_eq : (box12112_11_gram502_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_11_gram503_run0 := by decide +kernel

private theorem box12112_11_gram503_run : box12112_11_gram502_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_11_gram503_run0 :=
  box12112_11_gram503_run0_eq

private def box12112_11_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram503_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram503_left : Option (Grid 12) := box12112_11_gram503_leftRows.map Grid.ofRows
private theorem box12112_11_gram503_left_eq : splitChild? row12112Orientation.signs box12112_11_gram503_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram503_left := by decide +kernel

private def box12112_11_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram503_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram503_right : Option (Grid 12) := box12112_11_gram503_rightRows.map Grid.ofRows
private theorem box12112_11_gram503_right_eq : splitChild? row12112Orientation.signs box12112_11_gram503_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram503_right := by decide +kernel

private theorem box12112_11_gram504_run : box12112_11_gram503_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram503_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram503_left

private def box12112_11_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram503_left 0 0 2 3 (52384946961064) false).map Grid.toRows)
private def box12112_11_gram504_left : Option (Grid 12) := box12112_11_gram504_leftRows.map Grid.ofRows
private theorem box12112_11_gram504_left_eq : splitChild? row12112Orientation.signs box12112_11_gram503_left 0 0 2 3 (52384946961064) false = box12112_11_gram504_left := by decide +kernel

private def box12112_11_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram503_left 0 0 2 3 (52384946961064) true).map Grid.toRows)
private def box12112_11_gram504_right : Option (Grid 12) := box12112_11_gram504_rightRows.map Grid.ofRows
private theorem box12112_11_gram504_right_eq : splitChild? row12112Orientation.signs box12112_11_gram503_left 0 0 2 3 (52384946961064) true = box12112_11_gram504_right := by decide +kernel

private def box12112_11_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram504_left.bind (run row12112Orientation.signs 7 0x63b7768363828632826386526532))).map Grid.toRows)
private def box12112_11_gram505_run0 : Option (Grid 12) := box12112_11_gram505_run0Rows.map Grid.ofRows
private theorem box12112_11_gram505_run0_eq : (box12112_11_gram504_left.bind (run row12112Orientation.signs 7 0x63b7768363828632826386526532)) = box12112_11_gram505_run0 := by decide +kernel

private theorem box12112_11_gram505_run : box12112_11_gram504_left.bind (run row12112Orientation.signs 7 0x63b7768363828632826386526532) = box12112_11_gram505_run0 :=
  box12112_11_gram505_run0_eq

def box12112_11_gram505 : Tree 12 := .close 7 0x63b7768363828632826386526532
private theorem box12112_11_gram505_checked : box12112_11_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram504_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram505_run (by decide +kernel)

private def box12112_11_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram504_right.bind (run row12112Orientation.signs 3 0x516261322130))).map Grid.toRows)
private def box12112_11_gram506_run0 : Option (Grid 12) := box12112_11_gram506_run0Rows.map Grid.ofRows
private theorem box12112_11_gram506_run0_eq : (box12112_11_gram504_right.bind (run row12112Orientation.signs 3 0x516261322130)) = box12112_11_gram506_run0 := by decide +kernel

private theorem box12112_11_gram506_run : box12112_11_gram504_right.bind (run row12112Orientation.signs 3 0x516261322130) = box12112_11_gram506_run0 :=
  box12112_11_gram506_run0_eq

private def box12112_11_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram506_run0 0 0 3 6 (37895192257486) false).map Grid.toRows)
private def box12112_11_gram506_left : Option (Grid 12) := box12112_11_gram506_leftRows.map Grid.ofRows
private theorem box12112_11_gram506_left_eq : splitChild? row12112Orientation.signs box12112_11_gram506_run0 0 0 3 6 (37895192257486) false = box12112_11_gram506_left := by decide +kernel

private def box12112_11_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram506_run0 0 0 3 6 (37895192257486) true).map Grid.toRows)
private def box12112_11_gram506_right : Option (Grid 12) := box12112_11_gram506_rightRows.map Grid.ofRows
private theorem box12112_11_gram506_right_eq : splitChild? row12112Orientation.signs box12112_11_gram506_run0 0 0 3 6 (37895192257486) true = box12112_11_gram506_right := by decide +kernel

private theorem box12112_11_gram507_run : box12112_11_gram506_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram506_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram506_left

private def box12112_11_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram506_left 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram507_left : Option (Grid 12) := box12112_11_gram507_leftRows.map Grid.ofRows
private theorem box12112_11_gram507_left_eq : splitChild? row12112Orientation.signs box12112_11_gram506_left 0 0 2 8 (-89453929917239) false = box12112_11_gram507_left := by decide +kernel

private def box12112_11_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram506_left 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram507_right : Option (Grid 12) := box12112_11_gram507_rightRows.map Grid.ofRows
private theorem box12112_11_gram507_right_eq : splitChild? row12112Orientation.signs box12112_11_gram506_left 0 0 2 8 (-89453929917239) true = box12112_11_gram507_right := by decide +kernel

private theorem box12112_11_gram508_run : box12112_11_gram507_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram507_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram507_left

private def box12112_11_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram507_left 0 0 2 3 (68815626081838) false).map Grid.toRows)
private def box12112_11_gram508_left : Option (Grid 12) := box12112_11_gram508_leftRows.map Grid.ofRows
private theorem box12112_11_gram508_left_eq : splitChild? row12112Orientation.signs box12112_11_gram507_left 0 0 2 3 (68815626081838) false = box12112_11_gram508_left := by decide +kernel

private def box12112_11_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram507_left 0 0 2 3 (68815626081838) true).map Grid.toRows)
private def box12112_11_gram508_right : Option (Grid 12) := box12112_11_gram508_rightRows.map Grid.ofRows
private theorem box12112_11_gram508_right_eq : splitChild? row12112Orientation.signs box12112_11_gram507_left 0 0 2 3 (68815626081838) true = box12112_11_gram508_right := by decide +kernel

private def box12112_11_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram508_left.bind (run row12112Orientation.signs 22 0xb273b263b321b387b1a5b863b563b263b372653251325386b27676837283726386327683b162865265322130))).map Grid.toRows)
private def box12112_11_gram509_run0 : Option (Grid 12) := box12112_11_gram509_run0Rows.map Grid.ofRows
private theorem box12112_11_gram509_run0_eq : (box12112_11_gram508_left.bind (run row12112Orientation.signs 22 0xb273b263b321b387b1a5b863b563b263b372653251325386b27676837283726386327683b162865265322130)) = box12112_11_gram509_run0 := by decide +kernel

private theorem box12112_11_gram509_run : box12112_11_gram508_left.bind (run row12112Orientation.signs 22 0xb273b263b321b387b1a5b863b563b263b372653251325386b27676837283726386327683b162865265322130) = box12112_11_gram509_run0 :=
  box12112_11_gram509_run0_eq

def box12112_11_gram509 : Tree 12 := .close 22 0xb273b263b321b387b1a5b863b563b263b372653251325386b27676837283726386327683b162865265322130
private theorem box12112_11_gram509_checked : box12112_11_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram508_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram509_run (by decide +kernel)

private def box12112_11_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram508_right.bind (run row12112Orientation.signs 12 0x927172859183936292717283b16286528132613251322130))).map Grid.toRows)
private def box12112_11_gram510_run0 : Option (Grid 12) := box12112_11_gram510_run0Rows.map Grid.ofRows
private theorem box12112_11_gram510_run0_eq : (box12112_11_gram508_right.bind (run row12112Orientation.signs 12 0x927172859183936292717283b16286528132613251322130)) = box12112_11_gram510_run0 := by decide +kernel

private theorem box12112_11_gram510_run : box12112_11_gram508_right.bind (run row12112Orientation.signs 12 0x927172859183936292717283b16286528132613251322130) = box12112_11_gram510_run0 :=
  box12112_11_gram510_run0_eq

private def box12112_11_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram510_run0 0 0 3 6 (25887384663013) false).map Grid.toRows)
private def box12112_11_gram510_left : Option (Grid 12) := box12112_11_gram510_leftRows.map Grid.ofRows
private theorem box12112_11_gram510_left_eq : splitChild? row12112Orientation.signs box12112_11_gram510_run0 0 0 3 6 (25887384663013) false = box12112_11_gram510_left := by decide +kernel

private def box12112_11_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram510_run0 0 0 3 6 (25887384663013) true).map Grid.toRows)
private def box12112_11_gram510_right : Option (Grid 12) := box12112_11_gram510_rightRows.map Grid.ofRows
private theorem box12112_11_gram510_right_eq : splitChild? row12112Orientation.signs box12112_11_gram510_run0 0 0 3 6 (25887384663013) true = box12112_11_gram510_right := by decide +kernel

private def box12112_11_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram510_left.bind (run row12112Orientation.signs 32 0xb263726376b3b372b263b372b263b372b263b372b263b372863286738173b263b37276327132728372637683869090719183706393627683b263906265326032))).map Grid.toRows)
private def box12112_11_gram511_run0 : Option (Grid 12) := box12112_11_gram511_run0Rows.map Grid.ofRows
private theorem box12112_11_gram511_run0_eq : (box12112_11_gram510_left.bind (run row12112Orientation.signs 32 0xb263726376b3b372b263b372b263b372b263b372b263b372863286738173b263b37276327132728372637683869090719183706393627683b263906265326032)) = box12112_11_gram511_run0 := by decide +kernel

private theorem box12112_11_gram511_run : box12112_11_gram510_left.bind (run row12112Orientation.signs 32 0xb263726376b3b372b263b372b263b372b263b372b263b372863286738173b263b37276327132728372637683869090719183706393627683b263906265326032) = box12112_11_gram511_run0 :=
  box12112_11_gram511_run0_eq

private def box12112_11_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram511_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram511_left : Option (Grid 12) := box12112_11_gram511_leftRows.map Grid.ofRows
private theorem box12112_11_gram511_left_eq : splitChild? row12112Orientation.signs box12112_11_gram511_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram511_left := by decide +kernel

private def box12112_11_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram511_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram511_right : Option (Grid 12) := box12112_11_gram511_rightRows.map Grid.ofRows
private theorem box12112_11_gram511_right_eq : splitChild? row12112Orientation.signs box12112_11_gram511_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram511_right := by decide +kernel

private def box12112_11_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram511_left.bind (run row12112Orientation.signs 18 0x72b1b2712130321021b7b1a5a19472837183b563b2636582538291825182b372b1328132))).map Grid.toRows)
private def box12112_11_gram512_run0 : Option (Grid 12) := box12112_11_gram512_run0Rows.map Grid.ofRows
private theorem box12112_11_gram512_run0_eq : (box12112_11_gram511_left.bind (run row12112Orientation.signs 18 0x72b1b2712130321021b7b1a5a19472837183b563b2636582538291825182b372b1328132)) = box12112_11_gram512_run0 := by decide +kernel

private theorem box12112_11_gram512_run : box12112_11_gram511_left.bind (run row12112Orientation.signs 18 0x72b1b2712130321021b7b1a5a19472837183b563b2636582538291825182b372b1328132) = box12112_11_gram512_run0 :=
  box12112_11_gram512_run0_eq

def box12112_11_gram512 : Tree 12 := .close 18 0x72b1b2712130321021b7b1a5a19472837183b563b2636582538291825182b372b1328132
private theorem box12112_11_gram512_checked : box12112_11_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram511_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram512_run (by decide +kernel)

private def box12112_11_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram511_right.bind (run row12112Orientation.signs 7 0x21b7b1a5a194b563918251828132))).map Grid.toRows)
private def box12112_11_gram513_run0 : Option (Grid 12) := box12112_11_gram513_run0Rows.map Grid.ofRows
private theorem box12112_11_gram513_run0_eq : (box12112_11_gram511_right.bind (run row12112Orientation.signs 7 0x21b7b1a5a194b563918251828132)) = box12112_11_gram513_run0 := by decide +kernel

private theorem box12112_11_gram513_run : box12112_11_gram511_right.bind (run row12112Orientation.signs 7 0x21b7b1a5a194b563918251828132) = box12112_11_gram513_run0 :=
  box12112_11_gram513_run0_eq

def box12112_11_gram513 : Tree 12 := .close 7 0x21b7b1a5a194b563918251828132
private theorem box12112_11_gram513_checked : box12112_11_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram513_run (by decide +kernel)

def box12112_11_gram511 : Tree 12 := .split 32 0xb263726376b3b372b263b372b263b372b263b372b263b372863286738173b263b37276327132728372637683869090719183706393627683b263906265326032 2 8 (-101108986783526) box12112_11_gram512 box12112_11_gram513
private theorem box12112_11_gram511_checked : box12112_11_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram511_run box12112_11_gram511_left_eq box12112_11_gram511_right_eq box12112_11_gram512_checked box12112_11_gram513_checked

private def box12112_11_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram510_right.bind (run row12112Orientation.signs 10 0x7263768386909071706376839162906261326032))).map Grid.toRows)
private def box12112_11_gram514_run0 : Option (Grid 12) := box12112_11_gram514_run0Rows.map Grid.ofRows
private theorem box12112_11_gram514_run0_eq : (box12112_11_gram510_right.bind (run row12112Orientation.signs 10 0x7263768386909071706376839162906261326032)) = box12112_11_gram514_run0 := by decide +kernel

private theorem box12112_11_gram514_run : box12112_11_gram510_right.bind (run row12112Orientation.signs 10 0x7263768386909071706376839162906261326032) = box12112_11_gram514_run0 :=
  box12112_11_gram514_run0_eq

private def box12112_11_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram514_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram514_left : Option (Grid 12) := box12112_11_gram514_leftRows.map Grid.ofRows
private theorem box12112_11_gram514_left_eq : splitChild? row12112Orientation.signs box12112_11_gram514_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram514_left := by decide +kernel

private def box12112_11_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram514_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram514_right : Option (Grid 12) := box12112_11_gram514_rightRows.map Grid.ofRows
private theorem box12112_11_gram514_right_eq : splitChild? row12112Orientation.signs box12112_11_gram514_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram514_right := by decide +kernel

private def box12112_11_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram514_left.bind (run row12112Orientation.signs 27 0xb196b986b1a586b3b983b873b863b563b3729362b321b1a5a194b563b26391825182b372b17265328132b27676837283816353828632))).map Grid.toRows)
private def box12112_11_gram515_run0 : Option (Grid 12) := box12112_11_gram515_run0Rows.map Grid.ofRows
private theorem box12112_11_gram515_run0_eq : (box12112_11_gram514_left.bind (run row12112Orientation.signs 27 0xb196b986b1a586b3b983b873b863b563b3729362b321b1a5a194b563b26391825182b372b17265328132b27676837283816353828632)) = box12112_11_gram515_run0 := by decide +kernel

private theorem box12112_11_gram515_run : box12112_11_gram514_left.bind (run row12112Orientation.signs 27 0xb196b986b1a586b3b983b873b863b563b3729362b321b1a5a194b563b26391825182b372b17265328132b27676837283816353828632) = box12112_11_gram515_run0 :=
  box12112_11_gram515_run0_eq

def box12112_11_gram515 : Tree 12 := .close 27 0xb196b986b1a586b3b983b873b863b563b3729362b321b1a5a194b563b26391825182b372b17265328132b27676837283816353828632
private theorem box12112_11_gram515_checked : box12112_11_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram514_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram515_run (by decide +kernel)

private def box12112_11_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram514_right.bind (run row12112Orientation.signs 6 0x819484616480806386328132))).map Grid.toRows)
private def box12112_11_gram516_run0 : Option (Grid 12) := box12112_11_gram516_run0Rows.map Grid.ofRows
private theorem box12112_11_gram516_run0_eq : (box12112_11_gram514_right.bind (run row12112Orientation.signs 6 0x819484616480806386328132)) = box12112_11_gram516_run0 := by decide +kernel

private theorem box12112_11_gram516_run : box12112_11_gram514_right.bind (run row12112Orientation.signs 6 0x819484616480806386328132) = box12112_11_gram516_run0 :=
  box12112_11_gram516_run0_eq

def box12112_11_gram516 : Tree 12 := .close 6 0x819484616480806386328132
private theorem box12112_11_gram516_checked : box12112_11_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram516_run (by decide +kernel)

def box12112_11_gram514 : Tree 12 := .split 10 0x7263768386909071706376839162906261326032 2 8 (-101108986783526) box12112_11_gram515 box12112_11_gram516
private theorem box12112_11_gram514_checked : box12112_11_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram514_run box12112_11_gram514_left_eq box12112_11_gram514_right_eq box12112_11_gram515_checked box12112_11_gram516_checked

def box12112_11_gram510 : Tree 12 := .split 12 0x927172859183936292717283b16286528132613251322130 3 6 (25887384663013) box12112_11_gram511 box12112_11_gram514
private theorem box12112_11_gram510_checked : box12112_11_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram508_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram510_run box12112_11_gram510_left_eq box12112_11_gram510_right_eq box12112_11_gram511_checked box12112_11_gram514_checked

def box12112_11_gram508 : Tree 12 := .split 0 0x0 2 3 (68815626081838) box12112_11_gram509 box12112_11_gram510
private theorem box12112_11_gram508_checked : box12112_11_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram507_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram508_run box12112_11_gram508_left_eq box12112_11_gram508_right_eq box12112_11_gram509_checked box12112_11_gram510_checked

private def box12112_11_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram507_right.bind (run row12112Orientation.signs 25 0x6194918484616480846561838163806365829182618260828632653281322130549695865386328682638063863260328652))).map Grid.toRows)
private def box12112_11_gram517_run0 : Option (Grid 12) := box12112_11_gram517_run0Rows.map Grid.ofRows
private theorem box12112_11_gram517_run0_eq : (box12112_11_gram507_right.bind (run row12112Orientation.signs 25 0x6194918484616480846561838163806365829182618260828632653281322130549695865386328682638063863260328652)) = box12112_11_gram517_run0 := by decide +kernel

private theorem box12112_11_gram517_run : box12112_11_gram507_right.bind (run row12112Orientation.signs 25 0x6194918484616480846561838163806365829182618260828632653281322130549695865386328682638063863260328652) = box12112_11_gram517_run0 :=
  box12112_11_gram517_run0_eq

def box12112_11_gram517 : Tree 12 := .close 25 0x6194918484616480846561838163806365829182618260828632653281322130549695865386328682638063863260328652
private theorem box12112_11_gram517_checked : box12112_11_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram507_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram517_run (by decide +kernel)

def box12112_11_gram507 : Tree 12 := .split 0 0x0 2 8 (-89453929917239) box12112_11_gram508 box12112_11_gram517
private theorem box12112_11_gram507_checked : box12112_11_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram507_run box12112_11_gram507_left_eq box12112_11_gram507_right_eq box12112_11_gram508_checked box12112_11_gram517_checked

private def box12112_11_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram506_right.bind (run row12112Orientation.signs 4 0x7563726376836532))).map Grid.toRows)
private def box12112_11_gram518_run0 : Option (Grid 12) := box12112_11_gram518_run0Rows.map Grid.ofRows
private theorem box12112_11_gram518_run0_eq : (box12112_11_gram506_right.bind (run row12112Orientation.signs 4 0x7563726376836532)) = box12112_11_gram518_run0 := by decide +kernel

private theorem box12112_11_gram518_run : box12112_11_gram506_right.bind (run row12112Orientation.signs 4 0x7563726376836532) = box12112_11_gram518_run0 :=
  box12112_11_gram518_run0_eq

private def box12112_11_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram518_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram518_left : Option (Grid 12) := box12112_11_gram518_leftRows.map Grid.ofRows
private theorem box12112_11_gram518_left_eq : splitChild? row12112Orientation.signs box12112_11_gram518_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram518_left := by decide +kernel

private def box12112_11_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram518_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram518_right : Option (Grid 12) := box12112_11_gram518_rightRows.map Grid.ofRows
private theorem box12112_11_gram518_right_eq : splitChild? row12112Orientation.signs box12112_11_gram518_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram518_right := by decide +kernel

private def box12112_11_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram518_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_11_gram519_run0 : Option (Grid 12) := box12112_11_gram519_run0Rows.map Grid.ofRows
private theorem box12112_11_gram519_run0_eq : (box12112_11_gram518_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_11_gram519_run0 := by decide +kernel

private theorem box12112_11_gram519_run : box12112_11_gram518_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_11_gram519_run0 :=
  box12112_11_gram519_run0_eq

private def box12112_11_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram519_run0 0 0 2 3 (68815626081838) false).map Grid.toRows)
private def box12112_11_gram519_left : Option (Grid 12) := box12112_11_gram519_leftRows.map Grid.ofRows
private theorem box12112_11_gram519_left_eq : splitChild? row12112Orientation.signs box12112_11_gram519_run0 0 0 2 3 (68815626081838) false = box12112_11_gram519_left := by decide +kernel

private def box12112_11_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram519_run0 0 0 2 3 (68815626081838) true).map Grid.toRows)
private def box12112_11_gram519_right : Option (Grid 12) := box12112_11_gram519_rightRows.map Grid.ofRows
private theorem box12112_11_gram519_right_eq : splitChild? row12112Orientation.signs box12112_11_gram519_run0 0 0 2 3 (68815626081838) true = box12112_11_gram519_right := by decide +kernel

private def box12112_11_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram519_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a194b563b2635182b3729162813271326132513292717283b263726391638163638253829362b16286526532613292712130))).map Grid.toRows)
private def box12112_11_gram520_run0 : Option (Grid 12) := box12112_11_gram520_run0Rows.map Grid.ofRows
private theorem box12112_11_gram520_run0_eq : (box12112_11_gram519_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a194b563b2635182b3729162813271326132513292717283b263726391638163638253829362b16286526532613292712130)) = box12112_11_gram520_run0 := by decide +kernel

private theorem box12112_11_gram520_run : box12112_11_gram519_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a194b563b2635182b3729162813271326132513292717283b263726391638163638253829362b16286526532613292712130) = box12112_11_gram520_run0 :=
  box12112_11_gram520_run0_eq

def box12112_11_gram520 : Tree 12 := .close 27 0x21b7b1a5a194b563b2635182b3729162813271326132513292717283b263726391638163638253829362b16286526532613292712130
private theorem box12112_11_gram520_checked : box12112_11_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram519_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram520_run (by decide +kernel)

private def box12112_11_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram519_right.bind (run row12112Orientation.signs 8 0x91639362b16286526132513292712130))).map Grid.toRows)
private def box12112_11_gram521_run0 : Option (Grid 12) := box12112_11_gram521_run0Rows.map Grid.ofRows
private theorem box12112_11_gram521_run0_eq : (box12112_11_gram519_right.bind (run row12112Orientation.signs 8 0x91639362b16286526132513292712130)) = box12112_11_gram521_run0 := by decide +kernel

private theorem box12112_11_gram521_run : box12112_11_gram519_right.bind (run row12112Orientation.signs 8 0x91639362b16286526132513292712130) = box12112_11_gram521_run0 :=
  box12112_11_gram521_run0_eq

private def box12112_11_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram521_run0 0 0 3 6 (49902999851959) false).map Grid.toRows)
private def box12112_11_gram521_left : Option (Grid 12) := box12112_11_gram521_leftRows.map Grid.ofRows
private theorem box12112_11_gram521_left_eq : splitChild? row12112Orientation.signs box12112_11_gram521_run0 0 0 3 6 (49902999851959) false = box12112_11_gram521_left := by decide +kernel

private def box12112_11_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram521_run0 0 0 3 6 (49902999851959) true).map Grid.toRows)
private def box12112_11_gram521_right : Option (Grid 12) := box12112_11_gram521_rightRows.map Grid.ofRows
private theorem box12112_11_gram521_right_eq : splitChild? row12112Orientation.signs box12112_11_gram521_run0 0 0 3 6 (49902999851959) true = box12112_11_gram521_right := by decide +kernel

private def box12112_11_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram521_left.bind (run row12112Orientation.signs 3 0x7683b2636132))).map Grid.toRows)
private def box12112_11_gram522_run0 : Option (Grid 12) := box12112_11_gram522_run0Rows.map Grid.ofRows
private theorem box12112_11_gram522_run0_eq : (box12112_11_gram521_left.bind (run row12112Orientation.signs 3 0x7683b2636132)) = box12112_11_gram522_run0 := by decide +kernel

private theorem box12112_11_gram522_run : box12112_11_gram521_left.bind (run row12112Orientation.signs 3 0x7683b2636132) = box12112_11_gram522_run0 :=
  box12112_11_gram522_run0_eq

private def box12112_11_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram522_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram522_left : Option (Grid 12) := box12112_11_gram522_leftRows.map Grid.ofRows
private theorem box12112_11_gram522_left_eq : splitChild? row12112Orientation.signs box12112_11_gram522_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram522_left := by decide +kernel

private def box12112_11_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram522_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram522_right : Option (Grid 12) := box12112_11_gram522_rightRows.map Grid.ofRows
private theorem box12112_11_gram522_right_eq : splitChild? row12112Orientation.signs box12112_11_gram522_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram522_right := by decide +kernel

private def box12112_11_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram522_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b26391825182b372813271327283815265325132728575635382))).map Grid.toRows)
private def box12112_11_gram523_run0 : Option (Grid 12) := box12112_11_gram523_run0Rows.map Grid.ofRows
private theorem box12112_11_gram523_run0_eq : (box12112_11_gram522_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b26391825182b372813271327283815265325132728575635382)) = box12112_11_gram523_run0 := by decide +kernel

private theorem box12112_11_gram523_run : box12112_11_gram522_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b26391825182b372813271327283815265325132728575635382) = box12112_11_gram523_run0 :=
  box12112_11_gram523_run0_eq

def box12112_11_gram523 : Tree 12 := .close 17 0x21b7b1a5a194b563b26391825182b372813271327283815265325132728575635382
private theorem box12112_11_gram523_checked : box12112_11_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram522_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram523_run (by decide +kernel)

private def box12112_11_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram522_right.bind (run row12112Orientation.signs 10 0x6194918464834391438184619386918286328132))).map Grid.toRows)
private def box12112_11_gram524_run0 : Option (Grid 12) := box12112_11_gram524_run0Rows.map Grid.ofRows
private theorem box12112_11_gram524_run0_eq : (box12112_11_gram522_right.bind (run row12112Orientation.signs 10 0x6194918464834391438184619386918286328132)) = box12112_11_gram524_run0 := by decide +kernel

private theorem box12112_11_gram524_run : box12112_11_gram522_right.bind (run row12112Orientation.signs 10 0x6194918464834391438184619386918286328132) = box12112_11_gram524_run0 :=
  box12112_11_gram524_run0_eq

def box12112_11_gram524 : Tree 12 := .close 10 0x6194918464834391438184619386918286328132
private theorem box12112_11_gram524_checked : box12112_11_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram522_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram524_run (by decide +kernel)

def box12112_11_gram522 : Tree 12 := .split 3 0x7683b2636132 2 8 (-101108986783526) box12112_11_gram523 box12112_11_gram524
private theorem box12112_11_gram522_checked : box12112_11_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram521_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram522_run box12112_11_gram522_left_eq box12112_11_gram522_right_eq box12112_11_gram523_checked box12112_11_gram524_checked

private def box12112_11_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram521_right.bind (run row12112Orientation.signs 21 0x21b7b1a5b563b2635182b37281328173b263b37271327283b263728575637263a1947683916265326132))).map Grid.toRows)
private def box12112_11_gram525_run0 : Option (Grid 12) := box12112_11_gram525_run0Rows.map Grid.ofRows
private theorem box12112_11_gram525_run0_eq : (box12112_11_gram521_right.bind (run row12112Orientation.signs 21 0x21b7b1a5b563b2635182b37281328173b263b37271327283b263728575637263a1947683916265326132)) = box12112_11_gram525_run0 := by decide +kernel

private theorem box12112_11_gram525_run : box12112_11_gram521_right.bind (run row12112Orientation.signs 21 0x21b7b1a5b563b2635182b37281328173b263b37271327283b263728575637263a1947683916265326132) = box12112_11_gram525_run0 :=
  box12112_11_gram525_run0_eq

def box12112_11_gram525 : Tree 12 := .close 21 0x21b7b1a5b563b2635182b37281328173b263b37271327283b263728575637263a1947683916265326132
private theorem box12112_11_gram525_checked : box12112_11_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram525_run (by decide +kernel)

def box12112_11_gram521 : Tree 12 := .split 8 0x91639362b16286526132513292712130 3 6 (49902999851959) box12112_11_gram522 box12112_11_gram525
private theorem box12112_11_gram521_checked : box12112_11_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram519_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram521_run box12112_11_gram521_left_eq box12112_11_gram521_right_eq box12112_11_gram522_checked box12112_11_gram525_checked

def box12112_11_gram519 : Tree 12 := .split 1 0x7285 2 3 (68815626081838) box12112_11_gram520 box12112_11_gram521
private theorem box12112_11_gram519_checked : box12112_11_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram518_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram519_run box12112_11_gram519_left_eq box12112_11_gram519_right_eq box12112_11_gram520_checked box12112_11_gram521_checked

private def box12112_11_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram518_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_11_gram526_run0 : Option (Grid 12) := box12112_11_gram526_run0Rows.map Grid.ofRows
private theorem box12112_11_gram526_run0_eq : (box12112_11_gram518_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_11_gram526_run0 := by decide +kernel

private theorem box12112_11_gram526_run : box12112_11_gram518_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_11_gram526_run0 :=
  box12112_11_gram526_run0_eq

def box12112_11_gram526 : Tree 12 := .close 2 0x86528632
private theorem box12112_11_gram526_checked : box12112_11_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram526_run (by decide +kernel)

def box12112_11_gram518 : Tree 12 := .split 4 0x7563726376836532 2 8 (-89453929917239) box12112_11_gram519 box12112_11_gram526
private theorem box12112_11_gram518_checked : box12112_11_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram518_run box12112_11_gram518_left_eq box12112_11_gram518_right_eq box12112_11_gram519_checked box12112_11_gram526_checked

def box12112_11_gram506 : Tree 12 := .split 3 0x516261322130 3 6 (37895192257486) box12112_11_gram507 box12112_11_gram518
private theorem box12112_11_gram506_checked : box12112_11_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram504_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram506_run box12112_11_gram506_left_eq box12112_11_gram506_right_eq box12112_11_gram507_checked box12112_11_gram518_checked

def box12112_11_gram504 : Tree 12 := .split 0 0x0 2 3 (52384946961064) box12112_11_gram505 box12112_11_gram506
private theorem box12112_11_gram504_checked : box12112_11_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram503_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram504_run box12112_11_gram504_left_eq box12112_11_gram504_right_eq box12112_11_gram505_checked box12112_11_gram506_checked

private def box12112_11_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram503_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_11_gram527_run0 : Option (Grid 12) := box12112_11_gram527_run0Rows.map Grid.ofRows
private theorem box12112_11_gram527_run0_eq : (box12112_11_gram503_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_11_gram527_run0 := by decide +kernel

private theorem box12112_11_gram527_run : box12112_11_gram503_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_11_gram527_run0 :=
  box12112_11_gram527_run0_eq

def box12112_11_gram527 : Tree 12 := .close 3 0x836286528632
private theorem box12112_11_gram527_checked : box12112_11_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram527_run (by decide +kernel)

def box12112_11_gram503 : Tree 12 := .split 3 0x613065326032 2 8 (-66143816184665) box12112_11_gram504 box12112_11_gram527
private theorem box12112_11_gram503_checked : box12112_11_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram502_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram503_run box12112_11_gram503_left_eq box12112_11_gram503_right_eq box12112_11_gram504_checked box12112_11_gram527_checked

private def box12112_11_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram502_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_11_gram528_run0 : Option (Grid 12) := box12112_11_gram528_run0Rows.map Grid.ofRows
private theorem box12112_11_gram528_run0_eq : (box12112_11_gram502_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_11_gram528_run0 := by decide +kernel

private theorem box12112_11_gram528_run : box12112_11_gram502_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_11_gram528_run0 :=
  box12112_11_gram528_run0_eq

private def box12112_11_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram528_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram528_left : Option (Grid 12) := box12112_11_gram528_leftRows.map Grid.ofRows
private theorem box12112_11_gram528_left_eq : splitChild? row12112Orientation.signs box12112_11_gram528_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram528_left := by decide +kernel

private def box12112_11_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram528_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram528_right : Option (Grid 12) := box12112_11_gram528_rightRows.map Grid.ofRows
private theorem box12112_11_gram528_right_eq : splitChild? row12112Orientation.signs box12112_11_gram528_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram528_right := by decide +kernel

private def box12112_11_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram528_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_11_gram529_run0 : Option (Grid 12) := box12112_11_gram529_run0Rows.map Grid.ofRows
private theorem box12112_11_gram529_run0_eq : (box12112_11_gram528_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_11_gram529_run0 := by decide +kernel

private theorem box12112_11_gram529_run : box12112_11_gram528_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_11_gram529_run0 :=
  box12112_11_gram529_run0_eq

private def box12112_11_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram529_run0 0 0 2 3 (52384946961064) false).map Grid.toRows)
private def box12112_11_gram529_left : Option (Grid 12) := box12112_11_gram529_leftRows.map Grid.ofRows
private theorem box12112_11_gram529_left_eq : splitChild? row12112Orientation.signs box12112_11_gram529_run0 0 0 2 3 (52384946961064) false = box12112_11_gram529_left := by decide +kernel

private def box12112_11_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram529_run0 0 0 2 3 (52384946961064) true).map Grid.toRows)
private def box12112_11_gram529_right : Option (Grid 12) := box12112_11_gram529_rightRows.map Grid.ofRows
private theorem box12112_11_gram529_right_eq : splitChild? row12112Orientation.signs box12112_11_gram529_run0 0 0 2 3 (52384946961064) true = box12112_11_gram529_right := by decide +kernel

private def box12112_11_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram529_left.bind (run row12112Orientation.signs 13 0x3276768372838263638286207285826580628652863265326032))).map Grid.toRows)
private def box12112_11_gram530_run0 : Option (Grid 12) := box12112_11_gram530_run0Rows.map Grid.ofRows
private theorem box12112_11_gram530_run0_eq : (box12112_11_gram529_left.bind (run row12112Orientation.signs 13 0x3276768372838263638286207285826580628652863265326032)) = box12112_11_gram530_run0 := by decide +kernel

private theorem box12112_11_gram530_run : box12112_11_gram529_left.bind (run row12112Orientation.signs 13 0x3276768372838263638286207285826580628652863265326032) = box12112_11_gram530_run0 :=
  box12112_11_gram530_run0_eq

def box12112_11_gram530 : Tree 12 := .close 13 0x3276768372838263638286207285826580628652863265326032
private theorem box12112_11_gram530_checked : box12112_11_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram529_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram530_run (by decide +kernel)

private def box12112_11_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram529_right.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_11_gram531_run0 : Option (Grid 12) := box12112_11_gram531_run0Rows.map Grid.ofRows
private theorem box12112_11_gram531_run0_eq : (box12112_11_gram529_right.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_11_gram531_run0 := by decide +kernel

private theorem box12112_11_gram531_run : box12112_11_gram529_right.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_11_gram531_run0 :=
  box12112_11_gram531_run0_eq

private def box12112_11_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram531_run0 0 0 3 6 (85926422635378) false).map Grid.toRows)
private def box12112_11_gram531_left : Option (Grid 12) := box12112_11_gram531_leftRows.map Grid.ofRows
private theorem box12112_11_gram531_left_eq : splitChild? row12112Orientation.signs box12112_11_gram531_run0 0 0 3 6 (85926422635378) false = box12112_11_gram531_left := by decide +kernel

private def box12112_11_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram531_run0 0 0 3 6 (85926422635378) true).map Grid.toRows)
private def box12112_11_gram531_right : Option (Grid 12) := box12112_11_gram531_rightRows.map Grid.ofRows
private theorem box12112_11_gram531_right_eq : splitChild? row12112Orientation.signs box12112_11_gram531_run0 0 0 3 6 (85926422635378) true = box12112_11_gram531_right := by decide +kernel

private def box12112_11_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram531_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_11_gram532_run0 : Option (Grid 12) := box12112_11_gram532_run0Rows.map Grid.ofRows
private theorem box12112_11_gram532_run0_eq : (box12112_11_gram531_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_11_gram532_run0 := by decide +kernel

private theorem box12112_11_gram532_run : box12112_11_gram531_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_11_gram532_run0 :=
  box12112_11_gram532_run0_eq

private def box12112_11_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram532_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram532_left : Option (Grid 12) := box12112_11_gram532_leftRows.map Grid.ofRows
private theorem box12112_11_gram532_left_eq : splitChild? row12112Orientation.signs box12112_11_gram532_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram532_left := by decide +kernel

private def box12112_11_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram532_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram532_right : Option (Grid 12) := box12112_11_gram532_rightRows.map Grid.ofRows
private theorem box12112_11_gram532_right_eq : splitChild? row12112Orientation.signs box12112_11_gram532_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram532_right := by decide +kernel

private theorem box12112_11_gram533_run : box12112_11_gram532_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram532_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram532_left

private def box12112_11_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram532_left 0 0 2 3 (68815626081838) false).map Grid.toRows)
private def box12112_11_gram533_left : Option (Grid 12) := box12112_11_gram533_leftRows.map Grid.ofRows
private theorem box12112_11_gram533_left_eq : splitChild? row12112Orientation.signs box12112_11_gram532_left 0 0 2 3 (68815626081838) false = box12112_11_gram533_left := by decide +kernel

private def box12112_11_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram532_left 0 0 2 3 (68815626081838) true).map Grid.toRows)
private def box12112_11_gram533_right : Option (Grid 12) := box12112_11_gram533_rightRows.map Grid.ofRows
private theorem box12112_11_gram533_right_eq : splitChild? row12112Orientation.signs box12112_11_gram532_left 0 0 2 3 (68815626081838) true = box12112_11_gram533_right := by decide +kernel

private def box12112_11_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram533_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_11_gram534_run0 : Option (Grid 12) := box12112_11_gram534_run0Rows.map Grid.ofRows
private theorem box12112_11_gram534_run0_eq : (box12112_11_gram533_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_11_gram534_run0 := by decide +kernel

private theorem box12112_11_gram534_run : box12112_11_gram533_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_11_gram534_run0 :=
  box12112_11_gram534_run0_eq

def box12112_11_gram534 : Tree 12 := .close 3 0x865286326532
private theorem box12112_11_gram534_checked : box12112_11_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram533_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram534_run (by decide +kernel)

private def box12112_11_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram533_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063513260322130))).map Grid.toRows)
private def box12112_11_gram535_run0 : Option (Grid 12) := box12112_11_gram535_run0Rows.map Grid.ofRows
private theorem box12112_11_gram535_run0_eq : (box12112_11_gram533_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063513260322130)) = box12112_11_gram535_run0 := by decide +kernel

private theorem box12112_11_gram535_run : box12112_11_gram533_right.bind (run row12112Orientation.signs 9 0x9271b160728575637263b063513260322130) = box12112_11_gram535_run0 :=
  box12112_11_gram535_run0_eq

private def box12112_11_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram535_run0 0 0 3 6 (73918615040905) false).map Grid.toRows)
private def box12112_11_gram535_left : Option (Grid 12) := box12112_11_gram535_leftRows.map Grid.ofRows
private theorem box12112_11_gram535_left_eq : splitChild? row12112Orientation.signs box12112_11_gram535_run0 0 0 3 6 (73918615040905) false = box12112_11_gram535_left := by decide +kernel

private def box12112_11_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram535_run0 0 0 3 6 (73918615040905) true).map Grid.toRows)
private def box12112_11_gram535_right : Option (Grid 12) := box12112_11_gram535_rightRows.map Grid.ofRows
private theorem box12112_11_gram535_right_eq : splitChild? row12112Orientation.signs box12112_11_gram535_run0 0 0 3 6 (73918615040905) true = box12112_11_gram535_right := by decide +kernel

private def box12112_11_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram535_left.bind (run row12112Orientation.signs 24 0x72b1b2712130321021b7b1a5b563b263b372b17271327283b2637263b3727285a19476837563b2637263916265326132))).map Grid.toRows)
private def box12112_11_gram536_run0 : Option (Grid 12) := box12112_11_gram536_run0Rows.map Grid.ofRows
private theorem box12112_11_gram536_run0_eq : (box12112_11_gram535_left.bind (run row12112Orientation.signs 24 0x72b1b2712130321021b7b1a5b563b263b372b17271327283b2637263b3727285a19476837563b2637263916265326132)) = box12112_11_gram536_run0 := by decide +kernel

private theorem box12112_11_gram536_run : box12112_11_gram535_left.bind (run row12112Orientation.signs 24 0x72b1b2712130321021b7b1a5b563b263b372b17271327283b2637263b3727285a19476837563b2637263916265326132) = box12112_11_gram536_run0 :=
  box12112_11_gram536_run0_eq

def box12112_11_gram536 : Tree 12 := .close 24 0x72b1b2712130321021b7b1a5b563b263b372b17271327283b2637263b3727285a19476837563b2637263916265326132
private theorem box12112_11_gram536_checked : box12112_11_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram535_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram536_run (by decide +kernel)

private def box12112_11_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram535_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5b563b263b37271327283b2637263b3727285a19476837563b2637263916265326132))).map Grid.toRows)
private def box12112_11_gram537_run0 : Option (Grid 12) := box12112_11_gram537_run0Rows.map Grid.ofRows
private theorem box12112_11_gram537_run0_eq : (box12112_11_gram535_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5b563b263b37271327283b2637263b3727285a19476837563b2637263916265326132)) = box12112_11_gram537_run0 := by decide +kernel

private theorem box12112_11_gram537_run : box12112_11_gram535_right.bind (run row12112Orientation.signs 20 0x321021b7b1a5b563b263b37271327283b2637263b3727285a19476837563b2637263916265326132) = box12112_11_gram537_run0 :=
  box12112_11_gram537_run0_eq

def box12112_11_gram537 : Tree 12 := .close 20 0x321021b7b1a5b563b263b37271327283b2637263b3727285a19476837563b2637263916265326132
private theorem box12112_11_gram537_checked : box12112_11_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram537_run (by decide +kernel)

def box12112_11_gram535 : Tree 12 := .split 9 0x9271b160728575637263b063513260322130 3 6 (73918615040905) box12112_11_gram536 box12112_11_gram537
private theorem box12112_11_gram535_checked : box12112_11_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram533_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram535_run box12112_11_gram535_left_eq box12112_11_gram535_right_eq box12112_11_gram536_checked box12112_11_gram537_checked

def box12112_11_gram533 : Tree 12 := .split 0 0x0 2 3 (68815626081838) box12112_11_gram534 box12112_11_gram535
private theorem box12112_11_gram533_checked : box12112_11_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram532_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram533_run box12112_11_gram533_left_eq box12112_11_gram533_right_eq box12112_11_gram534_checked box12112_11_gram535_checked

private def box12112_11_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram532_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_11_gram538_run0 : Option (Grid 12) := box12112_11_gram538_run0Rows.map Grid.ofRows
private theorem box12112_11_gram538_run0_eq : (box12112_11_gram532_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_11_gram538_run0 := by decide +kernel

private theorem box12112_11_gram538_run : box12112_11_gram532_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_11_gram538_run0 :=
  box12112_11_gram538_run0_eq

def box12112_11_gram538 : Tree 12 := .close 2 0x86528632
private theorem box12112_11_gram538_checked : box12112_11_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram532_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram538_run (by decide +kernel)

def box12112_11_gram532 : Tree 12 := .split 1 0x7683 2 8 (-89453929917239) box12112_11_gram533 box12112_11_gram538
private theorem box12112_11_gram532_checked : box12112_11_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram531_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram532_run box12112_11_gram532_left_eq box12112_11_gram532_right_eq box12112_11_gram533_checked box12112_11_gram538_checked

private def box12112_11_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram531_right.bind (run row12112Orientation.signs 5 0x75637263768386526032))).map Grid.toRows)
private def box12112_11_gram539_run0 : Option (Grid 12) := box12112_11_gram539_run0Rows.map Grid.ofRows
private theorem box12112_11_gram539_run0_eq : (box12112_11_gram531_right.bind (run row12112Orientation.signs 5 0x75637263768386526032)) = box12112_11_gram539_run0 := by decide +kernel

private theorem box12112_11_gram539_run : box12112_11_gram531_right.bind (run row12112Orientation.signs 5 0x75637263768386526032) = box12112_11_gram539_run0 :=
  box12112_11_gram539_run0_eq

private def box12112_11_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram539_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram539_left : Option (Grid 12) := box12112_11_gram539_leftRows.map Grid.ofRows
private theorem box12112_11_gram539_left_eq : splitChild? row12112Orientation.signs box12112_11_gram539_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram539_left := by decide +kernel

private def box12112_11_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram539_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram539_right : Option (Grid 12) := box12112_11_gram539_rightRows.map Grid.ofRows
private theorem box12112_11_gram539_right_eq : splitChild? row12112Orientation.signs box12112_11_gram539_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram539_right := by decide +kernel

private def box12112_11_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram539_left.bind (run row12112Orientation.signs 4 0xb263b3727285b263))).map Grid.toRows)
private def box12112_11_gram540_run0 : Option (Grid 12) := box12112_11_gram540_run0Rows.map Grid.ofRows
private theorem box12112_11_gram540_run0_eq : (box12112_11_gram539_left.bind (run row12112Orientation.signs 4 0xb263b3727285b263)) = box12112_11_gram540_run0 := by decide +kernel

private theorem box12112_11_gram540_run : box12112_11_gram539_left.bind (run row12112Orientation.signs 4 0xb263b3727285b263) = box12112_11_gram540_run0 :=
  box12112_11_gram540_run0_eq

private def box12112_11_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram540_run0 0 0 2 3 (68815626081838) false).map Grid.toRows)
private def box12112_11_gram540_left : Option (Grid 12) := box12112_11_gram540_leftRows.map Grid.ofRows
private theorem box12112_11_gram540_left_eq : splitChild? row12112Orientation.signs box12112_11_gram540_run0 0 0 2 3 (68815626081838) false = box12112_11_gram540_left := by decide +kernel

private def box12112_11_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram540_run0 0 0 2 3 (68815626081838) true).map Grid.toRows)
private def box12112_11_gram540_right : Option (Grid 12) := box12112_11_gram540_rightRows.map Grid.ofRows
private theorem box12112_11_gram540_right_eq : splitChild? row12112Orientation.signs box12112_11_gram540_run0 0 0 2 3 (68815626081838) true = box12112_11_gram540_right := by decide +kernel

private def box12112_11_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram540_left.bind (run row12112Orientation.signs 4 0x8062863280326032))).map Grid.toRows)
private def box12112_11_gram541_run0 : Option (Grid 12) := box12112_11_gram541_run0Rows.map Grid.ofRows
private theorem box12112_11_gram541_run0_eq : (box12112_11_gram540_left.bind (run row12112Orientation.signs 4 0x8062863280326032)) = box12112_11_gram541_run0 := by decide +kernel

private theorem box12112_11_gram541_run : box12112_11_gram540_left.bind (run row12112Orientation.signs 4 0x8062863280326032) = box12112_11_gram541_run0 :=
  box12112_11_gram541_run0_eq

def box12112_11_gram541 : Tree 12 := .close 4 0x8062863280326032
private theorem box12112_11_gram541_checked : box12112_11_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram540_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram541_run (by decide +kernel)

private def box12112_11_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram540_right.bind (run row12112Orientation.signs 8 0x32b6b273b372b3627283b263b372b362))).map Grid.toRows)
private def box12112_11_gram542_run0 : Option (Grid 12) := box12112_11_gram542_run0Rows.map Grid.ofRows
private theorem box12112_11_gram542_run0_eq : (box12112_11_gram540_right.bind (run row12112Orientation.signs 8 0x32b6b273b372b3627283b263b372b362)) = box12112_11_gram542_run0 := by decide +kernel

private theorem box12112_11_gram542_run : box12112_11_gram540_right.bind (run row12112Orientation.signs 8 0x32b6b273b372b3627283b263b372b362) = box12112_11_gram542_run0 :=
  box12112_11_gram542_run0_eq

def box12112_11_gram542 : Tree 12 := .close 8 0x32b6b273b372b3627283b263b372b362
private theorem box12112_11_gram542_checked : box12112_11_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram542_run (by decide +kernel)

def box12112_11_gram540 : Tree 12 := .split 4 0xb263b3727285b263 2 3 (68815626081838) box12112_11_gram541 box12112_11_gram542
private theorem box12112_11_gram540_checked : box12112_11_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram539_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram540_run box12112_11_gram540_left_eq box12112_11_gram540_right_eq box12112_11_gram541_checked box12112_11_gram542_checked

private def box12112_11_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram539_right.bind (run row12112Orientation.signs 3 0x806286328620))).map Grid.toRows)
private def box12112_11_gram543_run0 : Option (Grid 12) := box12112_11_gram543_run0Rows.map Grid.ofRows
private theorem box12112_11_gram543_run0_eq : (box12112_11_gram539_right.bind (run row12112Orientation.signs 3 0x806286328620)) = box12112_11_gram543_run0 := by decide +kernel

private theorem box12112_11_gram543_run : box12112_11_gram539_right.bind (run row12112Orientation.signs 3 0x806286328620) = box12112_11_gram543_run0 :=
  box12112_11_gram543_run0_eq

def box12112_11_gram543 : Tree 12 := .close 3 0x806286328620
private theorem box12112_11_gram543_checked : box12112_11_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram539_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram543_run (by decide +kernel)

def box12112_11_gram539 : Tree 12 := .split 5 0x75637263768386526032 2 8 (-89453929917239) box12112_11_gram540 box12112_11_gram543
private theorem box12112_11_gram539_checked : box12112_11_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram531_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram539_run box12112_11_gram539_left_eq box12112_11_gram539_right_eq box12112_11_gram540_checked box12112_11_gram543_checked

def box12112_11_gram531 : Tree 12 := .split 4 0x5162653261322130 3 6 (85926422635378) box12112_11_gram532 box12112_11_gram539
private theorem box12112_11_gram531_checked : box12112_11_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram529_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram531_run box12112_11_gram531_left_eq box12112_11_gram531_right_eq box12112_11_gram532_checked box12112_11_gram539_checked

def box12112_11_gram529 : Tree 12 := .split 1 0x6582 2 3 (52384946961064) box12112_11_gram530 box12112_11_gram531
private theorem box12112_11_gram529_checked : box12112_11_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram529_run box12112_11_gram529_left_eq box12112_11_gram529_right_eq box12112_11_gram530_checked box12112_11_gram531_checked

private def box12112_11_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram528_right.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_11_gram544_run0 : Option (Grid 12) := box12112_11_gram544_run0Rows.map Grid.ofRows
private theorem box12112_11_gram544_run0_eq : (box12112_11_gram528_right.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_11_gram544_run0 := by decide +kernel

private theorem box12112_11_gram544_run : box12112_11_gram528_right.bind (run row12112Orientation.signs 2 0x72856582) = box12112_11_gram544_run0 :=
  box12112_11_gram544_run0_eq

private def box12112_11_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram544_run0 0 0 2 3 (52384946961064) false).map Grid.toRows)
private def box12112_11_gram544_left : Option (Grid 12) := box12112_11_gram544_leftRows.map Grid.ofRows
private theorem box12112_11_gram544_left_eq : splitChild? row12112Orientation.signs box12112_11_gram544_run0 0 0 2 3 (52384946961064) false = box12112_11_gram544_left := by decide +kernel

private def box12112_11_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram544_run0 0 0 2 3 (52384946961064) true).map Grid.toRows)
private def box12112_11_gram544_right : Option (Grid 12) := box12112_11_gram544_rightRows.map Grid.ofRows
private theorem box12112_11_gram544_right_eq : splitChild? row12112Orientation.signs box12112_11_gram544_run0 0 0 2 3 (52384946961064) true = box12112_11_gram544_right := by decide +kernel

private def box12112_11_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram544_left.bind (run row12112Orientation.signs 3 0x728372636352))).map Grid.toRows)
private def box12112_11_gram545_run0 : Option (Grid 12) := box12112_11_gram545_run0Rows.map Grid.ofRows
private theorem box12112_11_gram545_run0_eq : (box12112_11_gram544_left.bind (run row12112Orientation.signs 3 0x728372636352)) = box12112_11_gram545_run0 := by decide +kernel

private theorem box12112_11_gram545_run : box12112_11_gram544_left.bind (run row12112Orientation.signs 3 0x728372636352) = box12112_11_gram545_run0 :=
  box12112_11_gram545_run0_eq

def box12112_11_gram545 : Tree 12 := .close 3 0x728372636352
private theorem box12112_11_gram545_checked : box12112_11_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram544_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram545_run (by decide +kernel)

private def box12112_11_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram544_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_11_gram546_run0 : Option (Grid 12) := box12112_11_gram546_run0Rows.map Grid.ofRows
private theorem box12112_11_gram546_run0_eq : (box12112_11_gram544_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_11_gram546_run0 := by decide +kernel

private theorem box12112_11_gram546_run : box12112_11_gram544_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_11_gram546_run0 :=
  box12112_11_gram546_run0_eq

def box12112_11_gram546 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_11_gram546_checked : box12112_11_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram544_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram546_run (by decide +kernel)

def box12112_11_gram544 : Tree 12 := .split 2 0x72856582 2 3 (52384946961064) box12112_11_gram545 box12112_11_gram546
private theorem box12112_11_gram544_checked : box12112_11_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram528_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram544_run box12112_11_gram544_left_eq box12112_11_gram544_right_eq box12112_11_gram545_checked box12112_11_gram546_checked

def box12112_11_gram528 : Tree 12 := .split 2 0x61308673 2 8 (-66143816184665) box12112_11_gram529 box12112_11_gram544
private theorem box12112_11_gram528_checked : box12112_11_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram502_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram528_run box12112_11_gram528_left_eq box12112_11_gram528_right_eq box12112_11_gram529_checked box12112_11_gram544_checked

def box12112_11_gram502 : Tree 12 := .split 0 0x0 3 6 (61910807446432) box12112_11_gram503 box12112_11_gram528
theorem box12112_11_gram502_checked : box12112_11_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram501_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram502_run box12112_11_gram502_left_eq box12112_11_gram502_right_eq box12112_11_gram503_checked box12112_11_gram528_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
