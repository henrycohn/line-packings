module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram327_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213032102130321042532130))).map Grid.toRows)
private def box12112_20_gram485_run0 : Option (Grid 12) := box12112_20_gram485_run0Rows.map Grid.ofRows
private theorem box12112_20_gram485_run0_eq : (box12112_20_gram327_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213032102130321042532130)) = box12112_20_gram485_run0 := by decide +kernel

private theorem box12112_20_gram485_run : box12112_20_gram327_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213032102130321042532130) = box12112_20_gram485_run0 :=
  box12112_20_gram485_run0_eq

private def box12112_20_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram485_run0 0 0 3 6 (-29882461438612) false).map Grid.toRows)
private def box12112_20_gram485_left : Option (Grid 12) := box12112_20_gram485_leftRows.map Grid.ofRows
private theorem box12112_20_gram485_left_eq : splitChild? row12112Orientation.signs box12112_20_gram485_run0 0 0 3 6 (-29882461438612) false = box12112_20_gram485_left := by decide +kernel

private def box12112_20_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram485_run0 0 0 3 6 (-29882461438612) true).map Grid.toRows)
private def box12112_20_gram485_right : Option (Grid 12) := box12112_20_gram485_rightRows.map Grid.ofRows
private theorem box12112_20_gram485_right_eq : splitChild? row12112Orientation.signs box12112_20_gram485_run0 0 0 3 6 (-29882461438612) true = box12112_20_gram485_right := by decide +kernel

private theorem box12112_20_gram486_run : box12112_20_gram485_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram485_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram485_left

private def box12112_20_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram485_left 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram486_left : Option (Grid 12) := box12112_20_gram486_leftRows.map Grid.ofRows
private theorem box12112_20_gram486_left_eq : splitChild? row12112Orientation.signs box12112_20_gram485_left 0 0 2 8 (-70221029188515) false = box12112_20_gram486_left := by decide +kernel

private def box12112_20_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram485_left 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram486_right : Option (Grid 12) := box12112_20_gram486_rightRows.map Grid.ofRows
private theorem box12112_20_gram486_right_eq : splitChild? row12112Orientation.signs box12112_20_gram485_left 0 0 2 8 (-70221029188515) true = box12112_20_gram486_right := by decide +kernel

private def box12112_20_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram486_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_20_gram487_run0 : Option (Grid 12) := box12112_20_gram487_run0Rows.map Grid.ofRows
private theorem box12112_20_gram487_run0_eq : (box12112_20_gram486_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_20_gram487_run0 := by decide +kernel

private theorem box12112_20_gram487_run : box12112_20_gram486_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_20_gram487_run0 :=
  box12112_20_gram487_run0_eq

private def box12112_20_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram487_run0 0 0 3 6 (-53617278606285) false).map Grid.toRows)
private def box12112_20_gram487_left : Option (Grid 12) := box12112_20_gram487_leftRows.map Grid.ofRows
private theorem box12112_20_gram487_left_eq : splitChild? row12112Orientation.signs box12112_20_gram487_run0 0 0 3 6 (-53617278606285) false = box12112_20_gram487_left := by decide +kernel

private def box12112_20_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram487_run0 0 0 3 6 (-53617278606285) true).map Grid.toRows)
private def box12112_20_gram487_right : Option (Grid 12) := box12112_20_gram487_rightRows.map Grid.ofRows
private theorem box12112_20_gram487_right_eq : splitChild? row12112Orientation.signs box12112_20_gram487_run0 0 0 3 6 (-53617278606285) true = box12112_20_gram487_right := by decide +kernel

private def box12112_20_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram487_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_20_gram488_run0 : Option (Grid 12) := box12112_20_gram488_run0Rows.map Grid.ofRows
private theorem box12112_20_gram488_run0_eq : (box12112_20_gram487_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_20_gram488_run0 := by decide +kernel

private theorem box12112_20_gram488_run : box12112_20_gram487_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_20_gram488_run0 :=
  box12112_20_gram488_run0_eq

def box12112_20_gram488 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_20_gram488_checked : box12112_20_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram487_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram488_run (by decide +kernel)

private def box12112_20_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram487_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_20_gram489_run0 : Option (Grid 12) := box12112_20_gram489_run0Rows.map Grid.ofRows
private theorem box12112_20_gram489_run0_eq : (box12112_20_gram487_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_20_gram489_run0 := by decide +kernel

private theorem box12112_20_gram489_run : box12112_20_gram487_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_20_gram489_run0 :=
  box12112_20_gram489_run0_eq

private def box12112_20_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram489_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram489_left : Option (Grid 12) := box12112_20_gram489_leftRows.map Grid.ofRows
private theorem box12112_20_gram489_left_eq : splitChild? row12112Orientation.signs box12112_20_gram489_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram489_left := by decide +kernel

private def box12112_20_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram489_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram489_right : Option (Grid 12) := box12112_20_gram489_rightRows.map Grid.ofRows
private theorem box12112_20_gram489_right_eq : splitChild? row12112Orientation.signs box12112_20_gram489_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram489_right := by decide +kernel

private def box12112_20_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram489_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_20_gram490_run0 : Option (Grid 12) := box12112_20_gram490_run0Rows.map Grid.ofRows
private theorem box12112_20_gram490_run0_eq : (box12112_20_gram489_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_20_gram490_run0 := by decide +kernel

private theorem box12112_20_gram490_run : box12112_20_gram489_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_20_gram490_run0 :=
  box12112_20_gram490_run0_eq

def box12112_20_gram490 : Tree 12 := .close 2 0x82968632
private theorem box12112_20_gram490_checked : box12112_20_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram490_run (by decide +kernel)

private def box12112_20_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram489_right.bind (run row12112Orientation.signs 15 0x829686328296863282969271918281329183817393627132928672838132))).map Grid.toRows)
private def box12112_20_gram491_run0 : Option (Grid 12) := box12112_20_gram491_run0Rows.map Grid.ofRows
private theorem box12112_20_gram491_run0_eq : (box12112_20_gram489_right.bind (run row12112Orientation.signs 15 0x829686328296863282969271918281329183817393627132928672838132)) = box12112_20_gram491_run0 := by decide +kernel

private theorem box12112_20_gram491_run : box12112_20_gram489_right.bind (run row12112Orientation.signs 15 0x829686328296863282969271918281329183817393627132928672838132) = box12112_20_gram491_run0 :=
  box12112_20_gram491_run0_eq

def box12112_20_gram491 : Tree 12 := .close 15 0x829686328296863282969271918281329183817393627132928672838132
private theorem box12112_20_gram491_checked : box12112_20_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram491_run (by decide +kernel)

def box12112_20_gram489 : Tree 12 := .split 2 0x86737263 2 8 (-93128684350647) box12112_20_gram490 box12112_20_gram491
private theorem box12112_20_gram489_checked : box12112_20_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram489_run box12112_20_gram489_left_eq box12112_20_gram489_right_eq box12112_20_gram490_checked box12112_20_gram491_checked

def box12112_20_gram487 : Tree 12 := .split 3 0x927172838632 3 6 (-53617278606285) box12112_20_gram488 box12112_20_gram489
private theorem box12112_20_gram487_checked : box12112_20_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram486_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram487_run box12112_20_gram487_left_eq box12112_20_gram487_right_eq box12112_20_gram488_checked box12112_20_gram489_checked

private def box12112_20_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram486_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132))).map Grid.toRows)
private def box12112_20_gram492_run0 : Option (Grid 12) := box12112_20_gram492_run0Rows.map Grid.ofRows
private theorem box12112_20_gram492_run0_eq : (box12112_20_gram486_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132)) = box12112_20_gram492_run0 := by decide +kernel

private theorem box12112_20_gram492_run : box12112_20_gram486_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132) = box12112_20_gram492_run0 :=
  box12112_20_gram492_run0_eq

def box12112_20_gram492 : Tree 12 := .close 7 0x4321438542855482842142858132
private theorem box12112_20_gram492_checked : box12112_20_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram492_run (by decide +kernel)

def box12112_20_gram486 : Tree 12 := .split 0 0x0 2 8 (-70221029188515) box12112_20_gram487 box12112_20_gram492
private theorem box12112_20_gram486_checked : box12112_20_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram485_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram486_run box12112_20_gram486_left_eq box12112_20_gram486_right_eq box12112_20_gram487_checked box12112_20_gram492_checked

private def box12112_20_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram485_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032))).map Grid.toRows)
private def box12112_20_gram493_run0 : Option (Grid 12) := box12112_20_gram493_run0Rows.map Grid.ofRows
private theorem box12112_20_gram493_run0_eq : (box12112_20_gram485_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032)) = box12112_20_gram493_run0 := by decide +kernel

private theorem box12112_20_gram493_run : box12112_20_gram485_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032) = box12112_20_gram493_run0 :=
  box12112_20_gram493_run0_eq

private def box12112_20_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram493_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram493_left : Option (Grid 12) := box12112_20_gram493_leftRows.map Grid.ofRows
private theorem box12112_20_gram493_left_eq : splitChild? row12112Orientation.signs box12112_20_gram493_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram493_left := by decide +kernel

private def box12112_20_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram493_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram493_right : Option (Grid 12) := box12112_20_gram493_rightRows.map Grid.ofRows
private theorem box12112_20_gram493_right_eq : splitChild? row12112Orientation.signs box12112_20_gram493_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram493_right := by decide +kernel

private def box12112_20_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram493_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram494_run0 : Option (Grid 12) := box12112_20_gram494_run0Rows.map Grid.ofRows
private theorem box12112_20_gram494_run0_eq : (box12112_20_gram493_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram494_run0 := by decide +kernel

private theorem box12112_20_gram494_run : box12112_20_gram493_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram494_run0 :=
  box12112_20_gram494_run0_eq

private def box12112_20_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram494_run0 0 0 3 6 (-6147644270939) false).map Grid.toRows)
private def box12112_20_gram494_left : Option (Grid 12) := box12112_20_gram494_leftRows.map Grid.ofRows
private theorem box12112_20_gram494_left_eq : splitChild? row12112Orientation.signs box12112_20_gram494_run0 0 0 3 6 (-6147644270939) false = box12112_20_gram494_left := by decide +kernel

private def box12112_20_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram494_run0 0 0 3 6 (-6147644270939) true).map Grid.toRows)
private def box12112_20_gram494_right : Option (Grid 12) := box12112_20_gram494_rightRows.map Grid.ofRows
private theorem box12112_20_gram494_right_eq : splitChild? row12112Orientation.signs box12112_20_gram494_run0 0 0 3 6 (-6147644270939) true = box12112_20_gram494_right := by decide +kernel

private def box12112_20_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram494_left.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_20_gram495_run0 : Option (Grid 12) := box12112_20_gram495_run0Rows.map Grid.ofRows
private theorem box12112_20_gram495_run0_eq : (box12112_20_gram494_left.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_20_gram495_run0 := by decide +kernel

private theorem box12112_20_gram495_run : box12112_20_gram494_left.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_20_gram495_run0 :=
  box12112_20_gram495_run0_eq

private def box12112_20_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram495_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram495_left : Option (Grid 12) := box12112_20_gram495_leftRows.map Grid.ofRows
private theorem box12112_20_gram495_left_eq : splitChild? row12112Orientation.signs box12112_20_gram495_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram495_left := by decide +kernel

private def box12112_20_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram495_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram495_right : Option (Grid 12) := box12112_20_gram495_rightRows.map Grid.ofRows
private theorem box12112_20_gram495_right_eq : splitChild? row12112Orientation.signs box12112_20_gram495_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram495_right := by decide +kernel

private def box12112_20_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram495_left.bind (run row12112Orientation.signs 17 0x65939563958265829382538265988296958295629362927192867283918386328132))).map Grid.toRows)
private def box12112_20_gram496_run0 : Option (Grid 12) := box12112_20_gram496_run0Rows.map Grid.ofRows
private theorem box12112_20_gram496_run0_eq : (box12112_20_gram495_left.bind (run row12112Orientation.signs 17 0x65939563958265829382538265988296958295629362927192867283918386328132)) = box12112_20_gram496_run0 := by decide +kernel

private theorem box12112_20_gram496_run : box12112_20_gram495_left.bind (run row12112Orientation.signs 17 0x65939563958265829382538265988296958295629362927192867283918386328132) = box12112_20_gram496_run0 :=
  box12112_20_gram496_run0_eq

def box12112_20_gram496 : Tree 12 := .close 17 0x65939563958265829382538265988296958295629362927192867283918386328132
private theorem box12112_20_gram496_checked : box12112_20_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram495_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram496_run (by decide +kernel)

private def box12112_20_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram495_right.bind (run row12112Orientation.signs 13 0x9271907171839182813281737132703290217283918381328032))).map Grid.toRows)
private def box12112_20_gram497_run0 : Option (Grid 12) := box12112_20_gram497_run0Rows.map Grid.ofRows
private theorem box12112_20_gram497_run0_eq : (box12112_20_gram495_right.bind (run row12112Orientation.signs 13 0x9271907171839182813281737132703290217283918381328032)) = box12112_20_gram497_run0 := by decide +kernel

private theorem box12112_20_gram497_run : box12112_20_gram495_right.bind (run row12112Orientation.signs 13 0x9271907171839182813281737132703290217283918381328032) = box12112_20_gram497_run0 :=
  box12112_20_gram497_run0_eq

private def box12112_20_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram497_run0 0 0 3 6 (-18015052854776) false).map Grid.toRows)
private def box12112_20_gram497_left : Option (Grid 12) := box12112_20_gram497_leftRows.map Grid.ofRows
private theorem box12112_20_gram497_left_eq : splitChild? row12112Orientation.signs box12112_20_gram497_run0 0 0 3 6 (-18015052854776) false = box12112_20_gram497_left := by decide +kernel

private def box12112_20_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram497_run0 0 0 3 6 (-18015052854776) true).map Grid.toRows)
private def box12112_20_gram497_right : Option (Grid 12) := box12112_20_gram497_rightRows.map Grid.ofRows
private theorem box12112_20_gram497_right_eq : splitChild? row12112Orientation.signs box12112_20_gram497_run0 0 0 3 6 (-18015052854776) true = box12112_20_gram497_right := by decide +kernel

private def box12112_20_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram497_left.bind (run row12112Orientation.signs 32 0x928680639182906290718690928680639062869092869062869092868063918286909063806393629271907186909286906380639182936292719071869092869063806391829362927186909286906380639182936286909286906380639362927190718690906391829362927190719286806391828632869061309286867390639362863276326032))).map Grid.toRows)
private def box12112_20_gram498_run0 : Option (Grid 12) := box12112_20_gram498_run0Rows.map Grid.ofRows
private theorem box12112_20_gram498_run0_eq : (box12112_20_gram497_left.bind (run row12112Orientation.signs 32 0x928680639182906290718690928680639062869092869062869092868063918286909063806393629271907186909286906380639182936292719071869092869063806391829362927186909286906380639182936286909286906380639362927190718690906391829362927190719286806391828632869061309286867390639362863276326032)) = box12112_20_gram498_run0 := by decide +kernel

private def box12112_20_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram498_run0.bind (run row12112Orientation.signs 32 0x9286806391829062907186909286806390628690928690628690928680639182869090638063936292719071869092869063806391829362927190718690928690638063918293629271))).map Grid.toRows)
private def box12112_20_gram498_run32 : Option (Grid 12) := box12112_20_gram498_run32Rows.map Grid.ofRows
private theorem box12112_20_gram498_run32_eq : (box12112_20_gram498_run0.bind (run row12112Orientation.signs 32 0x9286806391829062907186909286806390628690928690628690928680639182869090638063936292719071869092869063806391829362927190718690928690638063918293629271)) = box12112_20_gram498_run32 := by decide +kernel

private def box12112_20_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram498_run32.bind (run row12112Orientation.signs 5 0x92868063918290629071))).map Grid.toRows)
private def box12112_20_gram498_run64 : Option (Grid 12) := box12112_20_gram498_run64Rows.map Grid.ofRows
private theorem box12112_20_gram498_run64_eq : (box12112_20_gram498_run32.bind (run row12112Orientation.signs 5 0x92868063918290629071)) = box12112_20_gram498_run64 := by decide +kernel

private theorem box12112_20_gram498_run : box12112_20_gram497_left.bind (run row12112Orientation.signs 69 0x928680639182906290718690928680639062869092869062869092868063918286909063806393629271907186909286906380639182936292719071869092869063806391829362927186909286906380639182936286909286906380639362927190718690906391829362927190719286806391828632869061309286867390639362863276326032) = box12112_20_gram498_run64 :=
  run_from_eq row12112Orientation.signs 32 37 0x928680639182906290718690928680639062869092869062869092868063918286909063806393629271907186909286906380639182936292719071869092869063806391829362927186909286906380639182936286909286906380639362927190718690906391829362927190719286806391828632869061309286867390639362863276326032 box12112_20_gram498_run0_eq (run_from_eq row12112Orientation.signs 32 5 0x9286806391829062907186909286806390628690928690628690928680639182869090638063936292719071869092869063806391829362927190718690928690638063918293629271 box12112_20_gram498_run32_eq (box12112_20_gram498_run64_eq))

private def box12112_20_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram498_run64 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram498_left : Option (Grid 12) := box12112_20_gram498_leftRows.map Grid.ofRows
private theorem box12112_20_gram498_left_eq : splitChild? row12112Orientation.signs box12112_20_gram498_run64 0 0 2 8 (-81674856769581) false = box12112_20_gram498_left := by decide +kernel

private def box12112_20_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram498_run64 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram498_right : Option (Grid 12) := box12112_20_gram498_rightRows.map Grid.ofRows
private theorem box12112_20_gram498_right_eq : splitChild? row12112Orientation.signs box12112_20_gram498_run64 0 0 2 8 (-81674856769581) true = box12112_20_gram498_right := by decide +kernel

private def box12112_20_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram498_left.bind (run row12112Orientation.signs 8 0x21988296928691828632813292718690))).map Grid.toRows)
private def box12112_20_gram499_run0 : Option (Grid 12) := box12112_20_gram499_run0Rows.map Grid.ofRows
private theorem box12112_20_gram499_run0_eq : (box12112_20_gram498_left.bind (run row12112Orientation.signs 8 0x21988296928691828632813292718690)) = box12112_20_gram499_run0 := by decide +kernel

private theorem box12112_20_gram499_run : box12112_20_gram498_left.bind (run row12112Orientation.signs 8 0x21988296928691828632813292718690) = box12112_20_gram499_run0 :=
  box12112_20_gram499_run0_eq

def box12112_20_gram499 : Tree 12 := .close 8 0x21988296928691828632813292718690
private theorem box12112_20_gram499_checked : box12112_20_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram499_run (by decide +kernel)

private def box12112_20_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram498_right.bind (run row12112Orientation.signs 12 0x619464838491439186909086918290829062813280328690))).map Grid.toRows)
private def box12112_20_gram500_run0 : Option (Grid 12) := box12112_20_gram500_run0Rows.map Grid.ofRows
private theorem box12112_20_gram500_run0_eq : (box12112_20_gram498_right.bind (run row12112Orientation.signs 12 0x619464838491439186909086918290829062813280328690)) = box12112_20_gram500_run0 := by decide +kernel

private theorem box12112_20_gram500_run : box12112_20_gram498_right.bind (run row12112Orientation.signs 12 0x619464838491439186909086918290829062813280328690) = box12112_20_gram500_run0 :=
  box12112_20_gram500_run0_eq

def box12112_20_gram500 : Tree 12 := .close 12 0x619464838491439186909086918290829062813280328690
private theorem box12112_20_gram500_checked : box12112_20_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram500_run (by decide +kernel)

def box12112_20_gram498 : Tree 12 := .split 69 0x928680639182906290718690928680639062869092869062869092868063918286909063806393629271907186909286906380639182936292719071869092869063806391829362927186909286906380639182936286909286906380639362927190718690906391829362927190719286806391828632869061309286867390639362863276326032 2 8 (-81674856769581) box12112_20_gram499 box12112_20_gram500
private theorem box12112_20_gram498_checked : box12112_20_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram497_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram498_run box12112_20_gram498_left_eq box12112_20_gram498_right_eq box12112_20_gram499_checked box12112_20_gram500_checked

private def box12112_20_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram497_right.bind (run row12112Orientation.signs 4 0x6130867376326032))).map Grid.toRows)
private def box12112_20_gram501_run0 : Option (Grid 12) := box12112_20_gram501_run0Rows.map Grid.ofRows
private theorem box12112_20_gram501_run0_eq : (box12112_20_gram497_right.bind (run row12112Orientation.signs 4 0x6130867376326032)) = box12112_20_gram501_run0 := by decide +kernel

private theorem box12112_20_gram501_run : box12112_20_gram497_right.bind (run row12112Orientation.signs 4 0x6130867376326032) = box12112_20_gram501_run0 :=
  box12112_20_gram501_run0_eq

private def box12112_20_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram501_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram501_left : Option (Grid 12) := box12112_20_gram501_leftRows.map Grid.ofRows
private theorem box12112_20_gram501_left_eq : splitChild? row12112Orientation.signs box12112_20_gram501_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram501_left := by decide +kernel

private def box12112_20_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram501_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram501_right : Option (Grid 12) := box12112_20_gram501_rightRows.map Grid.ofRows
private theorem box12112_20_gram501_right_eq : splitChild? row12112Orientation.signs box12112_20_gram501_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram501_right := by decide +kernel

private def box12112_20_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram501_left.bind (run row12112Orientation.signs 12 0x619464838491439186909182908290629286863281328032))).map Grid.toRows)
private def box12112_20_gram502_run0 : Option (Grid 12) := box12112_20_gram502_run0Rows.map Grid.ofRows
private theorem box12112_20_gram502_run0_eq : (box12112_20_gram501_left.bind (run row12112Orientation.signs 12 0x619464838491439186909182908290629286863281328032)) = box12112_20_gram502_run0 := by decide +kernel

private theorem box12112_20_gram502_run : box12112_20_gram501_left.bind (run row12112Orientation.signs 12 0x619464838491439186909182908290629286863281328032) = box12112_20_gram502_run0 :=
  box12112_20_gram502_run0_eq

def box12112_20_gram502 : Tree 12 := .close 12 0x619464838491439186909182908290629286863281328032
private theorem box12112_20_gram502_checked : box12112_20_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram502_run (by decide +kernel)

private def box12112_20_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram501_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132))).map Grid.toRows)
private def box12112_20_gram503_run0 : Option (Grid 12) := box12112_20_gram503_run0Rows.map Grid.ofRows
private theorem box12112_20_gram503_run0_eq : (box12112_20_gram501_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132)) = box12112_20_gram503_run0 := by decide +kernel

private theorem box12112_20_gram503_run : box12112_20_gram501_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132) = box12112_20_gram503_run0 :=
  box12112_20_gram503_run0_eq

def box12112_20_gram503 : Tree 12 := .close 18 0x436264324281425184314321431054969571752140214285728371836582518286328132
private theorem box12112_20_gram503_checked : box12112_20_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram503_run (by decide +kernel)

def box12112_20_gram501 : Tree 12 := .split 4 0x6130867376326032 2 8 (-81674856769581) box12112_20_gram502 box12112_20_gram503
private theorem box12112_20_gram501_checked : box12112_20_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram497_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram501_run box12112_20_gram501_left_eq box12112_20_gram501_right_eq box12112_20_gram502_checked box12112_20_gram503_checked

def box12112_20_gram497 : Tree 12 := .split 13 0x9271907171839182813281737132703290217283918381328032 3 6 (-18015052854776) box12112_20_gram498 box12112_20_gram501
private theorem box12112_20_gram497_checked : box12112_20_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram497_run box12112_20_gram497_left_eq box12112_20_gram497_right_eq box12112_20_gram498_checked box12112_20_gram501_checked

def box12112_20_gram495 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-93128684350647) box12112_20_gram496 box12112_20_gram497
private theorem box12112_20_gram495_checked : box12112_20_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram495_run box12112_20_gram495_left_eq box12112_20_gram495_right_eq box12112_20_gram496_checked box12112_20_gram497_checked

private def box12112_20_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram494_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_20_gram504_run0 : Option (Grid 12) := box12112_20_gram504_run0Rows.map Grid.ofRows
private theorem box12112_20_gram504_run0_eq : (box12112_20_gram494_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_20_gram504_run0 := by decide +kernel

private theorem box12112_20_gram504_run : box12112_20_gram494_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_20_gram504_run0 :=
  box12112_20_gram504_run0_eq

private def box12112_20_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram504_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram504_left : Option (Grid 12) := box12112_20_gram504_leftRows.map Grid.ofRows
private theorem box12112_20_gram504_left_eq : splitChild? row12112Orientation.signs box12112_20_gram504_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram504_left := by decide +kernel

private def box12112_20_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram504_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram504_right : Option (Grid 12) := box12112_20_gram504_rightRows.map Grid.ofRows
private theorem box12112_20_gram504_right_eq : splitChild? row12112Orientation.signs box12112_20_gram504_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram504_right := by decide +kernel

private def box12112_20_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram504_left.bind (run row12112Orientation.signs 7 0x9271902172857521728386328132))).map Grid.toRows)
private def box12112_20_gram505_run0 : Option (Grid 12) := box12112_20_gram505_run0Rows.map Grid.ofRows
private theorem box12112_20_gram505_run0_eq : (box12112_20_gram504_left.bind (run row12112Orientation.signs 7 0x9271902172857521728386328132)) = box12112_20_gram505_run0 := by decide +kernel

private theorem box12112_20_gram505_run : box12112_20_gram504_left.bind (run row12112Orientation.signs 7 0x9271902172857521728386328132) = box12112_20_gram505_run0 :=
  box12112_20_gram505_run0_eq

private def box12112_20_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram505_run0 0 0 3 6 (5719764312897) false).map Grid.toRows)
private def box12112_20_gram505_left : Option (Grid 12) := box12112_20_gram505_leftRows.map Grid.ofRows
private theorem box12112_20_gram505_left_eq : splitChild? row12112Orientation.signs box12112_20_gram505_run0 0 0 3 6 (5719764312897) false = box12112_20_gram505_left := by decide +kernel

private def box12112_20_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram505_run0 0 0 3 6 (5719764312897) true).map Grid.toRows)
private def box12112_20_gram505_right : Option (Grid 12) := box12112_20_gram505_rightRows.map Grid.ofRows
private theorem box12112_20_gram505_right_eq : splitChild? row12112Orientation.signs box12112_20_gram505_run0 0 0 3 6 (5719764312897) true = box12112_20_gram505_right := by decide +kernel

private def box12112_20_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram505_left.bind (run row12112Orientation.signs 23 0x80969065806386929582658290528632829692868690956292719071903191838673706393628632763265326032))).map Grid.toRows)
private def box12112_20_gram506_run0 : Option (Grid 12) := box12112_20_gram506_run0Rows.map Grid.ofRows
private theorem box12112_20_gram506_run0_eq : (box12112_20_gram505_left.bind (run row12112Orientation.signs 23 0x80969065806386929582658290528632829692868690956292719071903191838673706393628632763265326032)) = box12112_20_gram506_run0 := by decide +kernel

private theorem box12112_20_gram506_run : box12112_20_gram505_left.bind (run row12112Orientation.signs 23 0x80969065806386929582658290528632829692868690956292719071903191838673706393628632763265326032) = box12112_20_gram506_run0 :=
  box12112_20_gram506_run0_eq

def box12112_20_gram506 : Tree 12 := .close 23 0x80969065806386929582658290528632829692868690956292719071903191838673706393628632763265326032
private theorem box12112_20_gram506_checked : box12112_20_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram506_run (by decide +kernel)

private def box12112_20_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram505_right.bind (run row12112Orientation.signs 12 0x869090717063927176839183867390639362613260326130))).map Grid.toRows)
private def box12112_20_gram507_run0 : Option (Grid 12) := box12112_20_gram507_run0Rows.map Grid.ofRows
private theorem box12112_20_gram507_run0_eq : (box12112_20_gram505_right.bind (run row12112Orientation.signs 12 0x869090717063927176839183867390639362613260326130)) = box12112_20_gram507_run0 := by decide +kernel

private theorem box12112_20_gram507_run : box12112_20_gram505_right.bind (run row12112Orientation.signs 12 0x869090717063927176839183867390639362613260326130) = box12112_20_gram507_run0 :=
  box12112_20_gram507_run0_eq

private def box12112_20_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram507_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram507_left : Option (Grid 12) := box12112_20_gram507_leftRows.map Grid.ofRows
private theorem box12112_20_gram507_left_eq : splitChild? row12112Orientation.signs box12112_20_gram507_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram507_left := by decide +kernel

private def box12112_20_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram507_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram507_right : Option (Grid 12) := box12112_20_gram507_rightRows.map Grid.ofRows
private theorem box12112_20_gram507_right_eq : splitChild? row12112Orientation.signs box12112_20_gram507_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram507_right := by decide +kernel

private def box12112_20_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram507_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_20_gram508_run0 : Option (Grid 12) := box12112_20_gram508_run0Rows.map Grid.ofRows
private theorem box12112_20_gram508_run0_eq : (box12112_20_gram507_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_20_gram508_run0 := by decide +kernel

private theorem box12112_20_gram508_run : box12112_20_gram507_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_20_gram508_run0 :=
  box12112_20_gram508_run0_eq

def box12112_20_gram508 : Tree 12 := .close 3 0x829692868632
private theorem box12112_20_gram508_checked : box12112_20_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram508_run (by decide +kernel)

private def box12112_20_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram507_right.bind (run row12112Orientation.signs 32 0x6194648384914321869042109183816380639382936243919271907190314031869092869065918390638063958265825082936243918690928690318690918390639382936292868132))).map Grid.toRows)
private def box12112_20_gram509_run0 : Option (Grid 12) := box12112_20_gram509_run0Rows.map Grid.ofRows
private theorem box12112_20_gram509_run0_eq : (box12112_20_gram507_right.bind (run row12112Orientation.signs 32 0x6194648384914321869042109183816380639382936243919271907190314031869092869065918390638063958265825082936243918690928690318690918390639382936292868132)) = box12112_20_gram509_run0 := by decide +kernel

private def box12112_20_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram509_run0.bind (run row12112Orientation.signs 5 0x61946483849143218690))).map Grid.toRows)
private def box12112_20_gram509_run32 : Option (Grid 12) := box12112_20_gram509_run32Rows.map Grid.ofRows
private theorem box12112_20_gram509_run32_eq : (box12112_20_gram509_run0.bind (run row12112Orientation.signs 5 0x61946483849143218690)) = box12112_20_gram509_run32 := by decide +kernel

private theorem box12112_20_gram509_run : box12112_20_gram507_right.bind (run row12112Orientation.signs 37 0x6194648384914321869042109183816380639382936243919271907190314031869092869065918390638063958265825082936243918690928690318690918390639382936292868132) = box12112_20_gram509_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6194648384914321869042109183816380639382936243919271907190314031869092869065918390638063958265825082936243918690928690318690918390639382936292868132 box12112_20_gram509_run0_eq (box12112_20_gram509_run32_eq)

def box12112_20_gram509 : Tree 12 := .close 37 0x6194648384914321869042109183816380639382936243919271907190314031869092869065918390638063958265825082936243918690928690318690918390639382936292868132
private theorem box12112_20_gram509_checked : box12112_20_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram507_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram509_run (by decide +kernel)

def box12112_20_gram507 : Tree 12 := .split 12 0x869090717063927176839183867390639362613260326130 2 8 (-104582511931713) box12112_20_gram508 box12112_20_gram509
private theorem box12112_20_gram507_checked : box12112_20_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram505_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram507_run box12112_20_gram507_left_eq box12112_20_gram507_right_eq box12112_20_gram508_checked box12112_20_gram509_checked

def box12112_20_gram505 : Tree 12 := .split 7 0x9271902172857521728386328132 3 6 (5719764312897) box12112_20_gram506 box12112_20_gram507
private theorem box12112_20_gram505_checked : box12112_20_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram505_run box12112_20_gram505_left_eq box12112_20_gram505_right_eq box12112_20_gram506_checked box12112_20_gram507_checked

private def box12112_20_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram504_right.bind (run row12112Orientation.signs 3 0x927181328032))).map Grid.toRows)
private def box12112_20_gram510_run0 : Option (Grid 12) := box12112_20_gram510_run0Rows.map Grid.ofRows
private theorem box12112_20_gram510_run0_eq : (box12112_20_gram504_right.bind (run row12112Orientation.signs 3 0x927181328032)) = box12112_20_gram510_run0 := by decide +kernel

private theorem box12112_20_gram510_run : box12112_20_gram504_right.bind (run row12112Orientation.signs 3 0x927181328032) = box12112_20_gram510_run0 :=
  box12112_20_gram510_run0_eq

private def box12112_20_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram510_run0 0 0 3 6 (5719764312897) false).map Grid.toRows)
private def box12112_20_gram510_left : Option (Grid 12) := box12112_20_gram510_leftRows.map Grid.ofRows
private theorem box12112_20_gram510_left_eq : splitChild? row12112Orientation.signs box12112_20_gram510_run0 0 0 3 6 (5719764312897) false = box12112_20_gram510_left := by decide +kernel

private def box12112_20_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram510_run0 0 0 3 6 (5719764312897) true).map Grid.toRows)
private def box12112_20_gram510_right : Option (Grid 12) := box12112_20_gram510_rightRows.map Grid.ofRows
private theorem box12112_20_gram510_right_eq : splitChild? row12112Orientation.signs box12112_20_gram510_run0 0 0 3 6 (5719764312897) true = box12112_20_gram510_right := by decide +kernel

private def box12112_20_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram510_left.bind (run row12112Orientation.signs 18 0x9063936292719071918393629271706390217683918372639362b1628632613260326130))).map Grid.toRows)
private def box12112_20_gram511_run0 : Option (Grid 12) := box12112_20_gram511_run0Rows.map Grid.ofRows
private theorem box12112_20_gram511_run0_eq : (box12112_20_gram510_left.bind (run row12112Orientation.signs 18 0x9063936292719071918393629271706390217683918372639362b1628632613260326130)) = box12112_20_gram511_run0 := by decide +kernel

private theorem box12112_20_gram511_run : box12112_20_gram510_left.bind (run row12112Orientation.signs 18 0x9063936292719071918393629271706390217683918372639362b1628632613260326130) = box12112_20_gram511_run0 :=
  box12112_20_gram511_run0_eq

private def box12112_20_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram511_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram511_left : Option (Grid 12) := box12112_20_gram511_leftRows.map Grid.ofRows
private theorem box12112_20_gram511_left_eq : splitChild? row12112Orientation.signs box12112_20_gram511_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram511_left := by decide +kernel

private def box12112_20_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram511_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram511_right : Option (Grid 12) := box12112_20_gram511_rightRows.map Grid.ofRows
private theorem box12112_20_gram511_right_eq : splitChild? row12112Orientation.signs box12112_20_gram511_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram511_right := by decide +kernel

private def box12112_20_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram511_left.bind (run row12112Orientation.signs 32 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263906380639382b372927190718690b263906393829182b3729362927190719286b27676837183b263806391825182863265328132703286908130728353828032))).map Grid.toRows)
private def box12112_20_gram512_run0 : Option (Grid 12) := box12112_20_gram512_run0Rows.map Grid.ofRows
private theorem box12112_20_gram512_run0_eq : (box12112_20_gram511_left.bind (run row12112Orientation.signs 32 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263906380639382b372927190718690b263906393829182b3729362927190719286b27676837183b263806391825182863265328132703286908130728353828032)) = box12112_20_gram512_run0 := by decide +kernel

private def box12112_20_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram512_run0.bind (run row12112Orientation.signs 32 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263))).map Grid.toRows)
private def box12112_20_gram512_run32 : Option (Grid 12) := box12112_20_gram512_run32Rows.map Grid.ofRows
private theorem box12112_20_gram512_run32_eq : (box12112_20_gram512_run0.bind (run row12112Orientation.signs 32 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263)) = box12112_20_gram512_run32 := by decide +kernel

private def box12112_20_gram512_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram512_run32.bind (run row12112Orientation.signs 32 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063))).map Grid.toRows)
private def box12112_20_gram512_run64 : Option (Grid 12) := box12112_20_gram512_run64Rows.map Grid.ofRows
private theorem box12112_20_gram512_run64_eq : (box12112_20_gram512_run32.bind (run row12112Orientation.signs 32 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063)) = box12112_20_gram512_run64 := by decide +kernel

private def box12112_20_gram512_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram512_run64.bind (run row12112Orientation.signs 2 0xb142b432))).map Grid.toRows)
private def box12112_20_gram512_run96 : Option (Grid 12) := box12112_20_gram512_run96Rows.map Grid.ofRows
private theorem box12112_20_gram512_run96_eq : (box12112_20_gram512_run64.bind (run row12112Orientation.signs 2 0xb142b432)) = box12112_20_gram512_run96 := by decide +kernel

private theorem box12112_20_gram512_run : box12112_20_gram511_left.bind (run row12112Orientation.signs 98 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263906380639382b372927190718690b263906393829182b3729362927190719286b27676837183b263806391825182863265328132703286908130728353828032) = box12112_20_gram512_run96 :=
  run_from_eq row12112Orientation.signs 32 66 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263906380639382b372927190718690b263906393829182b3729362927190719286b27676837183b263806391825182863265328132703286908130728353828032 box12112_20_gram512_run0_eq (run_from_eq row12112Orientation.signs 32 34 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263 box12112_20_gram512_run32_eq (run_from_eq row12112Orientation.signs 32 2 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063 box12112_20_gram512_run64_eq (box12112_20_gram512_run96_eq)))

def box12112_20_gram512 : Tree 12 := .close 98 0xb142b43242b142a1a251432151baa1b642969286b1a5a1946194a6b3b563a653a98265829182b372b17243819271a251a821a32186906480a3b79286a194b26390638063a9829182b3729362a352849192719071a251a82186909286a194b26390638063a9829182b3729362a25186909286a194b26390638063b372936286909286b263906380639382b372927190718690b263906393829182b3729362927190719286b27676837183b263806391825182863265328132703286908130728353828032
private theorem box12112_20_gram512_checked : box12112_20_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram511_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram512_run (by decide +kernel)

private def box12112_20_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram511_right.bind (run row12112Orientation.signs 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032))).map Grid.toRows)
private def box12112_20_gram513_run0 : Option (Grid 12) := box12112_20_gram513_run0Rows.map Grid.ofRows
private theorem box12112_20_gram513_run0_eq : (box12112_20_gram511_right.bind (run row12112Orientation.signs 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032)) = box12112_20_gram513_run0 := by decide +kernel

private theorem box12112_20_gram513_run : box12112_20_gram511_right.bind (run row12112Orientation.signs 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032) = box12112_20_gram513_run0 :=
  box12112_20_gram513_run0_eq

def box12112_20_gram513 : Tree 12 := .close 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032
private theorem box12112_20_gram513_checked : box12112_20_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram513_run (by decide +kernel)

def box12112_20_gram511 : Tree 12 := .split 18 0x9063936292719071918393629271706390217683918372639362b1628632613260326130 2 8 (-81674856769581) box12112_20_gram512 box12112_20_gram513
private theorem box12112_20_gram511_checked : box12112_20_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram511_run box12112_20_gram511_left_eq box12112_20_gram511_right_eq box12112_20_gram512_checked box12112_20_gram513_checked

private def box12112_20_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram510_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b3728173b263b372713272837263768386909063936292719071918370639362b16290217683b26372638652653260326130))).map Grid.toRows)
private def box12112_20_gram514_run0 : Option (Grid 12) := box12112_20_gram514_run0Rows.map Grid.ofRows
private theorem box12112_20_gram514_run0_eq : (box12112_20_gram510_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b3728173b263b372713272837263768386909063936292719071918370639362b16290217683b26372638652653260326130)) = box12112_20_gram514_run0 := by decide +kernel

private theorem box12112_20_gram514_run : box12112_20_gram510_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b3728173b263b372713272837263768386909063936292719071918370639362b16290217683b26372638652653260326130) = box12112_20_gram514_run0 :=
  box12112_20_gram514_run0_eq

private def box12112_20_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram514_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram514_left : Option (Grid 12) := box12112_20_gram514_leftRows.map Grid.ofRows
private theorem box12112_20_gram514_left_eq : splitChild? row12112Orientation.signs box12112_20_gram514_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram514_left := by decide +kernel

private def box12112_20_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram514_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram514_right : Option (Grid 12) := box12112_20_gram514_rightRows.map Grid.ofRows
private theorem box12112_20_gram514_right_eq : splitChild? row12112Orientation.signs box12112_20_gram514_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram514_right := by decide +kernel

private def box12112_20_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram514_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a194b2639182b372928672837183b26365825182b37286328132))).map Grid.toRows)
private def box12112_20_gram515_run0 : Option (Grid 12) := box12112_20_gram515_run0Rows.map Grid.ofRows
private theorem box12112_20_gram515_run0_eq : (box12112_20_gram514_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a194b2639182b372928672837183b26365825182b37286328132)) = box12112_20_gram515_run0 := by decide +kernel

private theorem box12112_20_gram515_run : box12112_20_gram514_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a194b2639182b372928672837183b26365825182b37286328132) = box12112_20_gram515_run0 :=
  box12112_20_gram515_run0_eq

private def box12112_20_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram515_run0 0 0 2 3 (95368239720732) false).map Grid.toRows)
private def box12112_20_gram515_left : Option (Grid 12) := box12112_20_gram515_leftRows.map Grid.ofRows
private theorem box12112_20_gram515_left_eq : splitChild? row12112Orientation.signs box12112_20_gram515_run0 0 0 2 3 (95368239720732) false = box12112_20_gram515_left := by decide +kernel

private def box12112_20_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram515_run0 0 0 2 3 (95368239720732) true).map Grid.toRows)
private def box12112_20_gram515_right : Option (Grid 12) := box12112_20_gram515_rightRows.map Grid.ofRows
private theorem box12112_20_gram515_right_eq : splitChild? row12112Orientation.signs box12112_20_gram515_run0 0 0 2 3 (95368239720732) true = box12112_20_gram515_right := by decide +kernel

private def box12112_20_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram515_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56353829182518281322130))).map Grid.toRows)
private def box12112_20_gram516_run0 : Option (Grid 12) := box12112_20_gram516_run0Rows.map Grid.ofRows
private theorem box12112_20_gram516_run0_eq : (box12112_20_gram515_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56353829182518281322130)) = box12112_20_gram516_run0 := by decide +kernel

private theorem box12112_20_gram516_run : box12112_20_gram515_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56353829182518281322130) = box12112_20_gram516_run0 :=
  box12112_20_gram516_run0_eq

def box12112_20_gram516 : Tree 12 := .close 11 0x21b7b1a5a19472837183b56353829182518281322130
private theorem box12112_20_gram516_checked : box12112_20_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram515_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram516_run (by decide +kernel)

private def box12112_20_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram515_right.bind (run row12112Orientation.signs 27 0x817371b2813272b1b27121303210b1a5a194728391837183b563b263a98253825182b372b172936265328132713251329271a2512130))).map Grid.toRows)
private def box12112_20_gram517_run0 : Option (Grid 12) := box12112_20_gram517_run0Rows.map Grid.ofRows
private theorem box12112_20_gram517_run0_eq : (box12112_20_gram515_right.bind (run row12112Orientation.signs 27 0x817371b2813272b1b27121303210b1a5a194728391837183b563b263a98253825182b372b172936265328132713251329271a2512130)) = box12112_20_gram517_run0 := by decide +kernel

private theorem box12112_20_gram517_run : box12112_20_gram515_right.bind (run row12112Orientation.signs 27 0x817371b2813272b1b27121303210b1a5a194728391837183b563b263a98253825182b372b172936265328132713251329271a2512130) = box12112_20_gram517_run0 :=
  box12112_20_gram517_run0_eq

def box12112_20_gram517 : Tree 12 := .close 27 0x817371b2813272b1b27121303210b1a5a194728391837183b563b263a98253825182b372b172936265328132713251329271a2512130
private theorem box12112_20_gram517_checked : box12112_20_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram515_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram517_run (by decide +kernel)

def box12112_20_gram515 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372a194b2639182b372928672837183b26365825182b37286328132 2 3 (95368239720732) box12112_20_gram516 box12112_20_gram517
private theorem box12112_20_gram515_checked : box12112_20_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram515_run box12112_20_gram515_left_eq box12112_20_gram515_right_eq box12112_20_gram516_checked box12112_20_gram517_checked

private def box12112_20_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram514_right.bind (run row12112Orientation.signs 31 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b17242514021b3875496928642857283b873b8639582658253825182b37286328132))).map Grid.toRows)
private def box12112_20_gram518_run0 : Option (Grid 12) := box12112_20_gram518_run0Rows.map Grid.ofRows
private theorem box12112_20_gram518_run0_eq : (box12112_20_gram514_right.bind (run row12112Orientation.signs 31 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b17242514021b3875496928642857283b873b8639582658253825182b37286328132)) = box12112_20_gram518_run0 := by decide +kernel

private theorem box12112_20_gram518_run : box12112_20_gram514_right.bind (run row12112Orientation.signs 31 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b17242514021b3875496928642857283b873b8639582658253825182b37286328132) = box12112_20_gram518_run0 :=
  box12112_20_gram518_run0_eq

def box12112_20_gram518 : Tree 12 := .close 31 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b17242514021b3875496928642857283b873b8639582658253825182b37286328132
private theorem box12112_20_gram518_checked : box12112_20_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram518_run (by decide +kernel)

def box12112_20_gram514 : Tree 12 := .split 30 0xb263b372b263b372b263b3728173b263b372713272837263768386909063936292719071918370639362b16290217683b26372638652653260326130 2 8 (-81674856769581) box12112_20_gram515 box12112_20_gram518
private theorem box12112_20_gram514_checked : box12112_20_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram514_run box12112_20_gram514_left_eq box12112_20_gram514_right_eq box12112_20_gram515_checked box12112_20_gram518_checked

def box12112_20_gram510 : Tree 12 := .split 3 0x927181328032 3 6 (5719764312897) box12112_20_gram511 box12112_20_gram514
private theorem box12112_20_gram510_checked : box12112_20_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram504_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram510_run box12112_20_gram510_left_eq box12112_20_gram510_right_eq box12112_20_gram511_checked box12112_20_gram514_checked

def box12112_20_gram504 : Tree 12 := .split 1 0x8673 2 8 (-93128684350647) box12112_20_gram505 box12112_20_gram510
private theorem box12112_20_gram504_checked : box12112_20_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram504_run box12112_20_gram504_left_eq box12112_20_gram504_right_eq box12112_20_gram505_checked box12112_20_gram510_checked

def box12112_20_gram494 : Tree 12 := .split 1 0x7283 3 6 (-6147644270939) box12112_20_gram495 box12112_20_gram504
private theorem box12112_20_gram494_checked : box12112_20_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram494_run box12112_20_gram494_left_eq box12112_20_gram494_right_eq box12112_20_gram495_checked box12112_20_gram504_checked

private def box12112_20_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram493_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132))).map Grid.toRows)
private def box12112_20_gram519_run0 : Option (Grid 12) := box12112_20_gram519_run0Rows.map Grid.ofRows
private theorem box12112_20_gram519_run0_eq : (box12112_20_gram493_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132)) = box12112_20_gram519_run0 := by decide +kernel

private theorem box12112_20_gram519_run : box12112_20_gram493_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132) = box12112_20_gram519_run0 :=
  box12112_20_gram519_run0_eq

def box12112_20_gram519 : Tree 12 := .close 7 0x4321438542855482842142858132
private theorem box12112_20_gram519_checked : box12112_20_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram519_run (by decide +kernel)

def box12112_20_gram493 : Tree 12 := .split 6 0x513250325120506365326032 2 8 (-70221029188515) box12112_20_gram494 box12112_20_gram519
private theorem box12112_20_gram493_checked : box12112_20_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram485_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram493_run box12112_20_gram493_left_eq box12112_20_gram493_right_eq box12112_20_gram494_checked box12112_20_gram519_checked

def box12112_20_gram485 : Tree 12 := .split 17 0x21304210321021303210213032102130321021303210213032102130321042532130 3 6 (-29882461438612) box12112_20_gram486 box12112_20_gram493
theorem box12112_20_gram485_checked : box12112_20_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram485_run box12112_20_gram485_left_eq box12112_20_gram485_right_eq box12112_20_gram486_checked box12112_20_gram493_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
