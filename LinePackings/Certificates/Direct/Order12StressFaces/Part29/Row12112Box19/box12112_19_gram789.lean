module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram713_right.bind (run row12112Orientation.signs 17 0x42103210213032102130321021303210213032106130213032104253603272302130))).map Grid.toRows)
private def box12112_19_gram789_run0 : Option (Grid 12) := box12112_19_gram789_run0Rows.map Grid.ofRows
private theorem box12112_19_gram789_run0_eq : (box12112_19_gram713_right.bind (run row12112Orientation.signs 17 0x42103210213032102130321021303210213032106130213032104253603272302130)) = box12112_19_gram789_run0 := by decide +kernel

private theorem box12112_19_gram789_run : box12112_19_gram713_right.bind (run row12112Orientation.signs 17 0x42103210213032102130321021303210213032106130213032104253603272302130) = box12112_19_gram789_run0 :=
  box12112_19_gram789_run0_eq

private def box12112_19_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram789_run0 0 0 3 6 (64748768660007) false).map Grid.toRows)
private def box12112_19_gram789_left : Option (Grid 12) := box12112_19_gram789_leftRows.map Grid.ofRows
private theorem box12112_19_gram789_left_eq : splitChild? row12112Orientation.signs box12112_19_gram789_run0 0 0 3 6 (64748768660007) false = box12112_19_gram789_left := by decide +kernel

private def box12112_19_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram789_run0 0 0 3 6 (64748768660007) true).map Grid.toRows)
private def box12112_19_gram789_right : Option (Grid 12) := box12112_19_gram789_rightRows.map Grid.ofRows
private theorem box12112_19_gram789_right_eq : splitChild? row12112Orientation.signs box12112_19_gram789_run0 0 0 3 6 (64748768660007) true = box12112_19_gram789_right := by decide +kernel

private def box12112_19_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram789_left.bind (run row12112Orientation.signs 5 0x51325120506265326032))).map Grid.toRows)
private def box12112_19_gram790_run0 : Option (Grid 12) := box12112_19_gram790_run0Rows.map Grid.ofRows
private theorem box12112_19_gram790_run0_eq : (box12112_19_gram789_left.bind (run row12112Orientation.signs 5 0x51325120506265326032)) = box12112_19_gram790_run0 := by decide +kernel

private theorem box12112_19_gram790_run : box12112_19_gram789_left.bind (run row12112Orientation.signs 5 0x51325120506265326032) = box12112_19_gram790_run0 :=
  box12112_19_gram790_run0_eq

private def box12112_19_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram790_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram790_left : Option (Grid 12) := box12112_19_gram790_leftRows.map Grid.ofRows
private theorem box12112_19_gram790_left_eq : splitChild? row12112Orientation.signs box12112_19_gram790_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram790_left := by decide +kernel

private def box12112_19_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram790_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram790_right : Option (Grid 12) := box12112_19_gram790_rightRows.map Grid.ofRows
private theorem box12112_19_gram790_right_eq : splitChild? row12112Orientation.signs box12112_19_gram790_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram790_right := by decide +kernel

private def box12112_19_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram790_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram791_run0 : Option (Grid 12) := box12112_19_gram791_run0Rows.map Grid.ofRows
private theorem box12112_19_gram791_run0_eq : (box12112_19_gram790_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram791_run0 := by decide +kernel

private theorem box12112_19_gram791_run : box12112_19_gram790_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram791_run0 :=
  box12112_19_gram791_run0_eq

private def box12112_19_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram791_run0 0 0 3 6 (40959856402035) false).map Grid.toRows)
private def box12112_19_gram791_left : Option (Grid 12) := box12112_19_gram791_leftRows.map Grid.ofRows
private theorem box12112_19_gram791_left_eq : splitChild? row12112Orientation.signs box12112_19_gram791_run0 0 0 3 6 (40959856402035) false = box12112_19_gram791_left := by decide +kernel

private def box12112_19_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram791_run0 0 0 3 6 (40959856402035) true).map Grid.toRows)
private def box12112_19_gram791_right : Option (Grid 12) := box12112_19_gram791_rightRows.map Grid.ofRows
private theorem box12112_19_gram791_right_eq : splitChild? row12112Orientation.signs box12112_19_gram791_run0 0 0 3 6 (40959856402035) true = box12112_19_gram791_right := by decide +kernel

private def box12112_19_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram791_left.bind (run row12112Orientation.signs 3 0x902192717683))).map Grid.toRows)
private def box12112_19_gram792_run0 : Option (Grid 12) := box12112_19_gram792_run0Rows.map Grid.ofRows
private theorem box12112_19_gram792_run0_eq : (box12112_19_gram791_left.bind (run row12112Orientation.signs 3 0x902192717683)) = box12112_19_gram792_run0 := by decide +kernel

private theorem box12112_19_gram792_run : box12112_19_gram791_left.bind (run row12112Orientation.signs 3 0x902192717683) = box12112_19_gram792_run0 :=
  box12112_19_gram792_run0_eq

private def box12112_19_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram792_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram792_left : Option (Grid 12) := box12112_19_gram792_leftRows.map Grid.ofRows
private theorem box12112_19_gram792_left_eq : splitChild? row12112Orientation.signs box12112_19_gram792_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram792_left := by decide +kernel

private def box12112_19_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram792_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram792_right : Option (Grid 12) := box12112_19_gram792_rightRows.map Grid.ofRows
private theorem box12112_19_gram792_right_eq : splitChild? row12112Orientation.signs box12112_19_gram792_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram792_right := by decide +kernel

private def box12112_19_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram792_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_19_gram793_run0 : Option (Grid 12) := box12112_19_gram793_run0Rows.map Grid.ofRows
private theorem box12112_19_gram793_run0_eq : (box12112_19_gram792_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_19_gram793_run0 := by decide +kernel

private theorem box12112_19_gram793_run : box12112_19_gram792_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_19_gram793_run0 :=
  box12112_19_gram793_run0_eq

private def box12112_19_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram793_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram793_left : Option (Grid 12) := box12112_19_gram793_leftRows.map Grid.ofRows
private theorem box12112_19_gram793_left_eq : splitChild? row12112Orientation.signs box12112_19_gram793_run0 0 0 3 6 (29065400273049) false = box12112_19_gram793_left := by decide +kernel

private def box12112_19_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram793_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram793_right : Option (Grid 12) := box12112_19_gram793_rightRows.map Grid.ofRows
private theorem box12112_19_gram793_right_eq : splitChild? row12112Orientation.signs box12112_19_gram793_run0 0 0 3 6 (29065400273049) true = box12112_19_gram793_right := by decide +kernel

private def box12112_19_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram793_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863261326032))).map Grid.toRows)
private def box12112_19_gram794_run0 : Option (Grid 12) := box12112_19_gram794_run0Rows.map Grid.ofRows
private theorem box12112_19_gram794_run0_eq : (box12112_19_gram793_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863261326032)) = box12112_19_gram794_run0 := by decide +kernel

private theorem box12112_19_gram794_run : box12112_19_gram793_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863261326032) = box12112_19_gram794_run0 :=
  box12112_19_gram794_run0_eq

private def box12112_19_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram794_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram794_left : Option (Grid 12) := box12112_19_gram794_leftRows.map Grid.ofRows
private theorem box12112_19_gram794_left_eq : splitChild? row12112Orientation.signs box12112_19_gram794_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram794_left := by decide +kernel

private def box12112_19_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram794_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram794_right : Option (Grid 12) := box12112_19_gram794_rightRows.map Grid.ofRows
private theorem box12112_19_gram794_right_eq : splitChild? row12112Orientation.signs box12112_19_gram794_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram794_right := by decide +kernel

private def box12112_19_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram794_left.bind (run row12112Orientation.signs 11 0x81968193918386929382936292719286728386328132))).map Grid.toRows)
private def box12112_19_gram795_run0 : Option (Grid 12) := box12112_19_gram795_run0Rows.map Grid.ofRows
private theorem box12112_19_gram795_run0_eq : (box12112_19_gram794_left.bind (run row12112Orientation.signs 11 0x81968193918386929382936292719286728386328132)) = box12112_19_gram795_run0 := by decide +kernel

private theorem box12112_19_gram795_run : box12112_19_gram794_left.bind (run row12112Orientation.signs 11 0x81968193918386929382936292719286728386328132) = box12112_19_gram795_run0 :=
  box12112_19_gram795_run0_eq

def box12112_19_gram795 : Tree 12 := .close 11 0x81968193918386929382936292719286728386328132
private theorem box12112_19_gram795_checked : box12112_19_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram794_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram795_run (by decide +kernel)

private def box12112_19_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram794_right.bind (run row12112Orientation.signs 2 0x86909071))).map Grid.toRows)
private def box12112_19_gram796_run0 : Option (Grid 12) := box12112_19_gram796_run0Rows.map Grid.ofRows
private theorem box12112_19_gram796_run0_eq : (box12112_19_gram794_right.bind (run row12112Orientation.signs 2 0x86909071)) = box12112_19_gram796_run0 := by decide +kernel

private theorem box12112_19_gram796_run : box12112_19_gram794_right.bind (run row12112Orientation.signs 2 0x86909071) = box12112_19_gram796_run0 :=
  box12112_19_gram796_run0_eq

private def box12112_19_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram796_run0 0 0 2 3 (95050108276024) false).map Grid.toRows)
private def box12112_19_gram796_left : Option (Grid 12) := box12112_19_gram796_leftRows.map Grid.ofRows
private theorem box12112_19_gram796_left_eq : splitChild? row12112Orientation.signs box12112_19_gram796_run0 0 0 2 3 (95050108276024) false = box12112_19_gram796_left := by decide +kernel

private def box12112_19_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram796_run0 0 0 2 3 (95050108276024) true).map Grid.toRows)
private def box12112_19_gram796_right : Option (Grid 12) := box12112_19_gram796_rightRows.map Grid.ofRows
private theorem box12112_19_gram796_right_eq : splitChild? row12112Orientation.signs box12112_19_gram796_run0 0 0 2 3 (95050108276024) true = box12112_19_gram796_right := by decide +kernel

private def box12112_19_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram796_left.bind (run row12112Orientation.signs 17 0x61946483845343218690439191838163806342535382936290628632813261326032))).map Grid.toRows)
private def box12112_19_gram797_run0 : Option (Grid 12) := box12112_19_gram797_run0Rows.map Grid.ofRows
private theorem box12112_19_gram797_run0_eq : (box12112_19_gram796_left.bind (run row12112Orientation.signs 17 0x61946483845343218690439191838163806342535382936290628632813261326032)) = box12112_19_gram797_run0 := by decide +kernel

private theorem box12112_19_gram797_run : box12112_19_gram796_left.bind (run row12112Orientation.signs 17 0x61946483845343218690439191838163806342535382936290628632813261326032) = box12112_19_gram797_run0 :=
  box12112_19_gram797_run0_eq

def box12112_19_gram797 : Tree 12 := .close 17 0x61946483845343218690439191838163806342535382936290628632813261326032
private theorem box12112_19_gram797_checked : box12112_19_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram796_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram797_run (by decide +kernel)

private def box12112_19_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram796_right.bind (run row12112Orientation.signs 14 0x31988196918381639362813261328690321092869062863260322130))).map Grid.toRows)
private def box12112_19_gram798_run0 : Option (Grid 12) := box12112_19_gram798_run0Rows.map Grid.ofRows
private theorem box12112_19_gram798_run0_eq : (box12112_19_gram796_right.bind (run row12112Orientation.signs 14 0x31988196918381639362813261328690321092869062863260322130)) = box12112_19_gram798_run0 := by decide +kernel

private theorem box12112_19_gram798_run : box12112_19_gram796_right.bind (run row12112Orientation.signs 14 0x31988196918381639362813261328690321092869062863260322130) = box12112_19_gram798_run0 :=
  box12112_19_gram798_run0_eq

def box12112_19_gram798 : Tree 12 := .close 14 0x31988196918381639362813261328690321092869062863260322130
private theorem box12112_19_gram798_checked : box12112_19_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram796_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram798_run (by decide +kernel)

def box12112_19_gram796 : Tree 12 := .split 2 0x86909071 2 3 (95050108276024) box12112_19_gram797 box12112_19_gram798
private theorem box12112_19_gram796_checked : box12112_19_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram794_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram796_run box12112_19_gram796_left_eq box12112_19_gram796_right_eq box12112_19_gram797_checked box12112_19_gram798_checked

def box12112_19_gram794 : Tree 12 := .split 12 0x869070639071768391838673706393629062863261326032 2 8 (-104195473702613) box12112_19_gram795 box12112_19_gram796
private theorem box12112_19_gram794_checked : box12112_19_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram793_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram794_run box12112_19_gram794_left_eq box12112_19_gram794_right_eq box12112_19_gram795_checked box12112_19_gram796_checked

private def box12112_19_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram793_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_19_gram799_run0 : Option (Grid 12) := box12112_19_gram799_run0Rows.map Grid.ofRows
private theorem box12112_19_gram799_run0_eq : (box12112_19_gram793_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_19_gram799_run0 := by decide +kernel

private theorem box12112_19_gram799_run : box12112_19_gram793_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_19_gram799_run0 :=
  box12112_19_gram799_run0_eq

private def box12112_19_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram799_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram799_left : Option (Grid 12) := box12112_19_gram799_leftRows.map Grid.ofRows
private theorem box12112_19_gram799_left_eq : splitChild? row12112Orientation.signs box12112_19_gram799_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram799_left := by decide +kernel

private def box12112_19_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram799_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram799_right : Option (Grid 12) := box12112_19_gram799_rightRows.map Grid.ofRows
private theorem box12112_19_gram799_right_eq : splitChild? row12112Orientation.signs box12112_19_gram799_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram799_right := by decide +kernel

private def box12112_19_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram799_left.bind (run row12112Orientation.signs 23 0x81966194819364839362849143918690928681939183869293829362906292719071928672839183718386328132))).map Grid.toRows)
private def box12112_19_gram800_run0 : Option (Grid 12) := box12112_19_gram800_run0Rows.map Grid.ofRows
private theorem box12112_19_gram800_run0_eq : (box12112_19_gram799_left.bind (run row12112Orientation.signs 23 0x81966194819364839362849143918690928681939183869293829362906292719071928672839183718386328132)) = box12112_19_gram800_run0 := by decide +kernel

private theorem box12112_19_gram800_run : box12112_19_gram799_left.bind (run row12112Orientation.signs 23 0x81966194819364839362849143918690928681939183869293829362906292719071928672839183718386328132) = box12112_19_gram800_run0 :=
  box12112_19_gram800_run0_eq

def box12112_19_gram800 : Tree 12 := .close 23 0x81966194819364839362849143918690928681939183869293829362906292719071928672839183718386328132
private theorem box12112_19_gram800_checked : box12112_19_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram799_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram800_run (by decide +kernel)

private theorem box12112_19_gram801_run : box12112_19_gram799_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram799_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram799_right

private def box12112_19_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram799_right 0 0 2 3 (95050108276024) false).map Grid.toRows)
private def box12112_19_gram801_left : Option (Grid 12) := box12112_19_gram801_leftRows.map Grid.ofRows
private theorem box12112_19_gram801_left_eq : splitChild? row12112Orientation.signs box12112_19_gram799_right 0 0 2 3 (95050108276024) false = box12112_19_gram801_left := by decide +kernel

private def box12112_19_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram799_right 0 0 2 3 (95050108276024) true).map Grid.toRows)
private def box12112_19_gram801_right : Option (Grid 12) := box12112_19_gram801_rightRows.map Grid.ofRows
private theorem box12112_19_gram801_right_eq : splitChild? row12112Orientation.signs box12112_19_gram799_right 0 0 2 3 (95050108276024) true = box12112_19_gram801_right := by decide +kernel

private def box12112_19_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram801_left.bind (run row12112Orientation.signs 16 0x6194648164808453813243919183816380635382936286328132613260322130))).map Grid.toRows)
private def box12112_19_gram802_run0 : Option (Grid 12) := box12112_19_gram802_run0Rows.map Grid.ofRows
private theorem box12112_19_gram802_run0_eq : (box12112_19_gram801_left.bind (run row12112Orientation.signs 16 0x6194648164808453813243919183816380635382936286328132613260322130)) = box12112_19_gram802_run0 := by decide +kernel

private theorem box12112_19_gram802_run : box12112_19_gram801_left.bind (run row12112Orientation.signs 16 0x6194648164808453813243919183816380635382936286328132613260322130) = box12112_19_gram802_run0 :=
  box12112_19_gram802_run0_eq

def box12112_19_gram802 : Tree 12 := .close 16 0x6194648164808453813243919183816380635382936286328132613260322130
private theorem box12112_19_gram802_checked : box12112_19_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram801_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram802_run (by decide +kernel)

private def box12112_19_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram801_right.bind (run row12112Orientation.signs 22 0x9641643061949183406393626432813261324031432142103210439142512130321091838132513260322130))).map Grid.toRows)
private def box12112_19_gram803_run0 : Option (Grid 12) := box12112_19_gram803_run0Rows.map Grid.ofRows
private theorem box12112_19_gram803_run0_eq : (box12112_19_gram801_right.bind (run row12112Orientation.signs 22 0x9641643061949183406393626432813261324031432142103210439142512130321091838132513260322130)) = box12112_19_gram803_run0 := by decide +kernel

private theorem box12112_19_gram803_run : box12112_19_gram801_right.bind (run row12112Orientation.signs 22 0x9641643061949183406393626432813261324031432142103210439142512130321091838132513260322130) = box12112_19_gram803_run0 :=
  box12112_19_gram803_run0_eq

def box12112_19_gram803 : Tree 12 := .close 22 0x9641643061949183406393626432813261324031432142103210439142512130321091838132513260322130
private theorem box12112_19_gram803_checked : box12112_19_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram801_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram803_run (by decide +kernel)

def box12112_19_gram801 : Tree 12 := .split 0 0x0 2 3 (95050108276024) box12112_19_gram802 box12112_19_gram803
private theorem box12112_19_gram801_checked : box12112_19_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram799_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram801_run box12112_19_gram801_left_eq box12112_19_gram801_right_eq box12112_19_gram802_checked box12112_19_gram803_checked

def box12112_19_gram799 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-104195473702613) box12112_19_gram800 box12112_19_gram801
private theorem box12112_19_gram799_checked : box12112_19_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram793_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram799_run box12112_19_gram799_left_eq box12112_19_gram799_right_eq box12112_19_gram800_checked box12112_19_gram801_checked

def box12112_19_gram793 : Tree 12 := .split 4 0x9271728386328132 3 6 (29065400273049) box12112_19_gram794 box12112_19_gram799
private theorem box12112_19_gram793_checked : box12112_19_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram792_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram793_run box12112_19_gram793_left_eq box12112_19_gram793_right_eq box12112_19_gram794_checked box12112_19_gram799_checked

private def box12112_19_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram792_right.bind (run row12112Orientation.signs 2 0x86528032))).map Grid.toRows)
private def box12112_19_gram804_run0 : Option (Grid 12) := box12112_19_gram804_run0Rows.map Grid.ofRows
private theorem box12112_19_gram804_run0_eq : (box12112_19_gram792_right.bind (run row12112Orientation.signs 2 0x86528032)) = box12112_19_gram804_run0 := by decide +kernel

private theorem box12112_19_gram804_run : box12112_19_gram792_right.bind (run row12112Orientation.signs 2 0x86528032) = box12112_19_gram804_run0 :=
  box12112_19_gram804_run0_eq

private def box12112_19_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram804_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram804_left : Option (Grid 12) := box12112_19_gram804_leftRows.map Grid.ofRows
private theorem box12112_19_gram804_left_eq : splitChild? row12112Orientation.signs box12112_19_gram804_run0 0 0 3 6 (29065400273049) false = box12112_19_gram804_left := by decide +kernel

private def box12112_19_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram804_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram804_right : Option (Grid 12) := box12112_19_gram804_rightRows.map Grid.ofRows
private theorem box12112_19_gram804_right_eq : splitChild? row12112Orientation.signs box12112_19_gram804_run0 0 0 3 6 (29065400273049) true = box12112_19_gram804_right := by decide +kernel

private def box12112_19_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram804_left.bind (run row12112Orientation.signs 12 0x72637683869090629071916370639362b162768361326032))).map Grid.toRows)
private def box12112_19_gram805_run0 : Option (Grid 12) := box12112_19_gram805_run0Rows.map Grid.ofRows
private theorem box12112_19_gram805_run0_eq : (box12112_19_gram804_left.bind (run row12112Orientation.signs 12 0x72637683869090629071916370639362b162768361326032)) = box12112_19_gram805_run0 := by decide +kernel

private theorem box12112_19_gram805_run : box12112_19_gram804_left.bind (run row12112Orientation.signs 12 0x72637683869090629071916370639362b162768361326032) = box12112_19_gram805_run0 :=
  box12112_19_gram805_run0_eq

private def box12112_19_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram805_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram805_left : Option (Grid 12) := box12112_19_gram805_leftRows.map Grid.ofRows
private theorem box12112_19_gram805_left_eq : splitChild? row12112Orientation.signs box12112_19_gram805_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram805_left := by decide +kernel

private def box12112_19_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram805_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram805_right : Option (Grid 12) := box12112_19_gram805_rightRows.map Grid.ofRows
private theorem box12112_19_gram805_right_eq : splitChild? row12112Orientation.signs box12112_19_gram805_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram805_right := by decide +kernel

private def box12112_19_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram805_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637283))).map Grid.toRows)
private def box12112_19_gram806_run0 : Option (Grid 12) := box12112_19_gram806_run0Rows.map Grid.ofRows
private theorem box12112_19_gram806_run0_eq : (box12112_19_gram805_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637283)) = box12112_19_gram806_run0 := by decide +kernel

private theorem box12112_19_gram806_run : box12112_19_gram805_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637283) = box12112_19_gram806_run0 :=
  box12112_19_gram806_run0_eq

private def box12112_19_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram806_run0 0 0 2 3 (95050108276024) false).map Grid.toRows)
private def box12112_19_gram806_left : Option (Grid 12) := box12112_19_gram806_leftRows.map Grid.ofRows
private theorem box12112_19_gram806_left_eq : splitChild? row12112Orientation.signs box12112_19_gram806_run0 0 0 2 3 (95050108276024) false = box12112_19_gram806_left := by decide +kernel

private def box12112_19_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram806_run0 0 0 2 3 (95050108276024) true).map Grid.toRows)
private def box12112_19_gram806_right : Option (Grid 12) := box12112_19_gram806_rightRows.map Grid.ofRows
private theorem box12112_19_gram806_right_eq : splitChild? row12112Orientation.signs box12112_19_gram806_run0 0 0 2 3 (95050108276024) true = box12112_19_gram806_right := by decide +kernel

private def box12112_19_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram806_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a19476b376837183b5636582538291825182b372b1728632653281327132613251322130))).map Grid.toRows)
private def box12112_19_gram807_run0 : Option (Grid 12) := box12112_19_gram807_run0Rows.map Grid.ofRows
private theorem box12112_19_gram807_run0_eq : (box12112_19_gram806_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a19476b376837183b5636582538291825182b372b1728632653281327132613251322130)) = box12112_19_gram807_run0 := by decide +kernel

private theorem box12112_19_gram807_run : box12112_19_gram806_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a19476b376837183b5636582538291825182b372b1728632653281327132613251322130) = box12112_19_gram807_run0 :=
  box12112_19_gram807_run0_eq

def box12112_19_gram807 : Tree 12 := .close 20 0x71b6b1a5a19476b376837183b5636582538291825182b372b1728632653281327132613251322130
private theorem box12112_19_gram807_checked : box12112_19_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram806_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram807_run (by decide +kernel)

private def box12112_19_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram806_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130))).map Grid.toRows)
private def box12112_19_gram808_run0 : Option (Grid 12) := box12112_19_gram808_run0Rows.map Grid.ofRows
private theorem box12112_19_gram808_run0_eq : (box12112_19_gram806_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130)) = box12112_19_gram808_run0 := by decide +kernel

private theorem box12112_19_gram808_run : box12112_19_gram806_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130) = box12112_19_gram808_run0 :=
  box12112_19_gram808_run0_eq

def box12112_19_gram808 : Tree 12 := .close 16 0x21b7b1a5a19472837183b5636582538291825182b37286326532813251322130
private theorem box12112_19_gram808_checked : box12112_19_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram806_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram808_run (by decide +kernel)

def box12112_19_gram806 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b2637283 2 3 (95050108276024) box12112_19_gram807 box12112_19_gram808
private theorem box12112_19_gram806_checked : box12112_19_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram805_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram806_run box12112_19_gram806_left_eq box12112_19_gram806_right_eq box12112_19_gram807_checked box12112_19_gram808_checked

private def box12112_19_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram805_right.bind (run row12112Orientation.signs 23 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b376428576836582518286328132))).map Grid.toRows)
private def box12112_19_gram809_run0 : Option (Grid 12) := box12112_19_gram809_run0Rows.map Grid.ofRows
private theorem box12112_19_gram809_run0_eq : (box12112_19_gram805_right.bind (run row12112Orientation.signs 23 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b376428576836582518286328132)) = box12112_19_gram809_run0 := by decide +kernel

private theorem box12112_19_gram809_run : box12112_19_gram805_right.bind (run row12112Orientation.signs 23 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b376428576836582518286328132) = box12112_19_gram809_run0 :=
  box12112_19_gram809_run0_eq

def box12112_19_gram809 : Tree 12 := .close 23 0xb142b432b1324281843143214310b387b1a5a194b863b563b263918240219286b376428576836582518286328132
private theorem box12112_19_gram809_checked : box12112_19_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram805_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram809_run (by decide +kernel)

def box12112_19_gram805 : Tree 12 := .split 12 0x72637683869090629071916370639362b162768361326032 2 8 (-81242858479229) box12112_19_gram806 box12112_19_gram809
private theorem box12112_19_gram805_checked : box12112_19_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram804_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram805_run box12112_19_gram805_left_eq box12112_19_gram805_right_eq box12112_19_gram806_checked box12112_19_gram809_checked

private def box12112_19_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram804_right.bind (run row12112Orientation.signs 14 0x7280726376838690706390629071b160768391637063936261326032))).map Grid.toRows)
private def box12112_19_gram810_run0 : Option (Grid 12) := box12112_19_gram810_run0Rows.map Grid.ofRows
private theorem box12112_19_gram810_run0_eq : (box12112_19_gram804_right.bind (run row12112Orientation.signs 14 0x7280726376838690706390629071b160768391637063936261326032)) = box12112_19_gram810_run0 := by decide +kernel

private theorem box12112_19_gram810_run : box12112_19_gram804_right.bind (run row12112Orientation.signs 14 0x7280726376838690706390629071b160768391637063936261326032) = box12112_19_gram810_run0 :=
  box12112_19_gram810_run0_eq

private def box12112_19_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram810_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram810_left : Option (Grid 12) := box12112_19_gram810_leftRows.map Grid.ofRows
private theorem box12112_19_gram810_left_eq : splitChild? row12112Orientation.signs box12112_19_gram810_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram810_left := by decide +kernel

private def box12112_19_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram810_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram810_right : Option (Grid 12) := box12112_19_gram810_rightRows.map Grid.ofRows
private theorem box12112_19_gram810_right_eq : splitChild? row12112Orientation.signs box12112_19_gram810_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram810_right := by decide +kernel

private def box12112_19_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram810_left.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2635382))).map Grid.toRows)
private def box12112_19_gram811_run0 : Option (Grid 12) := box12112_19_gram811_run0Rows.map Grid.ofRows
private theorem box12112_19_gram811_run0_eq : (box12112_19_gram810_left.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2635382)) = box12112_19_gram811_run0 := by decide +kernel

private theorem box12112_19_gram811_run : box12112_19_gram810_left.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2635382) = box12112_19_gram811_run0 :=
  box12112_19_gram811_run0_eq

private def box12112_19_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram811_run0 0 0 2 3 (95050108276024) false).map Grid.toRows)
private def box12112_19_gram811_left : Option (Grid 12) := box12112_19_gram811_leftRows.map Grid.ofRows
private theorem box12112_19_gram811_left_eq : splitChild? row12112Orientation.signs box12112_19_gram811_run0 0 0 2 3 (95050108276024) false = box12112_19_gram811_left := by decide +kernel

private def box12112_19_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram811_run0 0 0 2 3 (95050108276024) true).map Grid.toRows)
private def box12112_19_gram811_right : Option (Grid 12) := box12112_19_gram811_rightRows.map Grid.ofRows
private theorem box12112_19_gram811_right_eq : splitChild? row12112Orientation.signs box12112_19_gram811_run0 0 0 2 3 (95050108276024) true = box12112_19_gram811_right := by decide +kernel

private def box12112_19_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram811_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632813271322130))).map Grid.toRows)
private def box12112_19_gram812_run0 : Option (Grid 12) := box12112_19_gram812_run0Rows.map Grid.ofRows
private theorem box12112_19_gram812_run0_eq : (box12112_19_gram811_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632813271322130)) = box12112_19_gram812_run0 := by decide +kernel

private theorem box12112_19_gram812_run : box12112_19_gram811_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632813271322130) = box12112_19_gram812_run0 :=
  box12112_19_gram812_run0_eq

def box12112_19_gram812 : Tree 12 := .close 13 0xb1a5a194b5636582538291825182b372b1728632813271322130
private theorem box12112_19_gram812_checked : box12112_19_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram811_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram812_run (by decide +kernel)

private def box12112_19_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram811_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532b13281322130))).map Grid.toRows)
private def box12112_19_gram813_run0 : Option (Grid 12) := box12112_19_gram813_run0Rows.map Grid.ofRows
private theorem box12112_19_gram813_run0_eq : (box12112_19_gram811_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532b13281322130)) = box12112_19_gram813_run0 := by decide +kernel

private theorem box12112_19_gram813_run : box12112_19_gram811_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b263538291825182b3726532b13281322130) = box12112_19_gram813_run0 :=
  box12112_19_gram813_run0_eq

def box12112_19_gram813 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b263538291825182b3726532b13281322130
private theorem box12112_19_gram813_checked : box12112_19_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram811_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram813_run (by decide +kernel)

def box12112_19_gram811 : Tree 12 := .split 7 0xb263b372b263b3727283b2635382 2 3 (95050108276024) box12112_19_gram812 box12112_19_gram813
private theorem box12112_19_gram811_checked : box12112_19_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram810_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram811_run box12112_19_gram811_left_eq box12112_19_gram811_right_eq box12112_19_gram812_checked box12112_19_gram813_checked

private def box12112_19_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram810_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586428584656582518286328132))).map Grid.toRows)
private def box12112_19_gram814_run0 : Option (Grid 12) := box12112_19_gram814_run0Rows.map Grid.ofRows
private theorem box12112_19_gram814_run0_eq : (box12112_19_gram810_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586428584656582518286328132)) = box12112_19_gram814_run0 := by decide +kernel

private theorem box12112_19_gram814_run : box12112_19_gram810_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586428584656582518286328132) = box12112_19_gram814_run0 :=
  box12112_19_gram814_run0_eq

def box12112_19_gram814 : Tree 12 := .close 13 0x8142428184614251648054969586428584656582518286328132
private theorem box12112_19_gram814_checked : box12112_19_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram810_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram814_run (by decide +kernel)

def box12112_19_gram810 : Tree 12 := .split 14 0x7280726376838690706390629071b160768391637063936261326032 2 8 (-81242858479229) box12112_19_gram811 box12112_19_gram814
private theorem box12112_19_gram810_checked : box12112_19_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram804_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram810_run box12112_19_gram810_left_eq box12112_19_gram810_right_eq box12112_19_gram811_checked box12112_19_gram814_checked

def box12112_19_gram804 : Tree 12 := .split 2 0x86528032 3 6 (29065400273049) box12112_19_gram805 box12112_19_gram810
private theorem box12112_19_gram804_checked : box12112_19_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram792_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram804_run box12112_19_gram804_left_eq box12112_19_gram804_right_eq box12112_19_gram805_checked box12112_19_gram810_checked

def box12112_19_gram792 : Tree 12 := .split 3 0x902192717683 2 8 (-92719166090921) box12112_19_gram793 box12112_19_gram804
private theorem box12112_19_gram792_checked : box12112_19_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram791_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram792_run box12112_19_gram792_left_eq box12112_19_gram792_right_eq box12112_19_gram793_checked box12112_19_gram804_checked

private def box12112_19_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram791_right.bind (run row12112Orientation.signs 5 0x916393629271b1626132))).map Grid.toRows)
private def box12112_19_gram815_run0 : Option (Grid 12) := box12112_19_gram815_run0Rows.map Grid.ofRows
private theorem box12112_19_gram815_run0_eq : (box12112_19_gram791_right.bind (run row12112Orientation.signs 5 0x916393629271b1626132)) = box12112_19_gram815_run0 := by decide +kernel

private theorem box12112_19_gram815_run : box12112_19_gram791_right.bind (run row12112Orientation.signs 5 0x916393629271b1626132) = box12112_19_gram815_run0 :=
  box12112_19_gram815_run0_eq

private def box12112_19_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram815_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram815_left : Option (Grid 12) := box12112_19_gram815_leftRows.map Grid.ofRows
private theorem box12112_19_gram815_left_eq : splitChild? row12112Orientation.signs box12112_19_gram815_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram815_left := by decide +kernel

private def box12112_19_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram815_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram815_right : Option (Grid 12) := box12112_19_gram815_rightRows.map Grid.ofRows
private theorem box12112_19_gram815_right_eq : splitChild? row12112Orientation.signs box12112_19_gram815_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram815_right := by decide +kernel

private def box12112_19_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram815_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_19_gram816_run0 : Option (Grid 12) := box12112_19_gram816_run0Rows.map Grid.ofRows
private theorem box12112_19_gram816_run0_eq : (box12112_19_gram815_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_19_gram816_run0 := by decide +kernel

private theorem box12112_19_gram816_run : box12112_19_gram815_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_19_gram816_run0 :=
  box12112_19_gram816_run0_eq

private def box12112_19_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram816_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram816_left : Option (Grid 12) := box12112_19_gram816_leftRows.map Grid.ofRows
private theorem box12112_19_gram816_left_eq : splitChild? row12112Orientation.signs box12112_19_gram816_run0 0 0 3 6 (52854312531021) false = box12112_19_gram816_left := by decide +kernel

private def box12112_19_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram816_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram816_right : Option (Grid 12) := box12112_19_gram816_rightRows.map Grid.ofRows
private theorem box12112_19_gram816_right_eq : splitChild? row12112Orientation.signs box12112_19_gram816_run0 0 0 3 6 (52854312531021) true = box12112_19_gram816_right := by decide +kernel

private def box12112_19_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram816_left.bind (run row12112Orientation.signs 5 0x70637683936290626132))).map Grid.toRows)
private def box12112_19_gram817_run0 : Option (Grid 12) := box12112_19_gram817_run0Rows.map Grid.ofRows
private theorem box12112_19_gram817_run0_eq : (box12112_19_gram816_left.bind (run row12112Orientation.signs 5 0x70637683936290626132)) = box12112_19_gram817_run0 := by decide +kernel

private theorem box12112_19_gram817_run : box12112_19_gram816_left.bind (run row12112Orientation.signs 5 0x70637683936290626132) = box12112_19_gram817_run0 :=
  box12112_19_gram817_run0_eq

private def box12112_19_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram817_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram817_left : Option (Grid 12) := box12112_19_gram817_leftRows.map Grid.ofRows
private theorem box12112_19_gram817_left_eq : splitChild? row12112Orientation.signs box12112_19_gram817_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram817_left := by decide +kernel

private def box12112_19_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram817_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram817_right : Option (Grid 12) := box12112_19_gram817_rightRows.map Grid.ofRows
private theorem box12112_19_gram817_right_eq : splitChild? row12112Orientation.signs box12112_19_gram817_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram817_right := by decide +kernel

private def box12112_19_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram817_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_19_gram818_run0 : Option (Grid 12) := box12112_19_gram818_run0Rows.map Grid.ofRows
private theorem box12112_19_gram818_run0_eq : (box12112_19_gram817_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_19_gram818_run0 := by decide +kernel

private theorem box12112_19_gram818_run : box12112_19_gram817_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_19_gram818_run0 :=
  box12112_19_gram818_run0_eq

def box12112_19_gram818 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_19_gram818_checked : box12112_19_gram818.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram817_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram818_run (by decide +kernel)

private def box12112_19_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram817_right.bind (run row12112Orientation.signs 3 0x907191838132))).map Grid.toRows)
private def box12112_19_gram819_run0 : Option (Grid 12) := box12112_19_gram819_run0Rows.map Grid.ofRows
private theorem box12112_19_gram819_run0_eq : (box12112_19_gram817_right.bind (run row12112Orientation.signs 3 0x907191838132)) = box12112_19_gram819_run0 := by decide +kernel

private theorem box12112_19_gram819_run : box12112_19_gram817_right.bind (run row12112Orientation.signs 3 0x907191838132) = box12112_19_gram819_run0 :=
  box12112_19_gram819_run0_eq

private def box12112_19_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram819_run0 0 0 2 3 (95050108276024) false).map Grid.toRows)
private def box12112_19_gram819_left : Option (Grid 12) := box12112_19_gram819_leftRows.map Grid.ofRows
private theorem box12112_19_gram819_left_eq : splitChild? row12112Orientation.signs box12112_19_gram819_run0 0 0 2 3 (95050108276024) false = box12112_19_gram819_left := by decide +kernel

private def box12112_19_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram819_run0 0 0 2 3 (95050108276024) true).map Grid.toRows)
private def box12112_19_gram819_right : Option (Grid 12) := box12112_19_gram819_rightRows.map Grid.ofRows
private theorem box12112_19_gram819_right_eq : splitChild? row12112Orientation.signs box12112_19_gram819_run0 0 0 2 3 (95050108276024) true = box12112_19_gram819_right := by decide +kernel

private def box12112_19_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram819_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a194619464837183b5638453a9825182b372b132813292715461a2514321b376b276768372839183936281528632653251324391869042107285a1947583425353829162906281326132603275212130))).map Grid.toRows)
private def box12112_19_gram820_run0 : Option (Grid 12) := box12112_19_gram820_run0Rows.map Grid.ofRows
private theorem box12112_19_gram820_run0_eq : (box12112_19_gram819_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a194619464837183b5638453a9825182b372b132813292715461a2514321b376b276768372839183936281528632653251324391869042107285a1947583425353829162906281326132603275212130)) = box12112_19_gram820_run0 := by decide +kernel

private def box12112_19_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram820_run0.bind (run row12112Orientation.signs 10 0x71b6b1a5a194619464837183b5638453a9825182))).map Grid.toRows)
private def box12112_19_gram820_run32 : Option (Grid 12) := box12112_19_gram820_run32Rows.map Grid.ofRows
private theorem box12112_19_gram820_run32_eq : (box12112_19_gram820_run0.bind (run row12112Orientation.signs 10 0x71b6b1a5a194619464837183b5638453a9825182)) = box12112_19_gram820_run32 := by decide +kernel

private theorem box12112_19_gram820_run : box12112_19_gram819_left.bind (run row12112Orientation.signs 42 0x71b6b1a5a194619464837183b5638453a9825182b372b132813292715461a2514321b376b276768372839183936281528632653251324391869042107285a1947583425353829162906281326132603275212130) = box12112_19_gram820_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x71b6b1a5a194619464837183b5638453a9825182b372b132813292715461a2514321b376b276768372839183936281528632653251324391869042107285a1947583425353829162906281326132603275212130 box12112_19_gram820_run0_eq (box12112_19_gram820_run32_eq)

def box12112_19_gram820 : Tree 12 := .close 42 0x71b6b1a5a194619464837183b5638453a9825182b372b132813292715461a2514321b376b276768372839183936281528632653251324391869042107285a1947583425353829162906281326132603275212130
private theorem box12112_19_gram820_checked : box12112_19_gram820.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram819_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram820_run (by decide +kernel)

private def box12112_19_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram819_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143212130421032104391213091838132))).map Grid.toRows)
private def box12112_19_gram821_run0 : Option (Grid 12) := box12112_19_gram821_run0Rows.map Grid.ofRows
private theorem box12112_19_gram821_run0_eq : (box12112_19_gram819_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143212130421032104391213091838132)) = box12112_19_gram821_run0 := by decide +kernel

private theorem box12112_19_gram821_run : box12112_19_gram819_right.bind (run row12112Orientation.signs 15 0x916464304310406361326032403143212130421032104391213091838132) = box12112_19_gram821_run0 :=
  box12112_19_gram821_run0_eq

def box12112_19_gram821 : Tree 12 := .close 15 0x916464304310406361326032403143212130421032104391213091838132
private theorem box12112_19_gram821_checked : box12112_19_gram821.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram819_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram821_run (by decide +kernel)

def box12112_19_gram819 : Tree 12 := .split 3 0x907191838132 2 3 (95050108276024) box12112_19_gram820 box12112_19_gram821
private theorem box12112_19_gram819_checked : box12112_19_gram819.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram817_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram819_run box12112_19_gram819_left_eq box12112_19_gram819_right_eq box12112_19_gram820_checked box12112_19_gram821_checked

def box12112_19_gram817 : Tree 12 := .split 5 0x70637683936290626132 2 8 (-104195473702613) box12112_19_gram818 box12112_19_gram819
private theorem box12112_19_gram817_checked : box12112_19_gram817.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram816_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram817_run box12112_19_gram817_left_eq box12112_19_gram817_right_eq box12112_19_gram818_checked box12112_19_gram819_checked

private def box12112_19_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram816_right.bind (run row12112Orientation.signs 11 0x40314210439140319362439192719362916261326032))).map Grid.toRows)
private def box12112_19_gram822_run0 : Option (Grid 12) := box12112_19_gram822_run0Rows.map Grid.ofRows
private theorem box12112_19_gram822_run0_eq : (box12112_19_gram816_right.bind (run row12112Orientation.signs 11 0x40314210439140319362439192719362916261326032)) = box12112_19_gram822_run0 := by decide +kernel

private theorem box12112_19_gram822_run : box12112_19_gram816_right.bind (run row12112Orientation.signs 11 0x40314210439140319362439192719362916261326032) = box12112_19_gram822_run0 :=
  box12112_19_gram822_run0_eq

private def box12112_19_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram822_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram822_left : Option (Grid 12) := box12112_19_gram822_leftRows.map Grid.ofRows
private theorem box12112_19_gram822_left_eq : splitChild? row12112Orientation.signs box12112_19_gram822_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram822_left := by decide +kernel

private def box12112_19_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram822_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram822_right : Option (Grid 12) := box12112_19_gram822_rightRows.map Grid.ofRows
private theorem box12112_19_gram822_right_eq : splitChild? row12112Orientation.signs box12112_19_gram822_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram822_right := by decide +kernel

private def box12112_19_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram822_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_19_gram823_run0 : Option (Grid 12) := box12112_19_gram823_run0Rows.map Grid.ofRows
private theorem box12112_19_gram823_run0_eq : (box12112_19_gram822_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_19_gram823_run0 := by decide +kernel

private theorem box12112_19_gram823_run : box12112_19_gram822_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_19_gram823_run0 :=
  box12112_19_gram823_run0_eq

def box12112_19_gram823 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_19_gram823_checked : box12112_19_gram823.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram822_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram823_run (by decide +kernel)

private theorem box12112_19_gram824_run : box12112_19_gram822_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram822_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram822_right

private def box12112_19_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram822_right 0 0 2 3 (95050108276024) false).map Grid.toRows)
private def box12112_19_gram824_left : Option (Grid 12) := box12112_19_gram824_leftRows.map Grid.ofRows
private theorem box12112_19_gram824_left_eq : splitChild? row12112Orientation.signs box12112_19_gram822_right 0 0 2 3 (95050108276024) false = box12112_19_gram824_left := by decide +kernel

private def box12112_19_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram822_right 0 0 2 3 (95050108276024) true).map Grid.toRows)
private def box12112_19_gram824_right : Option (Grid 12) := box12112_19_gram824_rightRows.map Grid.ofRows
private theorem box12112_19_gram824_right_eq : splitChild? row12112Orientation.signs box12112_19_gram822_right 0 0 2 3 (95050108276024) true = box12112_19_gram824_right := by decide +kernel

private def box12112_19_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram824_left.bind (run row12112Orientation.signs 22 0x42b3b2634263b37243216430423042107283b2634063b37240314321421072857583b2634253538275212130))).map Grid.toRows)
private def box12112_19_gram825_run0 : Option (Grid 12) := box12112_19_gram825_run0Rows.map Grid.ofRows
private theorem box12112_19_gram825_run0_eq : (box12112_19_gram824_left.bind (run row12112Orientation.signs 22 0x42b3b2634263b37243216430423042107283b2634063b37240314321421072857583b2634253538275212130)) = box12112_19_gram825_run0 := by decide +kernel

private theorem box12112_19_gram825_run : box12112_19_gram824_left.bind (run row12112Orientation.signs 22 0x42b3b2634263b37243216430423042107283b2634063b37240314321421072857583b2634253538275212130) = box12112_19_gram825_run0 :=
  box12112_19_gram825_run0_eq

def box12112_19_gram825 : Tree 12 := .close 22 0x42b3b2634263b37243216430423042107283b2634063b37240314321421072857583b2634253538275212130
private theorem box12112_19_gram825_checked : box12112_19_gram825.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram824_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram825_run (by decide +kernel)

private def box12112_19_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram824_right.bind (run row12112Orientation.signs 23 0x91646432613242614321643042304210321061944063643261324251403143212130421032104253513260322130))).map Grid.toRows)
private def box12112_19_gram826_run0 : Option (Grid 12) := box12112_19_gram826_run0Rows.map Grid.ofRows
private theorem box12112_19_gram826_run0_eq : (box12112_19_gram824_right.bind (run row12112Orientation.signs 23 0x91646432613242614321643042304210321061944063643261324251403143212130421032104253513260322130)) = box12112_19_gram826_run0 := by decide +kernel

private theorem box12112_19_gram826_run : box12112_19_gram824_right.bind (run row12112Orientation.signs 23 0x91646432613242614321643042304210321061944063643261324251403143212130421032104253513260322130) = box12112_19_gram826_run0 :=
  box12112_19_gram826_run0_eq

def box12112_19_gram826 : Tree 12 := .close 23 0x91646432613242614321643042304210321061944063643261324251403143212130421032104253513260322130
private theorem box12112_19_gram826_checked : box12112_19_gram826.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram824_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram826_run (by decide +kernel)

def box12112_19_gram824 : Tree 12 := .split 0 0x0 2 3 (95050108276024) box12112_19_gram825 box12112_19_gram826
private theorem box12112_19_gram824_checked : box12112_19_gram824.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram822_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram824_run box12112_19_gram824_left_eq box12112_19_gram824_right_eq box12112_19_gram825_checked box12112_19_gram826_checked

def box12112_19_gram822 : Tree 12 := .split 11 0x40314210439140319362439192719362916261326032 2 8 (-104195473702613) box12112_19_gram823 box12112_19_gram824
private theorem box12112_19_gram822_checked : box12112_19_gram822.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram816_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram822_run box12112_19_gram822_left_eq box12112_19_gram822_right_eq box12112_19_gram823_checked box12112_19_gram824_checked

def box12112_19_gram816 : Tree 12 := .split 2 0x92717283 3 6 (52854312531021) box12112_19_gram817 box12112_19_gram822
private theorem box12112_19_gram816_checked : box12112_19_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram815_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram816_run box12112_19_gram816_left_eq box12112_19_gram816_right_eq box12112_19_gram817_checked box12112_19_gram822_checked

private def box12112_19_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram815_right.bind (run row12112Orientation.signs 2 0x42857683))).map Grid.toRows)
private def box12112_19_gram827_run0 : Option (Grid 12) := box12112_19_gram827_run0Rows.map Grid.ofRows
private theorem box12112_19_gram827_run0_eq : (box12112_19_gram815_right.bind (run row12112Orientation.signs 2 0x42857683)) = box12112_19_gram827_run0 := by decide +kernel

private theorem box12112_19_gram827_run : box12112_19_gram815_right.bind (run row12112Orientation.signs 2 0x42857683) = box12112_19_gram827_run0 :=
  box12112_19_gram827_run0_eq

private def box12112_19_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram827_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram827_left : Option (Grid 12) := box12112_19_gram827_leftRows.map Grid.ofRows
private theorem box12112_19_gram827_left_eq : splitChild? row12112Orientation.signs box12112_19_gram827_run0 0 0 3 6 (52854312531021) false = box12112_19_gram827_left := by decide +kernel

private def box12112_19_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram827_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram827_right : Option (Grid 12) := box12112_19_gram827_rightRows.map Grid.ofRows
private theorem box12112_19_gram827_right_eq : splitChild? row12112Orientation.signs box12112_19_gram827_run0 0 0 3 6 (52854312531021) true = box12112_19_gram827_right := by decide +kernel

private def box12112_19_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram827_left.bind (run row12112Orientation.signs 18 0xb263b37293629286b26380638632b3768673763292717283728072637063768361326032))).map Grid.toRows)
private def box12112_19_gram828_run0 : Option (Grid 12) := box12112_19_gram828_run0Rows.map Grid.ofRows
private theorem box12112_19_gram828_run0_eq : (box12112_19_gram827_left.bind (run row12112Orientation.signs 18 0xb263b37293629286b26380638632b3768673763292717283728072637063768361326032)) = box12112_19_gram828_run0 := by decide +kernel

private theorem box12112_19_gram828_run : box12112_19_gram827_left.bind (run row12112Orientation.signs 18 0xb263b37293629286b26380638632b3768673763292717283728072637063768361326032) = box12112_19_gram828_run0 :=
  box12112_19_gram828_run0_eq

private def box12112_19_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram828_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram828_left : Option (Grid 12) := box12112_19_gram828_leftRows.map Grid.ofRows
private theorem box12112_19_gram828_left_eq : splitChild? row12112Orientation.signs box12112_19_gram828_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram828_left := by decide +kernel

private def box12112_19_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram828_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram828_right : Option (Grid 12) := box12112_19_gram828_rightRows.map Grid.ofRows
private theorem box12112_19_gram828_right_eq : splitChild? row12112Orientation.signs box12112_19_gram828_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram828_right := by decide +kernel

private def box12112_19_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram828_left.bind (run row12112Orientation.signs 32 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372b172a152439151baa8b5b1a5a285b873b563b263a182b372b17293629271a251a8b5a19472837183b873b863b563b26365825382918251825082b37265328132))).map Grid.toRows)
private def box12112_19_gram829_run0 : Option (Grid 12) := box12112_19_gram829_run0Rows.map Grid.ofRows
private theorem box12112_19_gram829_run0_eq : (box12112_19_gram828_left.bind (run row12112Orientation.signs 32 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372b172a152439151baa8b5b1a5a285b873b563b263a182b372b17293629271a251a8b5a19472837183b873b863b563b26365825382918251825082b37265328132)) = box12112_19_gram829_run0 := by decide +kernel

private def box12112_19_gram829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram829_run0.bind (run row12112Orientation.signs 32 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372))).map Grid.toRows)
private def box12112_19_gram829_run32 : Option (Grid 12) := box12112_19_gram829_run32Rows.map Grid.ofRows
private theorem box12112_19_gram829_run32_eq : (box12112_19_gram829_run0.bind (run row12112Orientation.signs 32 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372)) = box12112_19_gram829_run32 := by decide +kernel

private def box12112_19_gram829_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram829_run32.bind (run row12112Orientation.signs 4 0x6194648184314321))).map Grid.toRows)
private def box12112_19_gram829_run64 : Option (Grid 12) := box12112_19_gram829_run64Rows.map Grid.ofRows
private theorem box12112_19_gram829_run64_eq : (box12112_19_gram829_run32.bind (run row12112Orientation.signs 4 0x6194648184314321)) = box12112_19_gram829_run64 := by decide +kernel

private theorem box12112_19_gram829_run : box12112_19_gram828_left.bind (run row12112Orientation.signs 68 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372b172a152439151baa8b5b1a5a285b873b563b263a182b372b17293629271a251a8b5a19472837183b873b863b563b26365825382918251825082b37265328132) = box12112_19_gram829_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372b172a152439151baa8b5b1a5a285b873b563b263a182b372b17293629271a251a8b5a19472837183b873b863b563b26365825382918251825082b37265328132 box12112_19_gram829_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372 box12112_19_gram829_run32_eq (box12112_19_gram829_run64_eq))

def box12112_19_gram829 : Tree 12 := .close 68 0x61946481843143216480431042a5a2b15461425140514031431051ba5496b1a5a152a2b19571405151bab1a5b563b263b372b172a15254614031752151bab1a5a285b563b263b372b172a152439151baa8b5b1a5a285b873b563b263a182b372b17293629271a251a8b5a19472837183b873b863b563b26365825382918251825082b37265328132
private theorem box12112_19_gram829_checked : box12112_19_gram829.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram828_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram829_run (by decide +kernel)

private def box12112_19_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram828_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947183b56372639163816365826382538261825182b372b17286328132))).map Grid.toRows)
private def box12112_19_gram830_run0 : Option (Grid 12) := box12112_19_gram830_run0Rows.map Grid.ofRows
private theorem box12112_19_gram830_run0_eq : (box12112_19_gram828_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947183b56372639163816365826382538261825182b372b17286328132)) = box12112_19_gram830_run0 := by decide +kernel

private theorem box12112_19_gram830_run : box12112_19_gram828_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947183b56372639163816365826382538261825182b372b17286328132) = box12112_19_gram830_run0 :=
  box12112_19_gram830_run0_eq

def box12112_19_gram830 : Tree 12 := .close 17 0x21b7b1a5a1947183b56372639163816365826382538261825182b372b17286328132
private theorem box12112_19_gram830_checked : box12112_19_gram830.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram828_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram830_run (by decide +kernel)

def box12112_19_gram828 : Tree 12 := .split 18 0xb263b37293629286b26380638632b3768673763292717283728072637063768361326032 2 8 (-81242858479229) box12112_19_gram829 box12112_19_gram830
private theorem box12112_19_gram828_checked : box12112_19_gram828.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram827_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram828_run box12112_19_gram828_left_eq box12112_19_gram828_right_eq box12112_19_gram829_checked box12112_19_gram830_checked

private def box12112_19_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram827_right.bind (run row12112Orientation.signs 28 0x6194648184314321648042104391403180639162813243919286867381739362763271329271728372637280768381637063916261326032))).map Grid.toRows)
private def box12112_19_gram831_run0 : Option (Grid 12) := box12112_19_gram831_run0Rows.map Grid.ofRows
private theorem box12112_19_gram831_run0_eq : (box12112_19_gram827_right.bind (run row12112Orientation.signs 28 0x6194648184314321648042104391403180639162813243919286867381739362763271329271728372637280768381637063916261326032)) = box12112_19_gram831_run0 := by decide +kernel

private theorem box12112_19_gram831_run : box12112_19_gram827_right.bind (run row12112Orientation.signs 28 0x6194648184314321648042104391403180639162813243919286867381739362763271329271728372637280768381637063916261326032) = box12112_19_gram831_run0 :=
  box12112_19_gram831_run0_eq

def box12112_19_gram831 : Tree 12 := .close 28 0x6194648184314321648042104391403180639162813243919286867381739362763271329271728372637280768381637063916261326032
private theorem box12112_19_gram831_checked : box12112_19_gram831.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram827_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram831_run (by decide +kernel)

def box12112_19_gram827 : Tree 12 := .split 2 0x42857683 3 6 (52854312531021) box12112_19_gram828 box12112_19_gram831
private theorem box12112_19_gram827_checked : box12112_19_gram827.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram815_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram827_run box12112_19_gram827_left_eq box12112_19_gram827_right_eq box12112_19_gram828_checked box12112_19_gram831_checked

def box12112_19_gram815 : Tree 12 := .split 5 0x916393629271b1626132 2 8 (-92719166090921) box12112_19_gram816 box12112_19_gram827
private theorem box12112_19_gram815_checked : box12112_19_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram791_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram815_run box12112_19_gram815_left_eq box12112_19_gram815_right_eq box12112_19_gram816_checked box12112_19_gram827_checked

def box12112_19_gram791 : Tree 12 := .split 1 0x7283 3 6 (40959856402035) box12112_19_gram792 box12112_19_gram815
private theorem box12112_19_gram791_checked : box12112_19_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram790_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram791_run box12112_19_gram791_left_eq box12112_19_gram791_right_eq box12112_19_gram792_checked box12112_19_gram815_checked

private def box12112_19_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram790_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132))).map Grid.toRows)
private def box12112_19_gram832_run0 : Option (Grid 12) := box12112_19_gram832_run0Rows.map Grid.ofRows
private theorem box12112_19_gram832_run0_eq : (box12112_19_gram790_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132)) = box12112_19_gram832_run0 := by decide +kernel

private theorem box12112_19_gram832_run : box12112_19_gram790_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132) = box12112_19_gram832_run0 :=
  box12112_19_gram832_run0_eq

def box12112_19_gram832 : Tree 12 := .close 9 0x432043854285842142858163618286528132
private theorem box12112_19_gram832_checked : box12112_19_gram832.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram790_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram832_run (by decide +kernel)

def box12112_19_gram790 : Tree 12 := .split 5 0x51325120506265326032 2 8 (-69766550867537) box12112_19_gram791 box12112_19_gram832
private theorem box12112_19_gram790_checked : box12112_19_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram789_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram790_run box12112_19_gram790_left_eq box12112_19_gram790_right_eq box12112_19_gram791_checked box12112_19_gram832_checked

private def box12112_19_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram789_right.bind (run row12112Orientation.signs 3 0x867376326132))).map Grid.toRows)
private def box12112_19_gram833_run0 : Option (Grid 12) := box12112_19_gram833_run0Rows.map Grid.ofRows
private theorem box12112_19_gram833_run0_eq : (box12112_19_gram789_right.bind (run row12112Orientation.signs 3 0x867376326132)) = box12112_19_gram833_run0 := by decide +kernel

private theorem box12112_19_gram833_run : box12112_19_gram789_right.bind (run row12112Orientation.signs 3 0x867376326132) = box12112_19_gram833_run0 :=
  box12112_19_gram833_run0_eq

private def box12112_19_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram833_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram833_left : Option (Grid 12) := box12112_19_gram833_leftRows.map Grid.ofRows
private theorem box12112_19_gram833_left_eq : splitChild? row12112Orientation.signs box12112_19_gram833_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram833_left := by decide +kernel

private def box12112_19_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram833_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram833_right : Option (Grid 12) := box12112_19_gram833_rightRows.map Grid.ofRows
private theorem box12112_19_gram833_right_eq : splitChild? row12112Orientation.signs box12112_19_gram833_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram833_right := by decide +kernel

private def box12112_19_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram833_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_19_gram834_run0 : Option (Grid 12) := box12112_19_gram834_run0Rows.map Grid.ofRows
private theorem box12112_19_gram834_run0_eq : (box12112_19_gram833_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_19_gram834_run0 := by decide +kernel

private theorem box12112_19_gram834_run : box12112_19_gram833_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_19_gram834_run0 :=
  box12112_19_gram834_run0_eq

private def box12112_19_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram834_run0 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram834_left : Option (Grid 12) := box12112_19_gram834_leftRows.map Grid.ofRows
private theorem box12112_19_gram834_left_eq : splitChild? row12112Orientation.signs box12112_19_gram834_run0 0 0 3 6 (88537680917979) false = box12112_19_gram834_left := by decide +kernel

private def box12112_19_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram834_run0 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram834_right : Option (Grid 12) := box12112_19_gram834_rightRows.map Grid.ofRows
private theorem box12112_19_gram834_right_eq : splitChild? row12112Orientation.signs box12112_19_gram834_run0 0 0 3 6 (88537680917979) true = box12112_19_gram834_right := by decide +kernel

private def box12112_19_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram834_left.bind (run row12112Orientation.signs 18 0x916243919271a1947263706393629162b1329271b1207683b2639163b063936261326032))).map Grid.toRows)
private def box12112_19_gram835_run0 : Option (Grid 12) := box12112_19_gram835_run0Rows.map Grid.ofRows
private theorem box12112_19_gram835_run0_eq : (box12112_19_gram834_left.bind (run row12112Orientation.signs 18 0x916243919271a1947263706393629162b1329271b1207683b2639163b063936261326032)) = box12112_19_gram835_run0 := by decide +kernel

private theorem box12112_19_gram835_run : box12112_19_gram834_left.bind (run row12112Orientation.signs 18 0x916243919271a1947263706393629162b1329271b1207683b2639163b063936261326032) = box12112_19_gram835_run0 :=
  box12112_19_gram835_run0_eq

private def box12112_19_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram835_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram835_left : Option (Grid 12) := box12112_19_gram835_leftRows.map Grid.ofRows
private theorem box12112_19_gram835_left_eq : splitChild? row12112Orientation.signs box12112_19_gram835_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram835_left := by decide +kernel

private def box12112_19_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram835_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram835_right : Option (Grid 12) := box12112_19_gram835_rightRows.map Grid.ofRows
private theorem box12112_19_gram835_right_eq : splitChild? row12112Orientation.signs box12112_19_gram835_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram835_right := by decide +kernel

private def box12112_19_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram835_left.bind (run row12112Orientation.signs 32 0xb172b142b432b261426164304230b1a4a1946194b1729162a142b432643240314321423042966194406340314321643042304210403143214391936292717283))).map Grid.toRows)
private def box12112_19_gram836_run0 : Option (Grid 12) := box12112_19_gram836_run0Rows.map Grid.ofRows
private theorem box12112_19_gram836_run0_eq : (box12112_19_gram835_left.bind (run row12112Orientation.signs 32 0xb172b142b432b261426164304230b1a4a1946194b1729162a142b432643240314321423042966194406340314321643042304210403143214391936292717283)) = box12112_19_gram836_run0 := by decide +kernel

private theorem box12112_19_gram836_run : box12112_19_gram835_left.bind (run row12112Orientation.signs 32 0xb172b142b432b261426164304230b1a4a1946194b1729162a142b432643240314321423042966194406340314321643042304210403143214391936292717283) = box12112_19_gram836_run0 :=
  box12112_19_gram836_run0_eq

def box12112_19_gram836 : Tree 12 := .close 32 0xb172b142b432b261426164304230b1a4a1946194b1729162a142b432643240314321423042966194406340314321643042304210403143214391936292717283
private theorem box12112_19_gram836_checked : box12112_19_gram836.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram835_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram836_run (by decide +kernel)

private def box12112_19_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram835_right.bind (run row12112Orientation.signs 21 0xb241b4214296b1a4b263b4535482b372b17243216430423042107283b263b37240314321728042858032))).map Grid.toRows)
private def box12112_19_gram837_run0 : Option (Grid 12) := box12112_19_gram837_run0Rows.map Grid.ofRows
private theorem box12112_19_gram837_run0_eq : (box12112_19_gram835_right.bind (run row12112Orientation.signs 21 0xb241b4214296b1a4b263b4535482b372b17243216430423042107283b263b37240314321728042858032)) = box12112_19_gram837_run0 := by decide +kernel

private theorem box12112_19_gram837_run : box12112_19_gram835_right.bind (run row12112Orientation.signs 21 0xb241b4214296b1a4b263b4535482b372b17243216430423042107283b263b37240314321728042858032) = box12112_19_gram837_run0 :=
  box12112_19_gram837_run0_eq

def box12112_19_gram837 : Tree 12 := .close 21 0xb241b4214296b1a4b263b4535482b372b17243216430423042107283b263b37240314321728042858032
private theorem box12112_19_gram837_checked : box12112_19_gram837.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram835_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram837_run (by decide +kernel)

def box12112_19_gram835 : Tree 12 := .split 18 0x916243919271a1947263706393629162b1329271b1207683b2639163b063936261326032 2 8 (-92719166090921) box12112_19_gram836 box12112_19_gram837
private theorem box12112_19_gram835_checked : box12112_19_gram835.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram834_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram835_run box12112_19_gram835_left_eq box12112_19_gram835_right_eq box12112_19_gram836_checked box12112_19_gram837_checked

private def box12112_19_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram834_right.bind (run row12112Orientation.signs 32 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032))).map Grid.toRows)
private def box12112_19_gram838_run0 : Option (Grid 12) := box12112_19_gram838_run0Rows.map Grid.ofRows
private theorem box12112_19_gram838_run0_eq : (box12112_19_gram834_right.bind (run row12112Orientation.signs 32 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032)) = box12112_19_gram838_run0 := by decide +kernel

private def box12112_19_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram838_run0.bind (run row12112Orientation.signs 23 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142))).map Grid.toRows)
private def box12112_19_gram838_run32 : Option (Grid 12) := box12112_19_gram838_run32Rows.map Grid.ofRows
private theorem box12112_19_gram838_run32_eq : (box12112_19_gram838_run0.bind (run row12112Orientation.signs 23 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142)) = box12112_19_gram838_run32 := by decide +kernel

private theorem box12112_19_gram838_run : box12112_19_gram834_right.bind (run row12112Orientation.signs 55 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032) = box12112_19_gram838_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032 box12112_19_gram838_run0_eq (box12112_19_gram838_run32_eq)

def box12112_19_gram838 : Tree 12 := .close 55 0xb172b142b2614261b421643042304296b1a461944063b172a1426432b2614031b421432142304296b1a4b172a142b432643240314321423042964031432164304230b263403143214210b3874391403172639362916243919271b120a1947683b8637263b0639362916261326032
private theorem box12112_19_gram838_checked : box12112_19_gram838.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram834_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram838_run (by decide +kernel)

def box12112_19_gram834 : Tree 12 := .split 2 0x92717283 3 6 (88537680917979) box12112_19_gram835 box12112_19_gram838
private theorem box12112_19_gram834_checked : box12112_19_gram834.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram833_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram834_run box12112_19_gram834_left_eq box12112_19_gram834_right_eq box12112_19_gram835_checked box12112_19_gram838_checked

private def box12112_19_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram833_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_19_gram839_run0 : Option (Grid 12) := box12112_19_gram839_run0Rows.map Grid.ofRows
private theorem box12112_19_gram839_run0_eq : (box12112_19_gram833_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_19_gram839_run0 := by decide +kernel

private theorem box12112_19_gram839_run : box12112_19_gram833_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_19_gram839_run0 :=
  box12112_19_gram839_run0_eq

def box12112_19_gram839 : Tree 12 := .close 3 0x816286328132
private theorem box12112_19_gram839_checked : box12112_19_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram833_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram839_run (by decide +kernel)

def box12112_19_gram833 : Tree 12 := .split 3 0x867376326132 2 8 (-69766550867537) box12112_19_gram834 box12112_19_gram839
private theorem box12112_19_gram833_checked : box12112_19_gram833.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram789_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram833_run box12112_19_gram833_left_eq box12112_19_gram833_right_eq box12112_19_gram834_checked box12112_19_gram839_checked

def box12112_19_gram789 : Tree 12 := .split 17 0x42103210213032102130321021303210213032106130213032104253603272302130 3 6 (64748768660007) box12112_19_gram790 box12112_19_gram833
theorem box12112_19_gram789_checked : box12112_19_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram713_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram789_run box12112_19_gram789_left_eq box12112_19_gram789_right_eq box12112_19_gram790_checked box12112_19_gram833_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
