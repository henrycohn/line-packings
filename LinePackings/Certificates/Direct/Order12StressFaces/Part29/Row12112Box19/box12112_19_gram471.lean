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
private def box12112_19_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram317_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321042532130))).map Grid.toRows)
private def box12112_19_gram471_run0 : Option (Grid 12) := box12112_19_gram471_run0Rows.map Grid.ofRows
private theorem box12112_19_gram471_run0_eq : (box12112_19_gram317_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321042532130)) = box12112_19_gram471_run0 := by decide +kernel

private theorem box12112_19_gram471_run : box12112_19_gram317_right.bind (run row12112Orientation.signs 15 0x213042103210213032102130321021303210213032102130321042532130) = box12112_19_gram471_run0 :=
  box12112_19_gram471_run0_eq

private def box12112_19_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram471_run0 0 0 3 6 (-30356657736044) false).map Grid.toRows)
private def box12112_19_gram471_left : Option (Grid 12) := box12112_19_gram471_leftRows.map Grid.ofRows
private theorem box12112_19_gram471_left_eq : splitChild? row12112Orientation.signs box12112_19_gram471_run0 0 0 3 6 (-30356657736044) false = box12112_19_gram471_left := by decide +kernel

private def box12112_19_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram471_run0 0 0 3 6 (-30356657736044) true).map Grid.toRows)
private def box12112_19_gram471_right : Option (Grid 12) := box12112_19_gram471_rightRows.map Grid.ofRows
private theorem box12112_19_gram471_right_eq : splitChild? row12112Orientation.signs box12112_19_gram471_run0 0 0 3 6 (-30356657736044) true = box12112_19_gram471_right := by decide +kernel

private theorem box12112_19_gram472_run : box12112_19_gram471_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram471_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram471_left

private def box12112_19_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram471_left 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram472_left : Option (Grid 12) := box12112_19_gram472_leftRows.map Grid.ofRows
private theorem box12112_19_gram472_left_eq : splitChild? row12112Orientation.signs box12112_19_gram471_left 0 0 2 8 (-69766550867537) false = box12112_19_gram472_left := by decide +kernel

private def box12112_19_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram471_left 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram472_right : Option (Grid 12) := box12112_19_gram472_rightRows.map Grid.ofRows
private theorem box12112_19_gram472_right_eq : splitChild? row12112Orientation.signs box12112_19_gram471_left 0 0 2 8 (-69766550867537) true = box12112_19_gram472_right := by decide +kernel

private def box12112_19_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram472_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_19_gram473_run0 : Option (Grid 12) := box12112_19_gram473_run0Rows.map Grid.ofRows
private theorem box12112_19_gram473_run0_eq : (box12112_19_gram472_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_19_gram473_run0 := by decide +kernel

private theorem box12112_19_gram473_run : box12112_19_gram472_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_19_gram473_run0 :=
  box12112_19_gram473_run0_eq

private def box12112_19_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram473_run0 0 0 3 6 (-54120458676097) false).map Grid.toRows)
private def box12112_19_gram473_left : Option (Grid 12) := box12112_19_gram473_leftRows.map Grid.ofRows
private theorem box12112_19_gram473_left_eq : splitChild? row12112Orientation.signs box12112_19_gram473_run0 0 0 3 6 (-54120458676097) false = box12112_19_gram473_left := by decide +kernel

private def box12112_19_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram473_run0 0 0 3 6 (-54120458676097) true).map Grid.toRows)
private def box12112_19_gram473_right : Option (Grid 12) := box12112_19_gram473_rightRows.map Grid.ofRows
private theorem box12112_19_gram473_right_eq : splitChild? row12112Orientation.signs box12112_19_gram473_run0 0 0 3 6 (-54120458676097) true = box12112_19_gram473_right := by decide +kernel

private def box12112_19_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram473_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532))).map Grid.toRows)
private def box12112_19_gram474_run0 : Option (Grid 12) := box12112_19_gram474_run0Rows.map Grid.ofRows
private theorem box12112_19_gram474_run0_eq : (box12112_19_gram473_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532)) = box12112_19_gram474_run0 := by decide +kernel

private theorem box12112_19_gram474_run : box12112_19_gram473_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532) = box12112_19_gram474_run0 :=
  box12112_19_gram474_run0_eq

def box12112_19_gram474 : Tree 12 := .close 6 0x829692869285956286326532
private theorem box12112_19_gram474_checked : box12112_19_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram473_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram474_run (by decide +kernel)

private def box12112_19_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram473_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_19_gram475_run0 : Option (Grid 12) := box12112_19_gram475_run0Rows.map Grid.ofRows
private theorem box12112_19_gram475_run0_eq : (box12112_19_gram473_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_19_gram475_run0 := by decide +kernel

private theorem box12112_19_gram475_run : box12112_19_gram473_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_19_gram475_run0 :=
  box12112_19_gram475_run0_eq

private def box12112_19_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram475_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram475_left : Option (Grid 12) := box12112_19_gram475_leftRows.map Grid.ofRows
private theorem box12112_19_gram475_left_eq : splitChild? row12112Orientation.signs box12112_19_gram475_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram475_left := by decide +kernel

private def box12112_19_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram475_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram475_right : Option (Grid 12) := box12112_19_gram475_rightRows.map Grid.ofRows
private theorem box12112_19_gram475_right_eq : splitChild? row12112Orientation.signs box12112_19_gram475_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram475_right := by decide +kernel

private def box12112_19_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram475_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_19_gram476_run0 : Option (Grid 12) := box12112_19_gram476_run0Rows.map Grid.ofRows
private theorem box12112_19_gram476_run0_eq : (box12112_19_gram475_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_19_gram476_run0 := by decide +kernel

private theorem box12112_19_gram476_run : box12112_19_gram475_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_19_gram476_run0 :=
  box12112_19_gram476_run0_eq

def box12112_19_gram476 : Tree 12 := .close 2 0x82968632
private theorem box12112_19_gram476_checked : box12112_19_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram475_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram476_run (by decide +kernel)

private def box12112_19_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram475_right.bind (run row12112Orientation.signs 13 0x8296863282968632829692719182813292718173713292867283))).map Grid.toRows)
private def box12112_19_gram477_run0 : Option (Grid 12) := box12112_19_gram477_run0Rows.map Grid.ofRows
private theorem box12112_19_gram477_run0_eq : (box12112_19_gram475_right.bind (run row12112Orientation.signs 13 0x8296863282968632829692719182813292718173713292867283)) = box12112_19_gram477_run0 := by decide +kernel

private theorem box12112_19_gram477_run : box12112_19_gram475_right.bind (run row12112Orientation.signs 13 0x8296863282968632829692719182813292718173713292867283) = box12112_19_gram477_run0 :=
  box12112_19_gram477_run0_eq

def box12112_19_gram477 : Tree 12 := .close 13 0x8296863282968632829692719182813292718173713292867283
private theorem box12112_19_gram477_checked : box12112_19_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram477_run (by decide +kernel)

def box12112_19_gram475 : Tree 12 := .split 2 0x86737263 2 8 (-92719166090921) box12112_19_gram476 box12112_19_gram477
private theorem box12112_19_gram475_checked : box12112_19_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram475_run box12112_19_gram475_left_eq box12112_19_gram475_right_eq box12112_19_gram476_checked box12112_19_gram477_checked

def box12112_19_gram473 : Tree 12 := .split 3 0x927172838632 3 6 (-54120458676097) box12112_19_gram474 box12112_19_gram475
private theorem box12112_19_gram473_checked : box12112_19_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram472_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram473_run box12112_19_gram473_left_eq box12112_19_gram473_right_eq box12112_19_gram474_checked box12112_19_gram475_checked

private def box12112_19_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram472_right.bind (run row12112Orientation.signs 9 0x432142304320438542855482842142858132))).map Grid.toRows)
private def box12112_19_gram478_run0 : Option (Grid 12) := box12112_19_gram478_run0Rows.map Grid.ofRows
private theorem box12112_19_gram478_run0_eq : (box12112_19_gram472_right.bind (run row12112Orientation.signs 9 0x432142304320438542855482842142858132)) = box12112_19_gram478_run0 := by decide +kernel

private theorem box12112_19_gram478_run : box12112_19_gram472_right.bind (run row12112Orientation.signs 9 0x432142304320438542855482842142858132) = box12112_19_gram478_run0 :=
  box12112_19_gram478_run0_eq

def box12112_19_gram478 : Tree 12 := .close 9 0x432142304320438542855482842142858132
private theorem box12112_19_gram478_checked : box12112_19_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram472_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram478_run (by decide +kernel)

def box12112_19_gram472 : Tree 12 := .split 0 0x0 2 8 (-69766550867537) box12112_19_gram473 box12112_19_gram478
private theorem box12112_19_gram472_checked : box12112_19_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram471_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram472_run box12112_19_gram472_left_eq box12112_19_gram472_right_eq box12112_19_gram473_checked box12112_19_gram478_checked

private def box12112_19_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram471_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032))).map Grid.toRows)
private def box12112_19_gram479_run0 : Option (Grid 12) := box12112_19_gram479_run0Rows.map Grid.ofRows
private theorem box12112_19_gram479_run0_eq : (box12112_19_gram471_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032)) = box12112_19_gram479_run0 := by decide +kernel

private theorem box12112_19_gram479_run : box12112_19_gram471_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032) = box12112_19_gram479_run0 :=
  box12112_19_gram479_run0_eq

private def box12112_19_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram479_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram479_left : Option (Grid 12) := box12112_19_gram479_leftRows.map Grid.ofRows
private theorem box12112_19_gram479_left_eq : splitChild? row12112Orientation.signs box12112_19_gram479_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram479_left := by decide +kernel

private def box12112_19_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram479_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram479_right : Option (Grid 12) := box12112_19_gram479_rightRows.map Grid.ofRows
private theorem box12112_19_gram479_right_eq : splitChild? row12112Orientation.signs box12112_19_gram479_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram479_right := by decide +kernel

private def box12112_19_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram479_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram480_run0 : Option (Grid 12) := box12112_19_gram480_run0Rows.map Grid.ofRows
private theorem box12112_19_gram480_run0_eq : (box12112_19_gram479_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram480_run0 := by decide +kernel

private theorem box12112_19_gram480_run : box12112_19_gram479_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram480_run0 :=
  box12112_19_gram480_run0_eq

private def box12112_19_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram480_run0 0 0 3 6 (-6592856795991) false).map Grid.toRows)
private def box12112_19_gram480_left : Option (Grid 12) := box12112_19_gram480_leftRows.map Grid.ofRows
private theorem box12112_19_gram480_left_eq : splitChild? row12112Orientation.signs box12112_19_gram480_run0 0 0 3 6 (-6592856795991) false = box12112_19_gram480_left := by decide +kernel

private def box12112_19_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram480_run0 0 0 3 6 (-6592856795991) true).map Grid.toRows)
private def box12112_19_gram480_right : Option (Grid 12) := box12112_19_gram480_rightRows.map Grid.ofRows
private theorem box12112_19_gram480_right_eq : splitChild? row12112Orientation.signs box12112_19_gram480_run0 0 0 3 6 (-6592856795991) true = box12112_19_gram480_right := by decide +kernel

private def box12112_19_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram480_left.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_19_gram481_run0 : Option (Grid 12) := box12112_19_gram481_run0Rows.map Grid.ofRows
private theorem box12112_19_gram481_run0_eq : (box12112_19_gram480_left.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_19_gram481_run0 := by decide +kernel

private theorem box12112_19_gram481_run : box12112_19_gram480_left.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_19_gram481_run0 :=
  box12112_19_gram481_run0_eq

private def box12112_19_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram481_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram481_left : Option (Grid 12) := box12112_19_gram481_leftRows.map Grid.ofRows
private theorem box12112_19_gram481_left_eq : splitChild? row12112Orientation.signs box12112_19_gram481_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram481_left := by decide +kernel

private def box12112_19_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram481_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram481_right : Option (Grid 12) := box12112_19_gram481_rightRows.map Grid.ofRows
private theorem box12112_19_gram481_right_eq : splitChild? row12112Orientation.signs box12112_19_gram481_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram481_right := by decide +kernel

private def box12112_19_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram481_left.bind (run row12112Orientation.signs 15 0x869595639582658293828652659882969562927192867283918386328132))).map Grid.toRows)
private def box12112_19_gram482_run0 : Option (Grid 12) := box12112_19_gram482_run0Rows.map Grid.ofRows
private theorem box12112_19_gram482_run0_eq : (box12112_19_gram481_left.bind (run row12112Orientation.signs 15 0x869595639582658293828652659882969562927192867283918386328132)) = box12112_19_gram482_run0 := by decide +kernel

private theorem box12112_19_gram482_run : box12112_19_gram481_left.bind (run row12112Orientation.signs 15 0x869595639582658293828652659882969562927192867283918386328132) = box12112_19_gram482_run0 :=
  box12112_19_gram482_run0_eq

def box12112_19_gram482 : Tree 12 := .close 15 0x869595639582658293828652659882969562927192867283918386328132
private theorem box12112_19_gram482_checked : box12112_19_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram482_run (by decide +kernel)

private def box12112_19_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram481_right.bind (run row12112Orientation.signs 11 0x71838132907181737132703290217283918381328032))).map Grid.toRows)
private def box12112_19_gram483_run0 : Option (Grid 12) := box12112_19_gram483_run0Rows.map Grid.ofRows
private theorem box12112_19_gram483_run0_eq : (box12112_19_gram481_right.bind (run row12112Orientation.signs 11 0x71838132907181737132703290217283918381328032)) = box12112_19_gram483_run0 := by decide +kernel

private theorem box12112_19_gram483_run : box12112_19_gram481_right.bind (run row12112Orientation.signs 11 0x71838132907181737132703290217283918381328032) = box12112_19_gram483_run0 :=
  box12112_19_gram483_run0_eq

private def box12112_19_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram483_run0 0 0 3 6 (-18474757266018) false).map Grid.toRows)
private def box12112_19_gram483_left : Option (Grid 12) := box12112_19_gram483_leftRows.map Grid.ofRows
private theorem box12112_19_gram483_left_eq : splitChild? row12112Orientation.signs box12112_19_gram483_run0 0 0 3 6 (-18474757266018) false = box12112_19_gram483_left := by decide +kernel

private def box12112_19_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram483_run0 0 0 3 6 (-18474757266018) true).map Grid.toRows)
private def box12112_19_gram483_right : Option (Grid 12) := box12112_19_gram483_rightRows.map Grid.ofRows
private theorem box12112_19_gram483_right_eq : splitChild? row12112Orientation.signs box12112_19_gram483_run0 0 0 3 6 (-18474757266018) true = box12112_19_gram483_right := by decide +kernel

private def box12112_19_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram483_left.bind (run row12112Orientation.signs 32 0x6198908681638063849143919071869080639182908290629071869092868063918290629071869092868063918290629071869092869063806391829362927186909286906380639182936292719071869092869063806391829362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182863286906130928686739063936286327632613260326130))).map Grid.toRows)
private def box12112_19_gram484_run0 : Option (Grid 12) := box12112_19_gram484_run0Rows.map Grid.ofRows
private theorem box12112_19_gram484_run0_eq : (box12112_19_gram483_left.bind (run row12112Orientation.signs 32 0x6198908681638063849143919071869080639182908290629071869092868063918290629071869092868063918290629071869092869063806391829362927186909286906380639182936292719071869092869063806391829362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182863286906130928686739063936286327632613260326130)) = box12112_19_gram484_run0 := by decide +kernel

private def box12112_19_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram484_run0.bind (run row12112Orientation.signs 32 0x61989086816380638491439190718690806391829082906290718690928680639182906290718690928680639182906290718690928690638063918293629271869092869063806391829362927190718690928690638063918293629271907186909286))).map Grid.toRows)
private def box12112_19_gram484_run32 : Option (Grid 12) := box12112_19_gram484_run32Rows.map Grid.ofRows
private theorem box12112_19_gram484_run32_eq : (box12112_19_gram484_run0.bind (run row12112Orientation.signs 32 0x61989086816380638491439190718690806391829082906290718690928680639182906290718690928680639182906290718690928690638063918293629271869092869063806391829362927190718690928690638063918293629271907186909286)) = box12112_19_gram484_run32 := by decide +kernel

private def box12112_19_gram484_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram484_run32.bind (run row12112Orientation.signs 18 0x619890868163806384914391907186908063918290829062907186909286806391829062))).map Grid.toRows)
private def box12112_19_gram484_run64 : Option (Grid 12) := box12112_19_gram484_run64Rows.map Grid.ofRows
private theorem box12112_19_gram484_run64_eq : (box12112_19_gram484_run32.bind (run row12112Orientation.signs 18 0x619890868163806384914391907186908063918290829062907186909286806391829062)) = box12112_19_gram484_run64 := by decide +kernel

private theorem box12112_19_gram484_run : box12112_19_gram483_left.bind (run row12112Orientation.signs 82 0x6198908681638063849143919071869080639182908290629071869092868063918290629071869092868063918290629071869092869063806391829362927186909286906380639182936292719071869092869063806391829362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182863286906130928686739063936286327632613260326130) = box12112_19_gram484_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0x6198908681638063849143919071869080639182908290629071869092868063918290629071869092868063918290629071869092869063806391829362927186909286906380639182936292719071869092869063806391829362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182863286906130928686739063936286327632613260326130 box12112_19_gram484_run0_eq (run_from_eq row12112Orientation.signs 32 18 0x61989086816380638491439190718690806391829082906290718690928680639182906290718690928680639182906290718690928690638063918293629271869092869063806391829362927190718690928690638063918293629271907186909286 box12112_19_gram484_run32_eq (box12112_19_gram484_run64_eq))

private def box12112_19_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram484_run64 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram484_left : Option (Grid 12) := box12112_19_gram484_leftRows.map Grid.ofRows
private theorem box12112_19_gram484_left_eq : splitChild? row12112Orientation.signs box12112_19_gram484_run64 0 0 2 8 (-81242858479229) false = box12112_19_gram484_left := by decide +kernel

private def box12112_19_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram484_run64 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram484_right : Option (Grid 12) := box12112_19_gram484_rightRows.map Grid.ofRows
private theorem box12112_19_gram484_right_eq : splitChild? row12112Orientation.signs box12112_19_gram484_run64 0 0 2 8 (-81242858479229) true = box12112_19_gram484_right := by decide +kernel

private def box12112_19_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram484_left.bind (run row12112Orientation.signs 10 0x8064806386328491648140814031869064809180))).map Grid.toRows)
private def box12112_19_gram485_run0 : Option (Grid 12) := box12112_19_gram485_run0Rows.map Grid.ofRows
private theorem box12112_19_gram485_run0_eq : (box12112_19_gram484_left.bind (run row12112Orientation.signs 10 0x8064806386328491648140814031869064809180)) = box12112_19_gram485_run0 := by decide +kernel

private theorem box12112_19_gram485_run : box12112_19_gram484_left.bind (run row12112Orientation.signs 10 0x8064806386328491648140814031869064809180) = box12112_19_gram485_run0 :=
  box12112_19_gram485_run0_eq

def box12112_19_gram485 : Tree 12 := .close 10 0x8064806386328491648140814031869064809180
private theorem box12112_19_gram485_checked : box12112_19_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram484_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram485_run (by decide +kernel)

private def box12112_19_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram484_right.bind (run row12112Orientation.signs 10 0x8064806384916491648140814031869064809180))).map Grid.toRows)
private def box12112_19_gram486_run0 : Option (Grid 12) := box12112_19_gram486_run0Rows.map Grid.ofRows
private theorem box12112_19_gram486_run0_eq : (box12112_19_gram484_right.bind (run row12112Orientation.signs 10 0x8064806384916491648140814031869064809180)) = box12112_19_gram486_run0 := by decide +kernel

private theorem box12112_19_gram486_run : box12112_19_gram484_right.bind (run row12112Orientation.signs 10 0x8064806384916491648140814031869064809180) = box12112_19_gram486_run0 :=
  box12112_19_gram486_run0_eq

def box12112_19_gram486 : Tree 12 := .close 10 0x8064806384916491648140814031869064809180
private theorem box12112_19_gram486_checked : box12112_19_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram484_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram486_run (by decide +kernel)

def box12112_19_gram484 : Tree 12 := .split 82 0x6198908681638063849143919071869080639182908290629071869092868063918290629071869092868063918290629071869092869063806391829362927186909286906380639182936292719071869092869063806391829362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182863286906130928686739063936286327632613260326130 2 8 (-81242858479229) box12112_19_gram485 box12112_19_gram486
private theorem box12112_19_gram484_checked : box12112_19_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram483_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram484_run box12112_19_gram484_left_eq box12112_19_gram484_right_eq box12112_19_gram485_checked box12112_19_gram486_checked

private def box12112_19_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram483_right.bind (run row12112Orientation.signs 3 0x613086737632))).map Grid.toRows)
private def box12112_19_gram487_run0 : Option (Grid 12) := box12112_19_gram487_run0Rows.map Grid.ofRows
private theorem box12112_19_gram487_run0_eq : (box12112_19_gram483_right.bind (run row12112Orientation.signs 3 0x613086737632)) = box12112_19_gram487_run0 := by decide +kernel

private theorem box12112_19_gram487_run : box12112_19_gram483_right.bind (run row12112Orientation.signs 3 0x613086737632) = box12112_19_gram487_run0 :=
  box12112_19_gram487_run0_eq

private def box12112_19_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram487_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram487_left : Option (Grid 12) := box12112_19_gram487_leftRows.map Grid.ofRows
private theorem box12112_19_gram487_left_eq : splitChild? row12112Orientation.signs box12112_19_gram487_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram487_left := by decide +kernel

private def box12112_19_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram487_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram487_right : Option (Grid 12) := box12112_19_gram487_rightRows.map Grid.ofRows
private theorem box12112_19_gram487_right_eq : splitChild? row12112Orientation.signs box12112_19_gram487_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram487_right := by decide +kernel

private def box12112_19_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram487_left.bind (run row12112Orientation.signs 18 0x619464838491439186909382918290829072927190719286728371839182863281328032))).map Grid.toRows)
private def box12112_19_gram488_run0 : Option (Grid 12) := box12112_19_gram488_run0Rows.map Grid.ofRows
private theorem box12112_19_gram488_run0_eq : (box12112_19_gram487_left.bind (run row12112Orientation.signs 18 0x619464838491439186909382918290829072927190719286728371839182863281328032)) = box12112_19_gram488_run0 := by decide +kernel

private theorem box12112_19_gram488_run : box12112_19_gram487_left.bind (run row12112Orientation.signs 18 0x619464838491439186909382918290829072927190719286728371839182863281328032) = box12112_19_gram488_run0 :=
  box12112_19_gram488_run0_eq

def box12112_19_gram488 : Tree 12 := .close 18 0x619464838491439186909382918290829072927190719286728371839182863281328032
private theorem box12112_19_gram488_checked : box12112_19_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram487_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram488_run (by decide +kernel)

private def box12112_19_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram487_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132))).map Grid.toRows)
private def box12112_19_gram489_run0 : Option (Grid 12) := box12112_19_gram489_run0Rows.map Grid.ofRows
private theorem box12112_19_gram489_run0_eq : (box12112_19_gram487_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132)) = box12112_19_gram489_run0 := by decide +kernel

private theorem box12112_19_gram489_run : box12112_19_gram487_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132) = box12112_19_gram489_run0 :=
  box12112_19_gram489_run0_eq

def box12112_19_gram489 : Tree 12 := .close 9 0x436264324281843143214310402142858132
private theorem box12112_19_gram489_checked : box12112_19_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram487_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram489_run (by decide +kernel)

def box12112_19_gram487 : Tree 12 := .split 3 0x613086737632 2 8 (-81242858479229) box12112_19_gram488 box12112_19_gram489
private theorem box12112_19_gram487_checked : box12112_19_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram483_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram487_run box12112_19_gram487_left_eq box12112_19_gram487_right_eq box12112_19_gram488_checked box12112_19_gram489_checked

def box12112_19_gram483 : Tree 12 := .split 11 0x71838132907181737132703290217283918381328032 3 6 (-18474757266018) box12112_19_gram484 box12112_19_gram487
private theorem box12112_19_gram483_checked : box12112_19_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram481_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram483_run box12112_19_gram483_left_eq box12112_19_gram483_right_eq box12112_19_gram484_checked box12112_19_gram487_checked

def box12112_19_gram481 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-92719166090921) box12112_19_gram482 box12112_19_gram483
private theorem box12112_19_gram481_checked : box12112_19_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram481_run box12112_19_gram481_left_eq box12112_19_gram481_right_eq box12112_19_gram482_checked box12112_19_gram483_checked

private def box12112_19_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram480_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_19_gram490_run0 : Option (Grid 12) := box12112_19_gram490_run0Rows.map Grid.ofRows
private theorem box12112_19_gram490_run0_eq : (box12112_19_gram480_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_19_gram490_run0 := by decide +kernel

private theorem box12112_19_gram490_run : box12112_19_gram480_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_19_gram490_run0 :=
  box12112_19_gram490_run0_eq

private def box12112_19_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram490_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram490_left : Option (Grid 12) := box12112_19_gram490_leftRows.map Grid.ofRows
private theorem box12112_19_gram490_left_eq : splitChild? row12112Orientation.signs box12112_19_gram490_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram490_left := by decide +kernel

private def box12112_19_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram490_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram490_right : Option (Grid 12) := box12112_19_gram490_rightRows.map Grid.ofRows
private theorem box12112_19_gram490_right_eq : splitChild? row12112Orientation.signs box12112_19_gram490_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram490_right := by decide +kernel

private def box12112_19_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram490_left.bind (run row12112Orientation.signs 7 0x9021728592717521728386328132))).map Grid.toRows)
private def box12112_19_gram491_run0 : Option (Grid 12) := box12112_19_gram491_run0Rows.map Grid.ofRows
private theorem box12112_19_gram491_run0_eq : (box12112_19_gram490_left.bind (run row12112Orientation.signs 7 0x9021728592717521728386328132)) = box12112_19_gram491_run0 := by decide +kernel

private theorem box12112_19_gram491_run : box12112_19_gram490_left.bind (run row12112Orientation.signs 7 0x9021728592717521728386328132) = box12112_19_gram491_run0 :=
  box12112_19_gram491_run0_eq

private def box12112_19_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram491_run0 0 0 3 6 (5289043674036) false).map Grid.toRows)
private def box12112_19_gram491_left : Option (Grid 12) := box12112_19_gram491_leftRows.map Grid.ofRows
private theorem box12112_19_gram491_left_eq : splitChild? row12112Orientation.signs box12112_19_gram491_run0 0 0 3 6 (5289043674036) false = box12112_19_gram491_left := by decide +kernel

private def box12112_19_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram491_run0 0 0 3 6 (5289043674036) true).map Grid.toRows)
private def box12112_19_gram491_right : Option (Grid 12) := box12112_19_gram491_rightRows.map Grid.ofRows
private theorem box12112_19_gram491_right_eq : splitChild? row12112Orientation.signs box12112_19_gram491_run0 0 0 3 6 (5289043674036) true = box12112_19_gram491_right := by decide +kernel

private def box12112_19_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram491_left.bind (run row12112Orientation.signs 32 0x92869285826395628632927186906098829690657283918371838163906380638692958265829562936286328296928690718690706392719071768391838673906370639362863276326532613260326130))).map Grid.toRows)
private def box12112_19_gram492_run0 : Option (Grid 12) := box12112_19_gram492_run0Rows.map Grid.ofRows
private theorem box12112_19_gram492_run0_eq : (box12112_19_gram491_left.bind (run row12112Orientation.signs 32 0x92869285826395628632927186906098829690657283918371838163906380638692958265829562936286328296928690718690706392719071768391838673906370639362863276326532613260326130)) = box12112_19_gram492_run0 := by decide +kernel

private def box12112_19_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram492_run0.bind (run row12112Orientation.signs 9 0x928692858263956286329271869060988296))).map Grid.toRows)
private def box12112_19_gram492_run32 : Option (Grid 12) := box12112_19_gram492_run32Rows.map Grid.ofRows
private theorem box12112_19_gram492_run32_eq : (box12112_19_gram492_run0.bind (run row12112Orientation.signs 9 0x928692858263956286329271869060988296)) = box12112_19_gram492_run32 := by decide +kernel

private theorem box12112_19_gram492_run : box12112_19_gram491_left.bind (run row12112Orientation.signs 41 0x92869285826395628632927186906098829690657283918371838163906380638692958265829562936286328296928690718690706392719071768391838673906370639362863276326532613260326130) = box12112_19_gram492_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x92869285826395628632927186906098829690657283918371838163906380638692958265829562936286328296928690718690706392719071768391838673906370639362863276326532613260326130 box12112_19_gram492_run0_eq (box12112_19_gram492_run32_eq)

def box12112_19_gram492 : Tree 12 := .close 41 0x92869285826395628632927186906098829690657283918371838163906380638692958265829562936286328296928690718690706392719071768391838673906370639362863276326532613260326130
private theorem box12112_19_gram492_checked : box12112_19_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram492_run (by decide +kernel)

private def box12112_19_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram491_right.bind (run row12112Orientation.signs 12 0x869090719063706392717683918386739362613260326130))).map Grid.toRows)
private def box12112_19_gram493_run0 : Option (Grid 12) := box12112_19_gram493_run0Rows.map Grid.ofRows
private theorem box12112_19_gram493_run0_eq : (box12112_19_gram491_right.bind (run row12112Orientation.signs 12 0x869090719063706392717683918386739362613260326130)) = box12112_19_gram493_run0 := by decide +kernel

private theorem box12112_19_gram493_run : box12112_19_gram491_right.bind (run row12112Orientation.signs 12 0x869090719063706392717683918386739362613260326130) = box12112_19_gram493_run0 :=
  box12112_19_gram493_run0_eq

private def box12112_19_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram493_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram493_left : Option (Grid 12) := box12112_19_gram493_leftRows.map Grid.ofRows
private theorem box12112_19_gram493_left_eq : splitChild? row12112Orientation.signs box12112_19_gram493_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram493_left := by decide +kernel

private def box12112_19_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram493_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram493_right : Option (Grid 12) := box12112_19_gram493_rightRows.map Grid.ofRows
private theorem box12112_19_gram493_right_eq : splitChild? row12112Orientation.signs box12112_19_gram493_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram493_right := by decide +kernel

private def box12112_19_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram493_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_19_gram494_run0 : Option (Grid 12) := box12112_19_gram494_run0Rows.map Grid.ofRows
private theorem box12112_19_gram494_run0_eq : (box12112_19_gram493_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_19_gram494_run0 := by decide +kernel

private theorem box12112_19_gram494_run : box12112_19_gram493_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_19_gram494_run0 :=
  box12112_19_gram494_run0_eq

def box12112_19_gram494 : Tree 12 := .close 3 0x829692868632
private theorem box12112_19_gram494_checked : box12112_19_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram493_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram494_run (by decide +kernel)

private def box12112_19_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram493_right.bind (run row12112Orientation.signs 32 0x96416490643090866194918381636453658290829362927190714031432186905496928671838163806365829562439192719031869091839063806393629286869090639382936292868132))).map Grid.toRows)
private def box12112_19_gram495_run0 : Option (Grid 12) := box12112_19_gram495_run0Rows.map Grid.ofRows
private theorem box12112_19_gram495_run0_eq : (box12112_19_gram493_right.bind (run row12112Orientation.signs 32 0x96416490643090866194918381636453658290829362927190714031432186905496928671838163806365829562439192719031869091839063806393629286869090639382936292868132)) = box12112_19_gram495_run0 := by decide +kernel

private def box12112_19_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram495_run0.bind (run row12112Orientation.signs 6 0x964164906430908661949183))).map Grid.toRows)
private def box12112_19_gram495_run32 : Option (Grid 12) := box12112_19_gram495_run32Rows.map Grid.ofRows
private theorem box12112_19_gram495_run32_eq : (box12112_19_gram495_run0.bind (run row12112Orientation.signs 6 0x964164906430908661949183)) = box12112_19_gram495_run32 := by decide +kernel

private theorem box12112_19_gram495_run : box12112_19_gram493_right.bind (run row12112Orientation.signs 38 0x96416490643090866194918381636453658290829362927190714031432186905496928671838163806365829562439192719031869091839063806393629286869090639382936292868132) = box12112_19_gram495_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x96416490643090866194918381636453658290829362927190714031432186905496928671838163806365829562439192719031869091839063806393629286869090639382936292868132 box12112_19_gram495_run0_eq (box12112_19_gram495_run32_eq)

def box12112_19_gram495 : Tree 12 := .close 38 0x96416490643090866194918381636453658290829362927190714031432186905496928671838163806365829562439192719031869091839063806393629286869090639382936292868132
private theorem box12112_19_gram495_checked : box12112_19_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram495_run (by decide +kernel)

def box12112_19_gram493 : Tree 12 := .split 12 0x869090719063706392717683918386739362613260326130 2 8 (-104195473702613) box12112_19_gram494 box12112_19_gram495
private theorem box12112_19_gram493_checked : box12112_19_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram493_run box12112_19_gram493_left_eq box12112_19_gram493_right_eq box12112_19_gram494_checked box12112_19_gram495_checked

def box12112_19_gram491 : Tree 12 := .split 7 0x9021728592717521728386328132 3 6 (5289043674036) box12112_19_gram492 box12112_19_gram493
private theorem box12112_19_gram491_checked : box12112_19_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram490_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram491_run box12112_19_gram491_left_eq box12112_19_gram491_right_eq box12112_19_gram492_checked box12112_19_gram493_checked

private def box12112_19_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram490_right.bind (run row12112Orientation.signs 4 0x9271865281328032))).map Grid.toRows)
private def box12112_19_gram496_run0 : Option (Grid 12) := box12112_19_gram496_run0Rows.map Grid.ofRows
private theorem box12112_19_gram496_run0_eq : (box12112_19_gram490_right.bind (run row12112Orientation.signs 4 0x9271865281328032)) = box12112_19_gram496_run0 := by decide +kernel

private theorem box12112_19_gram496_run : box12112_19_gram490_right.bind (run row12112Orientation.signs 4 0x9271865281328032) = box12112_19_gram496_run0 :=
  box12112_19_gram496_run0_eq

private def box12112_19_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram496_run0 0 0 3 6 (5289043674036) false).map Grid.toRows)
private def box12112_19_gram496_left : Option (Grid 12) := box12112_19_gram496_leftRows.map Grid.ofRows
private theorem box12112_19_gram496_left_eq : splitChild? row12112Orientation.signs box12112_19_gram496_run0 0 0 3 6 (5289043674036) false = box12112_19_gram496_left := by decide +kernel

private def box12112_19_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram496_run0 0 0 3 6 (5289043674036) true).map Grid.toRows)
private def box12112_19_gram496_right : Option (Grid 12) := box12112_19_gram496_rightRows.map Grid.ofRows
private theorem box12112_19_gram496_right_eq : splitChild? row12112Orientation.signs box12112_19_gram496_run0 0 0 3 6 (5289043674036) true = box12112_19_gram496_right := by decide +kernel

private def box12112_19_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram496_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b37676838632867376327283726376838690906393629271907190219183706376839362b162653260326130))).map Grid.toRows)
private def box12112_19_gram497_run0 : Option (Grid 12) := box12112_19_gram497_run0Rows.map Grid.ofRows
private theorem box12112_19_gram497_run0_eq : (box12112_19_gram496_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b37676838632867376327283726376838690906393629271907190219183706376839362b162653260326130)) = box12112_19_gram497_run0 := by decide +kernel

private theorem box12112_19_gram497_run : box12112_19_gram496_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b37676838632867376327283726376838690906393629271907190219183706376839362b162653260326130) = box12112_19_gram497_run0 :=
  box12112_19_gram497_run0_eq

private def box12112_19_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram497_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram497_left : Option (Grid 12) := box12112_19_gram497_leftRows.map Grid.ofRows
private theorem box12112_19_gram497_left_eq : splitChild? row12112Orientation.signs box12112_19_gram497_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram497_left := by decide +kernel

private def box12112_19_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram497_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram497_right : Option (Grid 12) := box12112_19_gram497_rightRows.map Grid.ofRows
private theorem box12112_19_gram497_right_eq : splitChild? row12112Orientation.signs box12112_19_gram497_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram497_right := by decide +kernel

private def box12112_19_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram497_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b263906380639182b372936286909286b2638063b3728690b26390639382b37292719071b2639182b372936270329271928672837183b263806353825182b37286328132))).map Grid.toRows)
private def box12112_19_gram498_run0 : Option (Grid 12) := box12112_19_gram498_run0Rows.map Grid.ofRows
private theorem box12112_19_gram498_run0_eq : (box12112_19_gram497_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b263906380639182b372936286909286b2638063b3728690b26390639382b37292719071b2639182b372936270329271928672837183b263806353825182b37286328132)) = box12112_19_gram498_run0 := by decide +kernel

private def box12112_19_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram498_run0.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b2639063))).map Grid.toRows)
private def box12112_19_gram498_run32 : Option (Grid 12) := box12112_19_gram498_run32Rows.map Grid.ofRows
private theorem box12112_19_gram498_run32_eq : (box12112_19_gram498_run0.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b2639063)) = box12112_19_gram498_run32 := by decide +kernel

private def box12112_19_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram498_run32.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194))).map Grid.toRows)
private def box12112_19_gram498_run64 : Option (Grid 12) := box12112_19_gram498_run64Rows.map Grid.ofRows
private theorem box12112_19_gram498_run64_eq : (box12112_19_gram498_run32.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194)) = box12112_19_gram498_run64 := by decide +kernel

private theorem box12112_19_gram498_run : box12112_19_gram497_left.bind (run row12112Orientation.signs 78 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b263906380639182b372936286909286b2638063b3728690b26390639382b37292719071b2639182b372936270329271928672837183b263806353825182b37286328132) = box12112_19_gram498_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b263906380639182b372936286909286b2638063b3728690b26390639382b37292719071b2639182b372936270329271928672837183b263806353825182b37286328132 box12112_19_gram498_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b2639063 box12112_19_gram498_run32_eq (box12112_19_gram498_run64_eq))

def box12112_19_gram498 : Tree 12 := .close 78 0x21b7b1a5a194b563b263a98265829182b372a251a82186909286a194b26390638063a9829182b37293629071a25186909286a194b263906380639182b3729362907186909286b263906380639182b3729362907186909286b263906380639182b372936286909286b2638063b3728690b26390639382b37292719071b2639182b372936270329271928672837183b263806353825182b37286328132
private theorem box12112_19_gram498_checked : box12112_19_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram497_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram498_run (by decide +kernel)

private def box12112_19_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram497_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132))).map Grid.toRows)
private def box12112_19_gram499_run0 : Option (Grid 12) := box12112_19_gram499_run0Rows.map Grid.ofRows
private theorem box12112_19_gram499_run0_eq : (box12112_19_gram497_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132)) = box12112_19_gram499_run0 := by decide +kernel

private theorem box12112_19_gram499_run : box12112_19_gram497_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132) = box12112_19_gram499_run0 :=
  box12112_19_gram499_run0_eq

def box12112_19_gram499 : Tree 12 := .close 9 0x436264324281843143214310402142858132
private theorem box12112_19_gram499_checked : box12112_19_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram497_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram499_run (by decide +kernel)

def box12112_19_gram497 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b37676838632867376327283726376838690906393629271907190219183706376839362b162653260326130 2 8 (-81242858479229) box12112_19_gram498 box12112_19_gram499
private theorem box12112_19_gram497_checked : box12112_19_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram497_run box12112_19_gram497_left_eq box12112_19_gram497_right_eq box12112_19_gram498_checked box12112_19_gram499_checked

private def box12112_19_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram496_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b37272837263768386909063936292719071918370639362b16290217683b26360326130))).map Grid.toRows)
private def box12112_19_gram500_run0 : Option (Grid 12) := box12112_19_gram500_run0Rows.map Grid.ofRows
private theorem box12112_19_gram500_run0_eq : (box12112_19_gram496_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b37272837263768386909063936292719071918370639362b16290217683b26360326130)) = box12112_19_gram500_run0 := by decide +kernel

private theorem box12112_19_gram500_run : box12112_19_gram496_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b37272837263768386909063936292719071918370639362b16290217683b26360326130) = box12112_19_gram500_run0 :=
  box12112_19_gram500_run0_eq

private def box12112_19_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram500_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram500_left : Option (Grid 12) := box12112_19_gram500_leftRows.map Grid.ofRows
private theorem box12112_19_gram500_left_eq : splitChild? row12112Orientation.signs box12112_19_gram500_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram500_left := by decide +kernel

private def box12112_19_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram500_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram500_right : Option (Grid 12) := box12112_19_gram500_rightRows.map Grid.ofRows
private theorem box12112_19_gram500_right_eq : splitChild? row12112Orientation.signs box12112_19_gram500_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram500_right := by decide +kernel

private def box12112_19_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram500_left.bind (run row12112Orientation.signs 10 0xb263b3729286a194728371839182518286328132))).map Grid.toRows)
private def box12112_19_gram501_run0 : Option (Grid 12) := box12112_19_gram501_run0Rows.map Grid.ofRows
private theorem box12112_19_gram501_run0_eq : (box12112_19_gram500_left.bind (run row12112Orientation.signs 10 0xb263b3729286a194728371839182518286328132)) = box12112_19_gram501_run0 := by decide +kernel

private theorem box12112_19_gram501_run : box12112_19_gram500_left.bind (run row12112Orientation.signs 10 0xb263b3729286a194728371839182518286328132) = box12112_19_gram501_run0 :=
  box12112_19_gram501_run0_eq

private def box12112_19_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram501_run0 0 0 2 3 (94988223543480) false).map Grid.toRows)
private def box12112_19_gram501_left : Option (Grid 12) := box12112_19_gram501_leftRows.map Grid.ofRows
private theorem box12112_19_gram501_left_eq : splitChild? row12112Orientation.signs box12112_19_gram501_run0 0 0 2 3 (94988223543480) false = box12112_19_gram501_left := by decide +kernel

private def box12112_19_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram501_run0 0 0 2 3 (94988223543480) true).map Grid.toRows)
private def box12112_19_gram501_right : Option (Grid 12) := box12112_19_gram501_rightRows.map Grid.ofRows
private theorem box12112_19_gram501_right_eq : splitChild? row12112Orientation.signs box12112_19_gram501_run0 0 0 2 3 (94988223543480) true = box12112_19_gram501_right := by decide +kernel

private def box12112_19_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram501_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b563b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_19_gram502_run0 : Option (Grid 12) := box12112_19_gram502_run0Rows.map Grid.ofRows
private theorem box12112_19_gram502_run0_eq : (box12112_19_gram501_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b563b2636582538291825182b37286328132)) = box12112_19_gram502_run0 := by decide +kernel

private theorem box12112_19_gram502_run : box12112_19_gram501_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a194b563b2636582538291825182b37286328132) = box12112_19_gram502_run0 :=
  box12112_19_gram502_run0_eq

def box12112_19_gram502 : Tree 12 := .close 12 0x21b7b1a5a194b563b2636582538291825182b37286328132
private theorem box12112_19_gram502_checked : box12112_19_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram502_run (by decide +kernel)

private def box12112_19_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram501_right.bind (run row12112Orientation.signs 20 0x21b7b1a5a194728391837183b563b263a982658253825182b37293626532813251329271a2512130))).map Grid.toRows)
private def box12112_19_gram503_run0 : Option (Grid 12) := box12112_19_gram503_run0Rows.map Grid.ofRows
private theorem box12112_19_gram503_run0_eq : (box12112_19_gram501_right.bind (run row12112Orientation.signs 20 0x21b7b1a5a194728391837183b563b263a982658253825182b37293626532813251329271a2512130)) = box12112_19_gram503_run0 := by decide +kernel

private theorem box12112_19_gram503_run : box12112_19_gram501_right.bind (run row12112Orientation.signs 20 0x21b7b1a5a194728391837183b563b263a982658253825182b37293626532813251329271a2512130) = box12112_19_gram503_run0 :=
  box12112_19_gram503_run0_eq

def box12112_19_gram503 : Tree 12 := .close 20 0x21b7b1a5a194728391837183b563b263a982658253825182b37293626532813251329271a2512130
private theorem box12112_19_gram503_checked : box12112_19_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram503_run (by decide +kernel)

def box12112_19_gram501 : Tree 12 := .split 10 0xb263b3729286a194728371839182518286328132 2 3 (94988223543480) box12112_19_gram502 box12112_19_gram503
private theorem box12112_19_gram501_checked : box12112_19_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram501_run box12112_19_gram501_left_eq box12112_19_gram501_right_eq box12112_19_gram502_checked box12112_19_gram503_checked

private def box12112_19_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram500_right.bind (run row12112Orientation.signs 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b86365825182b37286328132))).map Grid.toRows)
private def box12112_19_gram504_run0 : Option (Grid 12) := box12112_19_gram504_run0Rows.map Grid.ofRows
private theorem box12112_19_gram504_run0_eq : (box12112_19_gram500_right.bind (run row12112Orientation.signs 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b86365825182b37286328132)) = box12112_19_gram504_run0 := by decide +kernel

private theorem box12112_19_gram504_run : box12112_19_gram500_right.bind (run row12112Orientation.signs 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b86365825182b37286328132) = box12112_19_gram504_run0 :=
  box12112_19_gram504_run0_eq

def box12112_19_gram504 : Tree 12 := .close 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b86365825182b37286328132
private theorem box12112_19_gram504_checked : box12112_19_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram504_run (by decide +kernel)

def box12112_19_gram500 : Tree 12 := .split 23 0xb263b372b263b372b263b37272837263768386909063936292719071918370639362b16290217683b26360326130 2 8 (-81242858479229) box12112_19_gram501 box12112_19_gram504
private theorem box12112_19_gram500_checked : box12112_19_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram500_run box12112_19_gram500_left_eq box12112_19_gram500_right_eq box12112_19_gram501_checked box12112_19_gram504_checked

def box12112_19_gram496 : Tree 12 := .split 4 0x9271865281328032 3 6 (5289043674036) box12112_19_gram497 box12112_19_gram500
private theorem box12112_19_gram496_checked : box12112_19_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram490_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram496_run box12112_19_gram496_left_eq box12112_19_gram496_right_eq box12112_19_gram497_checked box12112_19_gram500_checked

def box12112_19_gram490 : Tree 12 := .split 1 0x6532 2 8 (-92719166090921) box12112_19_gram491 box12112_19_gram496
private theorem box12112_19_gram490_checked : box12112_19_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram490_run box12112_19_gram490_left_eq box12112_19_gram490_right_eq box12112_19_gram491_checked box12112_19_gram496_checked

def box12112_19_gram480 : Tree 12 := .split 1 0x7283 3 6 (-6592856795991) box12112_19_gram481 box12112_19_gram490
private theorem box12112_19_gram480_checked : box12112_19_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram480_run box12112_19_gram480_left_eq box12112_19_gram480_right_eq box12112_19_gram481_checked box12112_19_gram490_checked

private def box12112_19_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram479_right.bind (run row12112Orientation.signs 9 0x432142304320438542855482842142858132))).map Grid.toRows)
private def box12112_19_gram505_run0 : Option (Grid 12) := box12112_19_gram505_run0Rows.map Grid.ofRows
private theorem box12112_19_gram505_run0_eq : (box12112_19_gram479_right.bind (run row12112Orientation.signs 9 0x432142304320438542855482842142858132)) = box12112_19_gram505_run0 := by decide +kernel

private theorem box12112_19_gram505_run : box12112_19_gram479_right.bind (run row12112Orientation.signs 9 0x432142304320438542855482842142858132) = box12112_19_gram505_run0 :=
  box12112_19_gram505_run0_eq

def box12112_19_gram505 : Tree 12 := .close 9 0x432142304320438542855482842142858132
private theorem box12112_19_gram505_checked : box12112_19_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram505_run (by decide +kernel)

def box12112_19_gram479 : Tree 12 := .split 6 0x513250325120506365326032 2 8 (-69766550867537) box12112_19_gram480 box12112_19_gram505
private theorem box12112_19_gram479_checked : box12112_19_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram471_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram479_run box12112_19_gram479_left_eq box12112_19_gram479_right_eq box12112_19_gram480_checked box12112_19_gram505_checked

def box12112_19_gram471 : Tree 12 := .split 15 0x213042103210213032102130321021303210213032102130321042532130 3 6 (-30356657736044) box12112_19_gram472 box12112_19_gram479
theorem box12112_19_gram471_checked : box12112_19_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram317_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram471_run box12112_19_gram471_left_eq box12112_19_gram471_right_eq box12112_19_gram472_checked box12112_19_gram479_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
