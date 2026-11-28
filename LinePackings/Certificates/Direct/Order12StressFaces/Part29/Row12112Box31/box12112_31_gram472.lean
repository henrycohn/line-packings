module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram472_run : box12112_31_gram416_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram416_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram416_right

private def box12112_31_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram416_right 0 0 3 6 (-48061712914222) false).map Grid.toRows)
private def box12112_31_gram472_left : Option (Grid 12) := box12112_31_gram472_leftRows.map Grid.ofRows
private theorem box12112_31_gram472_left_eq : splitChild? row12112Orientation.signs box12112_31_gram416_right 0 0 3 6 (-48061712914222) false = box12112_31_gram472_left := by decide +kernel

private def box12112_31_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram416_right 0 0 3 6 (-48061712914222) true).map Grid.toRows)
private def box12112_31_gram472_right : Option (Grid 12) := box12112_31_gram472_rightRows.map Grid.ofRows
private theorem box12112_31_gram472_right_eq : splitChild? row12112Orientation.signs box12112_31_gram416_right 0 0 3 6 (-48061712914222) true = box12112_31_gram472_right := by decide +kernel

private def box12112_31_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram472_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_31_gram473_run0 : Option (Grid 12) := box12112_31_gram473_run0Rows.map Grid.ofRows
private theorem box12112_31_gram473_run0_eq : (box12112_31_gram472_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_31_gram473_run0 := by decide +kernel

private theorem box12112_31_gram473_run : box12112_31_gram472_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_31_gram473_run0 :=
  box12112_31_gram473_run0_eq

private def box12112_31_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram473_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram473_left : Option (Grid 12) := box12112_31_gram473_leftRows.map Grid.ofRows
private theorem box12112_31_gram473_left_eq : splitChild? row12112Orientation.signs box12112_31_gram473_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram473_left := by decide +kernel

private def box12112_31_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram473_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram473_right : Option (Grid 12) := box12112_31_gram473_rightRows.map Grid.ofRows
private theorem box12112_31_gram473_right_eq : splitChild? row12112Orientation.signs box12112_31_gram473_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram473_right := by decide +kernel

private def box12112_31_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram473_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_31_gram474_run0 : Option (Grid 12) := box12112_31_gram474_run0Rows.map Grid.ofRows
private theorem box12112_31_gram474_run0_eq : (box12112_31_gram473_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_31_gram474_run0 := by decide +kernel

private theorem box12112_31_gram474_run : box12112_31_gram473_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_31_gram474_run0 :=
  box12112_31_gram474_run0_eq

private def box12112_31_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram474_run0 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram474_left : Option (Grid 12) := box12112_31_gram474_leftRows.map Grid.ofRows
private theorem box12112_31_gram474_left_eq : splitChild? row12112Orientation.signs box12112_31_gram474_run0 0 0 2 3 (77549299592455) false = box12112_31_gram474_left := by decide +kernel

private def box12112_31_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram474_run0 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram474_right : Option (Grid 12) := box12112_31_gram474_rightRows.map Grid.ofRows
private theorem box12112_31_gram474_right_eq : splitChild? row12112Orientation.signs box12112_31_gram474_run0 0 0 2 3 (77549299592455) true = box12112_31_gram474_right := by decide +kernel

private def box12112_31_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram474_left.bind (run row12112Orientation.signs 6 0x927181739172713272832130))).map Grid.toRows)
private def box12112_31_gram475_run0 : Option (Grid 12) := box12112_31_gram475_run0Rows.map Grid.ofRows
private theorem box12112_31_gram475_run0_eq : (box12112_31_gram474_left.bind (run row12112Orientation.signs 6 0x927181739172713272832130)) = box12112_31_gram475_run0 := by decide +kernel

private theorem box12112_31_gram475_run : box12112_31_gram474_left.bind (run row12112Orientation.signs 6 0x927181739172713272832130) = box12112_31_gram475_run0 :=
  box12112_31_gram475_run0_eq

private def box12112_31_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram475_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram475_left : Option (Grid 12) := box12112_31_gram475_leftRows.map Grid.ofRows
private theorem box12112_31_gram475_left_eq : splitChild? row12112Orientation.signs box12112_31_gram475_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram475_left := by decide +kernel

private def box12112_31_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram475_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram475_right : Option (Grid 12) := box12112_31_gram475_rightRows.map Grid.ofRows
private theorem box12112_31_gram475_right_eq : splitChild? row12112Orientation.signs box12112_31_gram475_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram475_right := by decide +kernel

private def box12112_31_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram475_left.bind (run row12112Orientation.signs 14 0x92859563659295829562936292718296729692867683867386326532))).map Grid.toRows)
private def box12112_31_gram476_run0 : Option (Grid 12) := box12112_31_gram476_run0Rows.map Grid.ofRows
private theorem box12112_31_gram476_run0_eq : (box12112_31_gram475_left.bind (run row12112Orientation.signs 14 0x92859563659295829562936292718296729692867683867386326532)) = box12112_31_gram476_run0 := by decide +kernel

private theorem box12112_31_gram476_run : box12112_31_gram475_left.bind (run row12112Orientation.signs 14 0x92859563659295829562936292718296729692867683867386326532) = box12112_31_gram476_run0 :=
  box12112_31_gram476_run0_eq

def box12112_31_gram476 : Tree 12 := .close 14 0x92859563659295829562936292718296729692867683867386326532
private theorem box12112_31_gram476_checked : box12112_31_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram475_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram476_run (by decide +kernel)

private def box12112_31_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram475_right.bind (run row12112Orientation.signs 8 0x95629362927191729286867372636532))).map Grid.toRows)
private def box12112_31_gram477_run0 : Option (Grid 12) := box12112_31_gram477_run0Rows.map Grid.ofRows
private theorem box12112_31_gram477_run0_eq : (box12112_31_gram475_right.bind (run row12112Orientation.signs 8 0x95629362927191729286867372636532)) = box12112_31_gram477_run0 := by decide +kernel

private theorem box12112_31_gram477_run : box12112_31_gram475_right.bind (run row12112Orientation.signs 8 0x95629362927191729286867372636532) = box12112_31_gram477_run0 :=
  box12112_31_gram477_run0_eq

private def box12112_31_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram477_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram477_left : Option (Grid 12) := box12112_31_gram477_leftRows.map Grid.ofRows
private theorem box12112_31_gram477_left_eq : splitChild? row12112Orientation.signs box12112_31_gram477_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram477_left := by decide +kernel

private def box12112_31_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram477_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram477_right : Option (Grid 12) := box12112_31_gram477_rightRows.map Grid.ofRows
private theorem box12112_31_gram477_right_eq : splitChild? row12112Orientation.signs box12112_31_gram477_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram477_right := by decide +kernel

private def box12112_31_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram477_left.bind (run row12112Orientation.signs 12 0x958295629271659882967296927676837283918386328132))).map Grid.toRows)
private def box12112_31_gram478_run0 : Option (Grid 12) := box12112_31_gram478_run0Rows.map Grid.ofRows
private theorem box12112_31_gram478_run0_eq : (box12112_31_gram477_left.bind (run row12112Orientation.signs 12 0x958295629271659882967296927676837283918386328132)) = box12112_31_gram478_run0 := by decide +kernel

private theorem box12112_31_gram478_run : box12112_31_gram477_left.bind (run row12112Orientation.signs 12 0x958295629271659882967296927676837283918386328132) = box12112_31_gram478_run0 :=
  box12112_31_gram478_run0_eq

def box12112_31_gram478 : Tree 12 := .close 12 0x958295629271659882967296927676837283918386328132
private theorem box12112_31_gram478_checked : box12112_31_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram477_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram478_run (by decide +kernel)

private def box12112_31_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram477_right.bind (run row12112Orientation.signs 13 0x8296928595639562936292719286728365825382918286328132))).map Grid.toRows)
private def box12112_31_gram479_run0 : Option (Grid 12) := box12112_31_gram479_run0Rows.map Grid.ofRows
private theorem box12112_31_gram479_run0_eq : (box12112_31_gram477_right.bind (run row12112Orientation.signs 13 0x8296928595639562936292719286728365825382918286328132)) = box12112_31_gram479_run0 := by decide +kernel

private theorem box12112_31_gram479_run : box12112_31_gram477_right.bind (run row12112Orientation.signs 13 0x8296928595639562936292719286728365825382918286328132) = box12112_31_gram479_run0 :=
  box12112_31_gram479_run0_eq

def box12112_31_gram479 : Tree 12 := .close 13 0x8296928595639562936292719286728365825382918286328132
private theorem box12112_31_gram479_checked : box12112_31_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram479_run (by decide +kernel)

def box12112_31_gram477 : Tree 12 := .split 8 0x95629362927191729286867372636532 2 8 (-108857933793625) box12112_31_gram478 box12112_31_gram479
private theorem box12112_31_gram477_checked : box12112_31_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram475_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram477_run box12112_31_gram477_left_eq box12112_31_gram477_right_eq box12112_31_gram478_checked box12112_31_gram479_checked

def box12112_31_gram475 : Tree 12 := .split 6 0x927181739172713272832130 3 6 (-59778102485298) box12112_31_gram476 box12112_31_gram477
private theorem box12112_31_gram475_checked : box12112_31_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram475_run box12112_31_gram475_left_eq box12112_31_gram475_right_eq box12112_31_gram476_checked box12112_31_gram477_checked

private def box12112_31_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram474_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_31_gram480_run0 : Option (Grid 12) := box12112_31_gram480_run0Rows.map Grid.ofRows
private theorem box12112_31_gram480_run0_eq : (box12112_31_gram474_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_31_gram480_run0 := by decide +kernel

private theorem box12112_31_gram480_run : box12112_31_gram474_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_31_gram480_run0 :=
  box12112_31_gram480_run0_eq

def box12112_31_gram480 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_31_gram480_checked : box12112_31_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram480_run (by decide +kernel)

def box12112_31_gram474 : Tree 12 := .split 2 0x72838632 2 3 (77549299592455) box12112_31_gram475 box12112_31_gram480
private theorem box12112_31_gram474_checked : box12112_31_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram474_run box12112_31_gram474_left_eq box12112_31_gram474_right_eq box12112_31_gram475_checked box12112_31_gram480_checked

private def box12112_31_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram473_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram481_run0 : Option (Grid 12) := box12112_31_gram481_run0Rows.map Grid.ofRows
private theorem box12112_31_gram481_run0_eq : (box12112_31_gram473_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram481_run0 := by decide +kernel

private theorem box12112_31_gram481_run : box12112_31_gram473_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram481_run0 :=
  box12112_31_gram481_run0_eq

private def box12112_31_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram481_run0 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram481_left : Option (Grid 12) := box12112_31_gram481_leftRows.map Grid.ofRows
private theorem box12112_31_gram481_left_eq : splitChild? row12112Orientation.signs box12112_31_gram481_run0 0 0 2 3 (77549299592455) false = box12112_31_gram481_left := by decide +kernel

private def box12112_31_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram481_run0 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram481_right : Option (Grid 12) := box12112_31_gram481_rightRows.map Grid.ofRows
private theorem box12112_31_gram481_right_eq : splitChild? row12112Orientation.signs box12112_31_gram481_run0 0 0 2 3 (77549299592455) true = box12112_31_gram481_right := by decide +kernel

private def box12112_31_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram481_left.bind (run row12112Orientation.signs 3 0x421060322130))).map Grid.toRows)
private def box12112_31_gram482_run0 : Option (Grid 12) := box12112_31_gram482_run0Rows.map Grid.ofRows
private theorem box12112_31_gram482_run0_eq : (box12112_31_gram481_left.bind (run row12112Orientation.signs 3 0x421060322130)) = box12112_31_gram482_run0 := by decide +kernel

private theorem box12112_31_gram482_run : box12112_31_gram481_left.bind (run row12112Orientation.signs 3 0x421060322130) = box12112_31_gram482_run0 :=
  box12112_31_gram482_run0_eq

private def box12112_31_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram482_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram482_left : Option (Grid 12) := box12112_31_gram482_leftRows.map Grid.ofRows
private theorem box12112_31_gram482_left_eq : splitChild? row12112Orientation.signs box12112_31_gram482_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram482_left := by decide +kernel

private def box12112_31_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram482_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram482_right : Option (Grid 12) := box12112_31_gram482_rightRows.map Grid.ofRows
private theorem box12112_31_gram482_right_eq : splitChild? row12112Orientation.signs box12112_31_gram482_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram482_right := by decide +kernel

private theorem box12112_31_gram483_run : box12112_31_gram482_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram482_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram482_left

private def box12112_31_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram482_left 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram483_left : Option (Grid 12) := box12112_31_gram483_leftRows.map Grid.ofRows
private theorem box12112_31_gram483_left_eq : splitChild? row12112Orientation.signs box12112_31_gram482_left 0 0 2 8 (-86448839603444) false = box12112_31_gram483_left := by decide +kernel

private def box12112_31_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram482_left 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram483_right : Option (Grid 12) := box12112_31_gram483_rightRows.map Grid.ofRows
private theorem box12112_31_gram483_right_eq : splitChild? row12112Orientation.signs box12112_31_gram482_left 0 0 2 8 (-86448839603444) true = box12112_31_gram483_right := by decide +kernel

private def box12112_31_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram483_left.bind (run row12112Orientation.signs 15 0x927692857683956395829382936292719286728371836582538286328132))).map Grid.toRows)
private def box12112_31_gram484_run0 : Option (Grid 12) := box12112_31_gram484_run0Rows.map Grid.ofRows
private theorem box12112_31_gram484_run0_eq : (box12112_31_gram483_left.bind (run row12112Orientation.signs 15 0x927692857683956395829382936292719286728371836582538286328132)) = box12112_31_gram484_run0 := by decide +kernel

private theorem box12112_31_gram484_run : box12112_31_gram483_left.bind (run row12112Orientation.signs 15 0x927692857683956395829382936292719286728371836582538286328132) = box12112_31_gram484_run0 :=
  box12112_31_gram484_run0_eq

def box12112_31_gram484 : Tree 12 := .close 15 0x927692857683956395829382936292719286728371836582538286328132
private theorem box12112_31_gram484_checked : box12112_31_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram483_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram484_run (by decide +kernel)

private def box12112_31_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram483_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_31_gram485_run0 : Option (Grid 12) := box12112_31_gram485_run0Rows.map Grid.ofRows
private theorem box12112_31_gram485_run0_eq : (box12112_31_gram483_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_31_gram485_run0 := by decide +kernel

private theorem box12112_31_gram485_run : box12112_31_gram483_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_31_gram485_run0 :=
  box12112_31_gram485_run0_eq

def box12112_31_gram485 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_31_gram485_checked : box12112_31_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram483_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram485_run (by decide +kernel)

def box12112_31_gram483 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram484 box12112_31_gram485
private theorem box12112_31_gram483_checked : box12112_31_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram482_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram483_run box12112_31_gram483_left_eq box12112_31_gram483_right_eq box12112_31_gram484_checked box12112_31_gram485_checked

private def box12112_31_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram482_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_31_gram486_run0 : Option (Grid 12) := box12112_31_gram486_run0Rows.map Grid.ofRows
private theorem box12112_31_gram486_run0_eq : (box12112_31_gram482_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_31_gram486_run0 := by decide +kernel

private theorem box12112_31_gram486_run : box12112_31_gram482_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_31_gram486_run0 :=
  box12112_31_gram486_run0_eq

private def box12112_31_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram486_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram486_left : Option (Grid 12) := box12112_31_gram486_leftRows.map Grid.ofRows
private theorem box12112_31_gram486_left_eq : splitChild? row12112Orientation.signs box12112_31_gram486_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram486_left := by decide +kernel

private def box12112_31_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram486_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram486_right : Option (Grid 12) := box12112_31_gram486_rightRows.map Grid.ofRows
private theorem box12112_31_gram486_right_eq : splitChild? row12112Orientation.signs box12112_31_gram486_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram486_right := by decide +kernel

private def box12112_31_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram486_left.bind (run row12112Orientation.signs 12 0x619464838453432143919182936292719286728386328132))).map Grid.toRows)
private def box12112_31_gram487_run0 : Option (Grid 12) := box12112_31_gram487_run0Rows.map Grid.ofRows
private theorem box12112_31_gram487_run0_eq : (box12112_31_gram486_left.bind (run row12112Orientation.signs 12 0x619464838453432143919182936292719286728386328132)) = box12112_31_gram487_run0 := by decide +kernel

private theorem box12112_31_gram487_run : box12112_31_gram486_left.bind (run row12112Orientation.signs 12 0x619464838453432143919182936292719286728386328132) = box12112_31_gram487_run0 :=
  box12112_31_gram487_run0_eq

def box12112_31_gram487 : Tree 12 := .close 12 0x619464838453432143919182936292719286728386328132
private theorem box12112_31_gram487_checked : box12112_31_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram486_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram487_run (by decide +kernel)

private def box12112_31_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram486_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_31_gram488_run0 : Option (Grid 12) := box12112_31_gram488_run0Rows.map Grid.ofRows
private theorem box12112_31_gram488_run0_eq : (box12112_31_gram486_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_31_gram488_run0 := by decide +kernel

private theorem box12112_31_gram488_run : box12112_31_gram486_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_31_gram488_run0 :=
  box12112_31_gram488_run0_eq

def box12112_31_gram488 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_31_gram488_checked : box12112_31_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram488_run (by decide +kernel)

def box12112_31_gram486 : Tree 12 := .split 1 0x6130 2 8 (-86448839603444) box12112_31_gram487 box12112_31_gram488
private theorem box12112_31_gram486_checked : box12112_31_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram482_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram486_run box12112_31_gram486_left_eq box12112_31_gram486_right_eq box12112_31_gram487_checked box12112_31_gram488_checked

def box12112_31_gram482 : Tree 12 := .split 3 0x421060322130 3 6 (-59778102485298) box12112_31_gram483 box12112_31_gram486
private theorem box12112_31_gram482_checked : box12112_31_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram482_run box12112_31_gram482_left_eq box12112_31_gram482_right_eq box12112_31_gram483_checked box12112_31_gram486_checked

private def box12112_31_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram481_right.bind (run row12112Orientation.signs 10 0x9271918291728132817371329286728386322130))).map Grid.toRows)
private def box12112_31_gram489_run0 : Option (Grid 12) := box12112_31_gram489_run0Rows.map Grid.ofRows
private theorem box12112_31_gram489_run0_eq : (box12112_31_gram481_right.bind (run row12112Orientation.signs 10 0x9271918291728132817371329286728386322130)) = box12112_31_gram489_run0 := by decide +kernel

private theorem box12112_31_gram489_run : box12112_31_gram481_right.bind (run row12112Orientation.signs 10 0x9271918291728132817371329286728386322130) = box12112_31_gram489_run0 :=
  box12112_31_gram489_run0_eq

private def box12112_31_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram489_run0 0 0 3 6 (-59778102485298) false).map Grid.toRows)
private def box12112_31_gram489_left : Option (Grid 12) := box12112_31_gram489_leftRows.map Grid.ofRows
private theorem box12112_31_gram489_left_eq : splitChild? row12112Orientation.signs box12112_31_gram489_run0 0 0 3 6 (-59778102485298) false = box12112_31_gram489_left := by decide +kernel

private def box12112_31_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram489_run0 0 0 3 6 (-59778102485298) true).map Grid.toRows)
private def box12112_31_gram489_right : Option (Grid 12) := box12112_31_gram489_rightRows.map Grid.ofRows
private theorem box12112_31_gram489_right_eq : splitChild? row12112Orientation.signs box12112_31_gram489_run0 0 0 3 6 (-59778102485298) true = box12112_31_gram489_right := by decide +kernel

private def box12112_31_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram489_left.bind (run row12112Orientation.signs 16 0x9865659395638692659295825382936286526598829692868673956286326532))).map Grid.toRows)
private def box12112_31_gram490_run0 : Option (Grid 12) := box12112_31_gram490_run0Rows.map Grid.ofRows
private theorem box12112_31_gram490_run0_eq : (box12112_31_gram489_left.bind (run row12112Orientation.signs 16 0x9865659395638692659295825382936286526598829692868673956286326532)) = box12112_31_gram490_run0 := by decide +kernel

private theorem box12112_31_gram490_run : box12112_31_gram489_left.bind (run row12112Orientation.signs 16 0x9865659395638692659295825382936286526598829692868673956286326532) = box12112_31_gram490_run0 :=
  box12112_31_gram490_run0_eq

def box12112_31_gram490 : Tree 12 := .close 16 0x9865659395638692659295825382936286526598829692868673956286326532
private theorem box12112_31_gram490_checked : box12112_31_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram490_run (by decide +kernel)

private def box12112_31_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram489_right.bind (run row12112Orientation.signs 8 0x95629362927191829286863286736532))).map Grid.toRows)
private def box12112_31_gram491_run0 : Option (Grid 12) := box12112_31_gram491_run0Rows.map Grid.ofRows
private theorem box12112_31_gram491_run0_eq : (box12112_31_gram489_right.bind (run row12112Orientation.signs 8 0x95629362927191829286863286736532)) = box12112_31_gram491_run0 := by decide +kernel

private theorem box12112_31_gram491_run : box12112_31_gram489_right.bind (run row12112Orientation.signs 8 0x95629362927191829286863286736532) = box12112_31_gram491_run0 :=
  box12112_31_gram491_run0_eq

private def box12112_31_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram491_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram491_left : Option (Grid 12) := box12112_31_gram491_leftRows.map Grid.ofRows
private theorem box12112_31_gram491_left_eq : splitChild? row12112Orientation.signs box12112_31_gram491_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram491_left := by decide +kernel

private def box12112_31_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram491_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram491_right : Option (Grid 12) := box12112_31_gram491_rightRows.map Grid.ofRows
private theorem box12112_31_gram491_right_eq : splitChild? row12112Orientation.signs box12112_31_gram491_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram491_right := by decide +kernel

private def box12112_31_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram491_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_31_gram492_run0 : Option (Grid 12) := box12112_31_gram492_run0Rows.map Grid.ofRows
private theorem box12112_31_gram492_run0_eq : (box12112_31_gram491_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_31_gram492_run0 := by decide +kernel

private theorem box12112_31_gram492_run : box12112_31_gram491_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_31_gram492_run0 :=
  box12112_31_gram492_run0_eq

def box12112_31_gram492 : Tree 12 := .close 3 0x829692858632
private theorem box12112_31_gram492_checked : box12112_31_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram492_run (by decide +kernel)

private def box12112_31_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram491_right.bind (run row12112Orientation.signs 12 0x829692859563958293826598928695639582658253828632))).map Grid.toRows)
private def box12112_31_gram493_run0 : Option (Grid 12) := box12112_31_gram493_run0Rows.map Grid.ofRows
private theorem box12112_31_gram493_run0_eq : (box12112_31_gram491_right.bind (run row12112Orientation.signs 12 0x829692859563958293826598928695639582658253828632)) = box12112_31_gram493_run0 := by decide +kernel

private theorem box12112_31_gram493_run : box12112_31_gram491_right.bind (run row12112Orientation.signs 12 0x829692859563958293826598928695639582658253828632) = box12112_31_gram493_run0 :=
  box12112_31_gram493_run0_eq

def box12112_31_gram493 : Tree 12 := .close 12 0x829692859563958293826598928695639582658253828632
private theorem box12112_31_gram493_checked : box12112_31_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram493_run (by decide +kernel)

def box12112_31_gram491 : Tree 12 := .split 8 0x95629362927191829286863286736532 2 8 (-86448839603444) box12112_31_gram492 box12112_31_gram493
private theorem box12112_31_gram491_checked : box12112_31_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram489_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram491_run box12112_31_gram491_left_eq box12112_31_gram491_right_eq box12112_31_gram492_checked box12112_31_gram493_checked

def box12112_31_gram489 : Tree 12 := .split 10 0x9271918291728132817371329286728386322130 3 6 (-59778102485298) box12112_31_gram490 box12112_31_gram491
private theorem box12112_31_gram489_checked : box12112_31_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram481_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram489_run box12112_31_gram489_left_eq box12112_31_gram489_right_eq box12112_31_gram490_checked box12112_31_gram491_checked

def box12112_31_gram481 : Tree 12 := .split 1 0x4285 2 3 (77549299592455) box12112_31_gram482 box12112_31_gram489
private theorem box12112_31_gram481_checked : box12112_31_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram481_run box12112_31_gram481_left_eq box12112_31_gram481_right_eq box12112_31_gram482_checked box12112_31_gram489_checked

def box12112_31_gram473 : Tree 12 := .split 2 0x86737263 2 8 (-97653386698534) box12112_31_gram474 box12112_31_gram481
private theorem box12112_31_gram473_checked : box12112_31_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram472_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram473_run box12112_31_gram473_left_eq box12112_31_gram473_right_eq box12112_31_gram474_checked box12112_31_gram481_checked

private def box12112_31_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram472_right.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_31_gram494_run0 : Option (Grid 12) := box12112_31_gram494_run0Rows.map Grid.ofRows
private theorem box12112_31_gram494_run0_eq : (box12112_31_gram472_right.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_31_gram494_run0 := by decide +kernel

private theorem box12112_31_gram494_run : box12112_31_gram472_right.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_31_gram494_run0 :=
  box12112_31_gram494_run0_eq

private def box12112_31_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram494_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram494_left : Option (Grid 12) := box12112_31_gram494_leftRows.map Grid.ofRows
private theorem box12112_31_gram494_left_eq : splitChild? row12112Orientation.signs box12112_31_gram494_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram494_left := by decide +kernel

private def box12112_31_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram494_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram494_right : Option (Grid 12) := box12112_31_gram494_rightRows.map Grid.ofRows
private theorem box12112_31_gram494_right_eq : splitChild? row12112Orientation.signs box12112_31_gram494_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram494_right := by decide +kernel

private def box12112_31_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram494_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram495_run0 : Option (Grid 12) := box12112_31_gram495_run0Rows.map Grid.ofRows
private theorem box12112_31_gram495_run0_eq : (box12112_31_gram494_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram495_run0 := by decide +kernel

private theorem box12112_31_gram495_run : box12112_31_gram494_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram495_run0 :=
  box12112_31_gram495_run0_eq

private def box12112_31_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram495_run0 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram495_left : Option (Grid 12) := box12112_31_gram495_leftRows.map Grid.ofRows
private theorem box12112_31_gram495_left_eq : splitChild? row12112Orientation.signs box12112_31_gram495_run0 0 0 2 3 (77549299592455) false = box12112_31_gram495_left := by decide +kernel

private def box12112_31_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram495_run0 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram495_right : Option (Grid 12) := box12112_31_gram495_rightRows.map Grid.ofRows
private theorem box12112_31_gram495_right_eq : splitChild? row12112Orientation.signs box12112_31_gram495_run0 0 0 2 3 (77549299592455) true = box12112_31_gram495_right := by decide +kernel

private def box12112_31_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram495_left.bind (run row12112Orientation.signs 8 0x81737132513272835162653261322130))).map Grid.toRows)
private def box12112_31_gram496_run0 : Option (Grid 12) := box12112_31_gram496_run0Rows.map Grid.ofRows
private theorem box12112_31_gram496_run0_eq : (box12112_31_gram495_left.bind (run row12112Orientation.signs 8 0x81737132513272835162653261322130)) = box12112_31_gram496_run0 := by decide +kernel

private theorem box12112_31_gram496_run : box12112_31_gram495_left.bind (run row12112Orientation.signs 8 0x81737132513272835162653261322130) = box12112_31_gram496_run0 :=
  box12112_31_gram496_run0_eq

private def box12112_31_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram496_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram496_left : Option (Grid 12) := box12112_31_gram496_leftRows.map Grid.ofRows
private theorem box12112_31_gram496_left_eq : splitChild? row12112Orientation.signs box12112_31_gram496_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram496_left := by decide +kernel

private def box12112_31_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram496_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram496_right : Option (Grid 12) := box12112_31_gram496_rightRows.map Grid.ofRows
private theorem box12112_31_gram496_right_eq : splitChild? row12112Orientation.signs box12112_31_gram496_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram496_right := by decide +kernel

private def box12112_31_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram496_left.bind (run row12112Orientation.signs 5 0x93629271867361326032))).map Grid.toRows)
private def box12112_31_gram497_run0 : Option (Grid 12) := box12112_31_gram497_run0Rows.map Grid.ofRows
private theorem box12112_31_gram497_run0_eq : (box12112_31_gram496_left.bind (run row12112Orientation.signs 5 0x93629271867361326032)) = box12112_31_gram497_run0 := by decide +kernel

private theorem box12112_31_gram497_run : box12112_31_gram496_left.bind (run row12112Orientation.signs 5 0x93629271867361326032) = box12112_31_gram497_run0 :=
  box12112_31_gram497_run0_eq

private def box12112_31_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram497_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram497_left : Option (Grid 12) := box12112_31_gram497_leftRows.map Grid.ofRows
private theorem box12112_31_gram497_left_eq : splitChild? row12112Orientation.signs box12112_31_gram497_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram497_left := by decide +kernel

private def box12112_31_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram497_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram497_right : Option (Grid 12) := box12112_31_gram497_rightRows.map Grid.ofRows
private theorem box12112_31_gram497_right_eq : splitChild? row12112Orientation.signs box12112_31_gram497_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram497_right := by decide +kernel

private def box12112_31_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram497_left.bind (run row12112Orientation.signs 17 0x61988196918681638692927161989286816386929172927192867283918386328132))).map Grid.toRows)
private def box12112_31_gram498_run0 : Option (Grid 12) := box12112_31_gram498_run0Rows.map Grid.ofRows
private theorem box12112_31_gram498_run0_eq : (box12112_31_gram497_left.bind (run row12112Orientation.signs 17 0x61988196918681638692927161989286816386929172927192867283918386328132)) = box12112_31_gram498_run0 := by decide +kernel

private theorem box12112_31_gram498_run : box12112_31_gram497_left.bind (run row12112Orientation.signs 17 0x61988196918681638692927161989286816386929172927192867283918386328132) = box12112_31_gram498_run0 :=
  box12112_31_gram498_run0_eq

def box12112_31_gram498 : Tree 12 := .close 17 0x61988196918681638692927161989286816386929172927192867283918386328132
private theorem box12112_31_gram498_checked : box12112_31_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram497_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram498_run (by decide +kernel)

private def box12112_31_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram497_right.bind (run row12112Orientation.signs 27 0x846242818641849064804210429640818690648090828491927190719031918293627132803270329271928672838063918286328132))).map Grid.toRows)
private def box12112_31_gram499_run0 : Option (Grid 12) := box12112_31_gram499_run0Rows.map Grid.ofRows
private theorem box12112_31_gram499_run0_eq : (box12112_31_gram497_right.bind (run row12112Orientation.signs 27 0x846242818641849064804210429640818690648090828491927190719031918293627132803270329271928672838063918286328132)) = box12112_31_gram499_run0 := by decide +kernel

private theorem box12112_31_gram499_run : box12112_31_gram497_right.bind (run row12112Orientation.signs 27 0x846242818641849064804210429640818690648090828491927190719031918293627132803270329271928672838063918286328132) = box12112_31_gram499_run0 :=
  box12112_31_gram499_run0_eq

def box12112_31_gram499 : Tree 12 := .close 27 0x846242818641849064804210429640818690648090828491927190719031918293627132803270329271928672838063918286328132
private theorem box12112_31_gram499_checked : box12112_31_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram497_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram499_run (by decide +kernel)

def box12112_31_gram497 : Tree 12 := .split 5 0x93629271867361326032 2 8 (-108857933793625) box12112_31_gram498 box12112_31_gram499
private theorem box12112_31_gram497_checked : box12112_31_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram497_run box12112_31_gram497_left_eq box12112_31_gram497_right_eq box12112_31_gram498_checked box12112_31_gram499_checked

private def box12112_31_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram496_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_31_gram500_run0 : Option (Grid 12) := box12112_31_gram500_run0Rows.map Grid.ofRows
private theorem box12112_31_gram500_run0_eq : (box12112_31_gram496_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_31_gram500_run0 := by decide +kernel

private theorem box12112_31_gram500_run : box12112_31_gram496_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_31_gram500_run0 :=
  box12112_31_gram500_run0_eq

private def box12112_31_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram500_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram500_left : Option (Grid 12) := box12112_31_gram500_leftRows.map Grid.ofRows
private theorem box12112_31_gram500_left_eq : splitChild? row12112Orientation.signs box12112_31_gram500_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram500_left := by decide +kernel

private def box12112_31_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram500_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram500_right : Option (Grid 12) := box12112_31_gram500_rightRows.map Grid.ofRows
private theorem box12112_31_gram500_right_eq : splitChild? row12112Orientation.signs box12112_31_gram500_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram500_right := by decide +kernel

private def box12112_31_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram500_left.bind (run row12112Orientation.signs 9 0x918381739362713292719286728386328132))).map Grid.toRows)
private def box12112_31_gram501_run0 : Option (Grid 12) := box12112_31_gram501_run0Rows.map Grid.ofRows
private theorem box12112_31_gram501_run0_eq : (box12112_31_gram500_left.bind (run row12112Orientation.signs 9 0x918381739362713292719286728386328132)) = box12112_31_gram501_run0 := by decide +kernel

private theorem box12112_31_gram501_run : box12112_31_gram500_left.bind (run row12112Orientation.signs 9 0x918381739362713292719286728386328132) = box12112_31_gram501_run0 :=
  box12112_31_gram501_run0_eq

private def box12112_31_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram501_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram501_left : Option (Grid 12) := box12112_31_gram501_leftRows.map Grid.ofRows
private theorem box12112_31_gram501_left_eq : splitChild? row12112Orientation.signs box12112_31_gram501_run0 0 0 2 3 (69695433681711) false = box12112_31_gram501_left := by decide +kernel

private def box12112_31_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram501_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram501_right : Option (Grid 12) := box12112_31_gram501_rightRows.map Grid.ofRows
private theorem box12112_31_gram501_right_eq : splitChild? row12112Orientation.signs box12112_31_gram501_run0 0 0 2 3 (69695433681711) true = box12112_31_gram501_right := by decide +kernel

private def box12112_31_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram501_left.bind (run row12112Orientation.signs 17 0x32616198819686929182927161989286728391837183936286328132613292712130))).map Grid.toRows)
private def box12112_31_gram502_run0 : Option (Grid 12) := box12112_31_gram502_run0Rows.map Grid.ofRows
private theorem box12112_31_gram502_run0_eq : (box12112_31_gram501_left.bind (run row12112Orientation.signs 17 0x32616198819686929182927161989286728391837183936286328132613292712130)) = box12112_31_gram502_run0 := by decide +kernel

private theorem box12112_31_gram502_run : box12112_31_gram501_left.bind (run row12112Orientation.signs 17 0x32616198819686929182927161989286728391837183936286328132613292712130) = box12112_31_gram502_run0 :=
  box12112_31_gram502_run0_eq

def box12112_31_gram502 : Tree 12 := .close 17 0x32616198819686929182927161989286728391837183936286328132613292712130
private theorem box12112_31_gram502_checked : box12112_31_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram502_run (by decide +kernel)

private def box12112_31_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram501_right.bind (run row12112Orientation.signs 4 0x8296863292712130))).map Grid.toRows)
private def box12112_31_gram503_run0 : Option (Grid 12) := box12112_31_gram503_run0Rows.map Grid.ofRows
private theorem box12112_31_gram503_run0_eq : (box12112_31_gram501_right.bind (run row12112Orientation.signs 4 0x8296863292712130)) = box12112_31_gram503_run0 := by decide +kernel

private theorem box12112_31_gram503_run : box12112_31_gram501_right.bind (run row12112Orientation.signs 4 0x8296863292712130) = box12112_31_gram503_run0 :=
  box12112_31_gram503_run0_eq

def box12112_31_gram503 : Tree 12 := .close 4 0x8296863292712130
private theorem box12112_31_gram503_checked : box12112_31_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram503_run (by decide +kernel)

def box12112_31_gram501 : Tree 12 := .split 9 0x918381739362713292719286728386328132 2 3 (69695433681711) box12112_31_gram502 box12112_31_gram503
private theorem box12112_31_gram501_checked : box12112_31_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram501_run box12112_31_gram501_left_eq box12112_31_gram501_right_eq box12112_31_gram502_checked box12112_31_gram503_checked

private def box12112_31_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram500_right.bind (run row12112Orientation.signs 7 0xa19491829286b165518286328132))).map Grid.toRows)
private def box12112_31_gram504_run0 : Option (Grid 12) := box12112_31_gram504_run0Rows.map Grid.ofRows
private theorem box12112_31_gram504_run0_eq : (box12112_31_gram500_right.bind (run row12112Orientation.signs 7 0xa19491829286b165518286328132)) = box12112_31_gram504_run0 := by decide +kernel

private theorem box12112_31_gram504_run : box12112_31_gram500_right.bind (run row12112Orientation.signs 7 0xa19491829286b165518286328132) = box12112_31_gram504_run0 :=
  box12112_31_gram504_run0_eq

private def box12112_31_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram504_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram504_left : Option (Grid 12) := box12112_31_gram504_leftRows.map Grid.ofRows
private theorem box12112_31_gram504_left_eq : splitChild? row12112Orientation.signs box12112_31_gram504_run0 0 0 2 3 (69695433681711) false = box12112_31_gram504_left := by decide +kernel

private def box12112_31_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram504_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram504_right : Option (Grid 12) := box12112_31_gram504_rightRows.map Grid.ofRows
private theorem box12112_31_gram504_right_eq : splitChild? row12112Orientation.signs box12112_31_gram504_run0 0 0 2 3 (69695433681711) true = box12112_31_gram504_right := by decide +kernel

private def box12112_31_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram504_left.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b263a9829182b372653271329271a251a8219286b276a194768372837183b263a982538291825182863281329271a2512130))).map Grid.toRows)
private def box12112_31_gram505_run0 : Option (Grid 12) := box12112_31_gram505_run0Rows.map Grid.ofRows
private theorem box12112_31_gram505_run0_eq : (box12112_31_gram504_left.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b263a9829182b372653271329271a251a8219286b276a194768372837183b263a982538291825182863281329271a2512130)) = box12112_31_gram505_run0 := by decide +kernel

private theorem box12112_31_gram505_run : box12112_31_gram504_left.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b263a9829182b372653271329271a251a8219286b276a194768372837183b263a982538291825182863281329271a2512130) = box12112_31_gram505_run0 :=
  box12112_31_gram505_run0_eq

def box12112_31_gram505 : Tree 12 := .close 29 0x21b7b1a5a194b563b263a9829182b372653271329271a251a8219286b276a194768372837183b263a982538291825182863281329271a2512130
private theorem box12112_31_gram505_checked : box12112_31_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram504_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram505_run (by decide +kernel)

private def box12112_31_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram504_right.bind (run row12112Orientation.signs 14 0x63216198819686929182927161989286728371838632813261322130))).map Grid.toRows)
private def box12112_31_gram506_run0 : Option (Grid 12) := box12112_31_gram506_run0Rows.map Grid.ofRows
private theorem box12112_31_gram506_run0_eq : (box12112_31_gram504_right.bind (run row12112Orientation.signs 14 0x63216198819686929182927161989286728371838632813261322130)) = box12112_31_gram506_run0 := by decide +kernel

private theorem box12112_31_gram506_run : box12112_31_gram504_right.bind (run row12112Orientation.signs 14 0x63216198819686929182927161989286728371838632813261322130) = box12112_31_gram506_run0 :=
  box12112_31_gram506_run0_eq

def box12112_31_gram506 : Tree 12 := .close 14 0x63216198819686929182927161989286728371838632813261322130
private theorem box12112_31_gram506_checked : box12112_31_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram504_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram506_run (by decide +kernel)

def box12112_31_gram504 : Tree 12 := .split 7 0xa19491829286b165518286328132 2 3 (69695433681711) box12112_31_gram505 box12112_31_gram506
private theorem box12112_31_gram504_checked : box12112_31_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram500_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram504_run box12112_31_gram504_left_eq box12112_31_gram504_right_eq box12112_31_gram505_checked box12112_31_gram506_checked

def box12112_31_gram500 : Tree 12 := .split 1 0x8673 2 8 (-108857933793625) box12112_31_gram501 box12112_31_gram504
private theorem box12112_31_gram500_checked : box12112_31_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram500_run box12112_31_gram500_left_eq box12112_31_gram500_right_eq box12112_31_gram501_checked box12112_31_gram504_checked

def box12112_31_gram496 : Tree 12 := .split 8 0x81737132513272835162653261322130 3 6 (-36345323343147) box12112_31_gram497 box12112_31_gram500
private theorem box12112_31_gram496_checked : box12112_31_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram496_run box12112_31_gram496_left_eq box12112_31_gram496_right_eq box12112_31_gram497_checked box12112_31_gram500_checked

private def box12112_31_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram495_right.bind (run row12112Orientation.signs 24 0x927692857683956286526598829695628632927182969172713292719286728391837263936286326532813292712130))).map Grid.toRows)
private def box12112_31_gram507_run0 : Option (Grid 12) := box12112_31_gram507_run0Rows.map Grid.ofRows
private theorem box12112_31_gram507_run0_eq : (box12112_31_gram495_right.bind (run row12112Orientation.signs 24 0x927692857683956286526598829695628632927182969172713292719286728391837263936286326532813292712130)) = box12112_31_gram507_run0 := by decide +kernel

private theorem box12112_31_gram507_run : box12112_31_gram495_right.bind (run row12112Orientation.signs 24 0x927692857683956286526598829695628632927182969172713292719286728391837263936286326532813292712130) = box12112_31_gram507_run0 :=
  box12112_31_gram507_run0_eq

def box12112_31_gram507 : Tree 12 := .close 24 0x927692857683956286526598829695628632927182969172713292719286728391837263936286326532813292712130
private theorem box12112_31_gram507_checked : box12112_31_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram495_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram507_run (by decide +kernel)

def box12112_31_gram495 : Tree 12 := .split 1 0x7283 2 3 (77549299592455) box12112_31_gram496 box12112_31_gram507
private theorem box12112_31_gram495_checked : box12112_31_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram495_run box12112_31_gram495_left_eq box12112_31_gram495_right_eq box12112_31_gram496_checked box12112_31_gram507_checked

private theorem box12112_31_gram508_run : box12112_31_gram494_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram494_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram494_right

private def box12112_31_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram494_right 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram508_left : Option (Grid 12) := box12112_31_gram508_leftRows.map Grid.ofRows
private theorem box12112_31_gram508_left_eq : splitChild? row12112Orientation.signs box12112_31_gram494_right 0 0 2 3 (77549299592455) false = box12112_31_gram508_left := by decide +kernel

private def box12112_31_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram494_right 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram508_right : Option (Grid 12) := box12112_31_gram508_rightRows.map Grid.ofRows
private theorem box12112_31_gram508_right_eq : splitChild? row12112Orientation.signs box12112_31_gram494_right 0 0 2 3 (77549299592455) true = box12112_31_gram508_right := by decide +kernel

private def box12112_31_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram508_left.bind (run row12112Orientation.signs 5 0x42105062653260322130))).map Grid.toRows)
private def box12112_31_gram509_run0 : Option (Grid 12) := box12112_31_gram509_run0Rows.map Grid.ofRows
private theorem box12112_31_gram509_run0_eq : (box12112_31_gram508_left.bind (run row12112Orientation.signs 5 0x42105062653260322130)) = box12112_31_gram509_run0 := by decide +kernel

private theorem box12112_31_gram509_run : box12112_31_gram508_left.bind (run row12112Orientation.signs 5 0x42105062653260322130) = box12112_31_gram509_run0 :=
  box12112_31_gram509_run0_eq

private def box12112_31_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram509_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram509_left : Option (Grid 12) := box12112_31_gram509_leftRows.map Grid.ofRows
private theorem box12112_31_gram509_left_eq : splitChild? row12112Orientation.signs box12112_31_gram509_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram509_left := by decide +kernel

private def box12112_31_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram509_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram509_right : Option (Grid 12) := box12112_31_gram509_rightRows.map Grid.ofRows
private theorem box12112_31_gram509_right_eq : splitChild? row12112Orientation.signs box12112_31_gram509_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram509_right := by decide +kernel

private theorem box12112_31_gram510_run : box12112_31_gram509_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram509_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram509_left

private def box12112_31_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram509_left 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram510_left : Option (Grid 12) := box12112_31_gram510_leftRows.map Grid.ofRows
private theorem box12112_31_gram510_left_eq : splitChild? row12112Orientation.signs box12112_31_gram509_left 0 0 2 8 (-86448839603444) false = box12112_31_gram510_left := by decide +kernel

private def box12112_31_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram509_left 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram510_right : Option (Grid 12) := box12112_31_gram510_rightRows.map Grid.ofRows
private theorem box12112_31_gram510_right_eq : splitChild? row12112Orientation.signs box12112_31_gram509_left 0 0 2 8 (-86448839603444) true = box12112_31_gram510_right := by decide +kernel

private def box12112_31_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram510_left.bind (run row12112Orientation.signs 11 0x95828491918292719286728371835082863281328032))).map Grid.toRows)
private def box12112_31_gram511_run0 : Option (Grid 12) := box12112_31_gram511_run0Rows.map Grid.ofRows
private theorem box12112_31_gram511_run0_eq : (box12112_31_gram510_left.bind (run row12112Orientation.signs 11 0x95828491918292719286728371835082863281328032)) = box12112_31_gram511_run0 := by decide +kernel

private theorem box12112_31_gram511_run : box12112_31_gram510_left.bind (run row12112Orientation.signs 11 0x95828491918292719286728371835082863281328032) = box12112_31_gram511_run0 :=
  box12112_31_gram511_run0_eq

private def box12112_31_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram511_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram511_left : Option (Grid 12) := box12112_31_gram511_leftRows.map Grid.ofRows
private theorem box12112_31_gram511_left_eq : splitChild? row12112Orientation.signs box12112_31_gram511_run0 0 0 2 3 (69695433681711) false = box12112_31_gram511_left := by decide +kernel

private def box12112_31_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram511_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram511_right : Option (Grid 12) := box12112_31_gram511_rightRows.map Grid.ofRows
private theorem box12112_31_gram511_right_eq : splitChild? row12112Orientation.signs box12112_31_gram511_run0 0 0 2 3 (69695433681711) true = box12112_31_gram511_right := by decide +kernel

private def box12112_31_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram511_left.bind (run row12112Orientation.signs 15 0x806464838491439143814081846191829362863281326132803260322130))).map Grid.toRows)
private def box12112_31_gram512_run0 : Option (Grid 12) := box12112_31_gram512_run0Rows.map Grid.ofRows
private theorem box12112_31_gram512_run0_eq : (box12112_31_gram511_left.bind (run row12112Orientation.signs 15 0x806464838491439143814081846191829362863281326132803260322130)) = box12112_31_gram512_run0 := by decide +kernel

private theorem box12112_31_gram512_run : box12112_31_gram511_left.bind (run row12112Orientation.signs 15 0x806464838491439143814081846191829362863281326132803260322130) = box12112_31_gram512_run0 :=
  box12112_31_gram512_run0_eq

def box12112_31_gram512 : Tree 12 := .close 15 0x806464838491439143814081846191829362863281326132803260322130
private theorem box12112_31_gram512_checked : box12112_31_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram511_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram512_run (by decide +kernel)

private def box12112_31_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram511_right.bind (run row12112Orientation.signs 19 0x9480846086406430431090868491408190719182908290528632813280327032603292712130))).map Grid.toRows)
private def box12112_31_gram513_run0 : Option (Grid 12) := box12112_31_gram513_run0Rows.map Grid.ofRows
private theorem box12112_31_gram513_run0_eq : (box12112_31_gram511_right.bind (run row12112Orientation.signs 19 0x9480846086406430431090868491408190719182908290528632813280327032603292712130)) = box12112_31_gram513_run0 := by decide +kernel

private theorem box12112_31_gram513_run : box12112_31_gram511_right.bind (run row12112Orientation.signs 19 0x9480846086406430431090868491408190719182908290528632813280327032603292712130) = box12112_31_gram513_run0 :=
  box12112_31_gram513_run0_eq

def box12112_31_gram513 : Tree 12 := .close 19 0x9480846086406430431090868491408190719182908290528632813280327032603292712130
private theorem box12112_31_gram513_checked : box12112_31_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram513_run (by decide +kernel)

def box12112_31_gram511 : Tree 12 := .split 11 0x95828491918292719286728371835082863281328032 2 3 (69695433681711) box12112_31_gram512 box12112_31_gram513
private theorem box12112_31_gram511_checked : box12112_31_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram511_run box12112_31_gram511_left_eq box12112_31_gram511_right_eq box12112_31_gram512_checked box12112_31_gram513_checked

private def box12112_31_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram510_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_31_gram514_run0 : Option (Grid 12) := box12112_31_gram514_run0Rows.map Grid.ofRows
private theorem box12112_31_gram514_run0_eq : (box12112_31_gram510_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_31_gram514_run0 := by decide +kernel

private theorem box12112_31_gram514_run : box12112_31_gram510_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_31_gram514_run0 :=
  box12112_31_gram514_run0_eq

def box12112_31_gram514 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_31_gram514_checked : box12112_31_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram510_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram514_run (by decide +kernel)

def box12112_31_gram510 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram511 box12112_31_gram514
private theorem box12112_31_gram510_checked : box12112_31_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram509_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram510_run box12112_31_gram510_left_eq box12112_31_gram510_right_eq box12112_31_gram511_checked box12112_31_gram514_checked

private theorem box12112_31_gram515_run : box12112_31_gram509_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram509_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram509_right

private def box12112_31_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram509_right 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram515_left : Option (Grid 12) := box12112_31_gram515_leftRows.map Grid.ofRows
private theorem box12112_31_gram515_left_eq : splitChild? row12112Orientation.signs box12112_31_gram509_right 0 0 2 8 (-86448839603444) false = box12112_31_gram515_left := by decide +kernel

private def box12112_31_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram509_right 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram515_right : Option (Grid 12) := box12112_31_gram515_rightRows.map Grid.ofRows
private theorem box12112_31_gram515_right_eq : splitChild? row12112Orientation.signs box12112_31_gram509_right 0 0 2 8 (-86448839603444) true = box12112_31_gram515_right := by decide +kernel

private theorem box12112_31_gram516_run : box12112_31_gram515_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram515_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram515_left

private def box12112_31_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram515_left 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram516_left : Option (Grid 12) := box12112_31_gram516_leftRows.map Grid.ofRows
private theorem box12112_31_gram516_left_eq : splitChild? row12112Orientation.signs box12112_31_gram515_left 0 0 2 3 (69695433681711) false = box12112_31_gram516_left := by decide +kernel

private def box12112_31_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram515_left 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram516_right : Option (Grid 12) := box12112_31_gram516_rightRows.map Grid.ofRows
private theorem box12112_31_gram516_right_eq : splitChild? row12112Orientation.signs box12112_31_gram515_left 0 0 2 3 (69695433681711) true = box12112_31_gram516_right := by decide +kernel

private def box12112_31_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram516_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_31_gram517_run0 : Option (Grid 12) := box12112_31_gram517_run0Rows.map Grid.ofRows
private theorem box12112_31_gram517_run0_eq : (box12112_31_gram516_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_31_gram517_run0 := by decide +kernel

private theorem box12112_31_gram517_run : box12112_31_gram516_left.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_31_gram517_run0 :=
  box12112_31_gram517_run0_eq

def box12112_31_gram517 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_31_gram517_checked : box12112_31_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram517_run (by decide +kernel)

private def box12112_31_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram516_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_31_gram518_run0 : Option (Grid 12) := box12112_31_gram518_run0Rows.map Grid.ofRows
private theorem box12112_31_gram518_run0_eq : (box12112_31_gram516_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_31_gram518_run0 := by decide +kernel

private theorem box12112_31_gram518_run : box12112_31_gram516_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_31_gram518_run0 :=
  box12112_31_gram518_run0_eq

def box12112_31_gram518 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_31_gram518_checked : box12112_31_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram518_run (by decide +kernel)

def box12112_31_gram516 : Tree 12 := .split 0 0x0 2 3 (69695433681711) box12112_31_gram517 box12112_31_gram518
private theorem box12112_31_gram516_checked : box12112_31_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram516_run box12112_31_gram516_left_eq box12112_31_gram516_right_eq box12112_31_gram517_checked box12112_31_gram518_checked

private def box12112_31_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram515_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_31_gram519_run0 : Option (Grid 12) := box12112_31_gram519_run0Rows.map Grid.ofRows
private theorem box12112_31_gram519_run0_eq : (box12112_31_gram515_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_31_gram519_run0 := by decide +kernel

private theorem box12112_31_gram519_run : box12112_31_gram515_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_31_gram519_run0 :=
  box12112_31_gram519_run0_eq

def box12112_31_gram519 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_31_gram519_checked : box12112_31_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram515_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram519_run (by decide +kernel)

def box12112_31_gram515 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram516 box12112_31_gram519
private theorem box12112_31_gram515_checked : box12112_31_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram509_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram515_run box12112_31_gram515_left_eq box12112_31_gram515_right_eq box12112_31_gram516_checked box12112_31_gram519_checked

def box12112_31_gram509 : Tree 12 := .split 5 0x42105062653260322130 3 6 (-36345323343147) box12112_31_gram510 box12112_31_gram515
private theorem box12112_31_gram509_checked : box12112_31_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram508_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram509_run box12112_31_gram509_left_eq box12112_31_gram509_right_eq box12112_31_gram510_checked box12112_31_gram515_checked

private def box12112_31_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram508_right.bind (run row12112Orientation.signs 14 0x51328173516371327032613051204210728350636532613260322130))).map Grid.toRows)
private def box12112_31_gram520_run0 : Option (Grid 12) := box12112_31_gram520_run0Rows.map Grid.ofRows
private theorem box12112_31_gram520_run0_eq : (box12112_31_gram508_right.bind (run row12112Orientation.signs 14 0x51328173516371327032613051204210728350636532613260322130)) = box12112_31_gram520_run0 := by decide +kernel

private theorem box12112_31_gram520_run : box12112_31_gram508_right.bind (run row12112Orientation.signs 14 0x51328173516371327032613051204210728350636532613260322130) = box12112_31_gram520_run0 :=
  box12112_31_gram520_run0_eq

private def box12112_31_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram520_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram520_left : Option (Grid 12) := box12112_31_gram520_leftRows.map Grid.ofRows
private theorem box12112_31_gram520_left_eq : splitChild? row12112Orientation.signs box12112_31_gram520_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram520_left := by decide +kernel

private def box12112_31_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram520_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram520_right : Option (Grid 12) := box12112_31_gram520_rightRows.map Grid.ofRows
private theorem box12112_31_gram520_right_eq : splitChild? row12112Orientation.signs box12112_31_gram520_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram520_right := by decide +kernel

private def box12112_31_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram520_left.bind (run row12112Orientation.signs 7 0x9271928686738632653261326032))).map Grid.toRows)
private def box12112_31_gram521_run0 : Option (Grid 12) := box12112_31_gram521_run0Rows.map Grid.ofRows
private theorem box12112_31_gram521_run0_eq : (box12112_31_gram520_left.bind (run row12112Orientation.signs 7 0x9271928686738632653261326032)) = box12112_31_gram521_run0 := by decide +kernel

private theorem box12112_31_gram521_run : box12112_31_gram520_left.bind (run row12112Orientation.signs 7 0x9271928686738632653261326032) = box12112_31_gram521_run0 :=
  box12112_31_gram521_run0_eq

private def box12112_31_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram521_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram521_left : Option (Grid 12) := box12112_31_gram521_leftRows.map Grid.ofRows
private theorem box12112_31_gram521_left_eq : splitChild? row12112Orientation.signs box12112_31_gram521_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram521_left := by decide +kernel

private def box12112_31_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram521_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram521_right : Option (Grid 12) := box12112_31_gram521_rightRows.map Grid.ofRows
private theorem box12112_31_gram521_right_eq : splitChild? row12112Orientation.signs box12112_31_gram521_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram521_right := by decide +kernel

private def box12112_31_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram521_left.bind (run row12112Orientation.signs 15 0x321021988296819692868692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_31_gram522_run0 : Option (Grid 12) := box12112_31_gram522_run0Rows.map Grid.ofRows
private theorem box12112_31_gram522_run0_eq : (box12112_31_gram521_left.bind (run row12112Orientation.signs 15 0x321021988296819692868692918292716198928672837183918286328132)) = box12112_31_gram522_run0 := by decide +kernel

private theorem box12112_31_gram522_run : box12112_31_gram521_left.bind (run row12112Orientation.signs 15 0x321021988296819692868692918292716198928672837183918286328132) = box12112_31_gram522_run0 :=
  box12112_31_gram522_run0_eq

def box12112_31_gram522 : Tree 12 := .close 15 0x321021988296819692868692918292716198928672837183918286328132
private theorem box12112_31_gram522_checked : box12112_31_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram522_run (by decide +kernel)

private def box12112_31_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram521_right.bind (run row12112Orientation.signs 25 0x8462845242814251549664836582956284914391927186909182908293629062907190219286718391825182863281328032))).map Grid.toRows)
private def box12112_31_gram523_run0 : Option (Grid 12) := box12112_31_gram523_run0Rows.map Grid.ofRows
private theorem box12112_31_gram523_run0_eq : (box12112_31_gram521_right.bind (run row12112Orientation.signs 25 0x8462845242814251549664836582956284914391927186909182908293629062907190219286718391825182863281328032)) = box12112_31_gram523_run0 := by decide +kernel

private theorem box12112_31_gram523_run : box12112_31_gram521_right.bind (run row12112Orientation.signs 25 0x8462845242814251549664836582956284914391927186909182908293629062907190219286718391825182863281328032) = box12112_31_gram523_run0 :=
  box12112_31_gram523_run0_eq

def box12112_31_gram523 : Tree 12 := .close 25 0x8462845242814251549664836582956284914391927186909182908293629062907190219286718391825182863281328032
private theorem box12112_31_gram523_checked : box12112_31_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram523_run (by decide +kernel)

def box12112_31_gram521 : Tree 12 := .split 7 0x9271928686738632653261326032 2 8 (-86448839603444) box12112_31_gram522 box12112_31_gram523
private theorem box12112_31_gram521_checked : box12112_31_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram520_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram521_run box12112_31_gram521_left_eq box12112_31_gram521_right_eq box12112_31_gram522_checked box12112_31_gram523_checked

private def box12112_31_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram520_right.bind (run row12112Orientation.signs 5 0x92718673763261326032))).map Grid.toRows)
private def box12112_31_gram524_run0 : Option (Grid 12) := box12112_31_gram524_run0Rows.map Grid.ofRows
private theorem box12112_31_gram524_run0_eq : (box12112_31_gram520_right.bind (run row12112Orientation.signs 5 0x92718673763261326032)) = box12112_31_gram524_run0 := by decide +kernel

private theorem box12112_31_gram524_run : box12112_31_gram520_right.bind (run row12112Orientation.signs 5 0x92718673763261326032) = box12112_31_gram524_run0 :=
  box12112_31_gram524_run0_eq

private def box12112_31_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram524_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram524_left : Option (Grid 12) := box12112_31_gram524_leftRows.map Grid.ofRows
private theorem box12112_31_gram524_left_eq : splitChild? row12112Orientation.signs box12112_31_gram524_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram524_left := by decide +kernel

private def box12112_31_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram524_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram524_right : Option (Grid 12) := box12112_31_gram524_rightRows.map Grid.ofRows
private theorem box12112_31_gram524_right_eq : splitChild? row12112Orientation.signs box12112_31_gram524_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram524_right := by decide +kernel

private def box12112_31_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram524_left.bind (run row12112Orientation.signs 27 0x619464818690648061989086869290528491927190719286869295829182508290628032703292719286728371838063918286328132))).map Grid.toRows)
private def box12112_31_gram525_run0 : Option (Grid 12) := box12112_31_gram525_run0Rows.map Grid.ofRows
private theorem box12112_31_gram525_run0_eq : (box12112_31_gram524_left.bind (run row12112Orientation.signs 27 0x619464818690648061989086869290528491927190719286869295829182508290628032703292719286728371838063918286328132)) = box12112_31_gram525_run0 := by decide +kernel

private theorem box12112_31_gram525_run : box12112_31_gram524_left.bind (run row12112Orientation.signs 27 0x619464818690648061989086869290528491927190719286869295829182508290628032703292719286728371838063918286328132) = box12112_31_gram525_run0 :=
  box12112_31_gram525_run0_eq

def box12112_31_gram525 : Tree 12 := .close 27 0x619464818690648061989086869290528491927190719286869295829182508290628032703292719286728371838063918286328132
private theorem box12112_31_gram525_checked : box12112_31_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram524_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram525_run (by decide +kernel)

private def box12112_31_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram524_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_31_gram526_run0 : Option (Grid 12) := box12112_31_gram526_run0Rows.map Grid.ofRows
private theorem box12112_31_gram526_run0_eq : (box12112_31_gram524_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_31_gram526_run0 := by decide +kernel

private theorem box12112_31_gram526_run : box12112_31_gram524_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_31_gram526_run0 :=
  box12112_31_gram526_run0_eq

private def box12112_31_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram526_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram526_left : Option (Grid 12) := box12112_31_gram526_leftRows.map Grid.ofRows
private theorem box12112_31_gram526_left_eq : splitChild? row12112Orientation.signs box12112_31_gram526_run0 0 0 2 3 (85403165503199) false = box12112_31_gram526_left := by decide +kernel

private def box12112_31_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram526_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram526_right : Option (Grid 12) := box12112_31_gram526_rightRows.map Grid.ofRows
private theorem box12112_31_gram526_right_eq : splitChild? row12112Orientation.signs box12112_31_gram526_run0 0 0 2 3 (85403165503199) true = box12112_31_gram526_right := by decide +kernel

private def box12112_31_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram526_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram527_run0 : Option (Grid 12) := box12112_31_gram527_run0Rows.map Grid.ofRows
private theorem box12112_31_gram527_run0_eq : (box12112_31_gram526_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram527_run0 := by decide +kernel

private theorem box12112_31_gram527_run : box12112_31_gram526_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram527_run0 :=
  box12112_31_gram527_run0_eq

def box12112_31_gram527 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram527_checked : box12112_31_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram526_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram527_run (by decide +kernel)

private def box12112_31_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram526_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram528_run0 : Option (Grid 12) := box12112_31_gram528_run0Rows.map Grid.ofRows
private theorem box12112_31_gram528_run0_eq : (box12112_31_gram526_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram528_run0 := by decide +kernel

private theorem box12112_31_gram528_run : box12112_31_gram526_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram528_run0 :=
  box12112_31_gram528_run0_eq

def box12112_31_gram528 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram528_checked : box12112_31_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram526_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram528_run (by decide +kernel)

def box12112_31_gram526 : Tree 12 := .split 2 0x42858132 2 3 (85403165503199) box12112_31_gram527 box12112_31_gram528
private theorem box12112_31_gram526_checked : box12112_31_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram526_run box12112_31_gram526_left_eq box12112_31_gram526_right_eq box12112_31_gram527_checked box12112_31_gram528_checked

def box12112_31_gram524 : Tree 12 := .split 5 0x92718673763261326032 2 8 (-86448839603444) box12112_31_gram525 box12112_31_gram526
private theorem box12112_31_gram524_checked : box12112_31_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram520_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram524_run box12112_31_gram524_left_eq box12112_31_gram524_right_eq box12112_31_gram525_checked box12112_31_gram526_checked

def box12112_31_gram520 : Tree 12 := .split 14 0x51328173516371327032613051204210728350636532613260322130 3 6 (-36345323343147) box12112_31_gram521 box12112_31_gram524
private theorem box12112_31_gram520_checked : box12112_31_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram508_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram520_run box12112_31_gram520_left_eq box12112_31_gram520_right_eq box12112_31_gram521_checked box12112_31_gram524_checked

def box12112_31_gram508 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram509 box12112_31_gram520
private theorem box12112_31_gram508_checked : box12112_31_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram508_run box12112_31_gram508_left_eq box12112_31_gram508_right_eq box12112_31_gram509_checked box12112_31_gram520_checked

def box12112_31_gram494 : Tree 12 := .split 4 0x6130867372636032 2 8 (-97653386698534) box12112_31_gram495 box12112_31_gram508
private theorem box12112_31_gram494_checked : box12112_31_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram472_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram494_run box12112_31_gram494_left_eq box12112_31_gram494_right_eq box12112_31_gram495_checked box12112_31_gram508_checked

def box12112_31_gram472 : Tree 12 := .split 0 0x0 3 6 (-48061712914222) box12112_31_gram473 box12112_31_gram494
theorem box12112_31_gram472_checked : box12112_31_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram472_run box12112_31_gram472_left_eq box12112_31_gram472_right_eq box12112_31_gram473_checked box12112_31_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
