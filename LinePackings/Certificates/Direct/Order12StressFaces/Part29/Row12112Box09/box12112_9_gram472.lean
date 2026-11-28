module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_9_gram472_run : box12112_9_gram471_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram471_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram471_left

private def box12112_9_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram471_left 0 0 3 6 (61209304010476) false).map Grid.toRows)
private def box12112_9_gram472_left : Option (Grid 12) := box12112_9_gram472_leftRows.map Grid.ofRows
private theorem box12112_9_gram472_left_eq : splitChild? row12112Orientation.signs box12112_9_gram471_left 0 0 3 6 (61209304010476) false = box12112_9_gram472_left := by decide +kernel

private def box12112_9_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram471_left 0 0 3 6 (61209304010476) true).map Grid.toRows)
private def box12112_9_gram472_right : Option (Grid 12) := box12112_9_gram472_rightRows.map Grid.ofRows
private theorem box12112_9_gram472_right_eq : splitChild? row12112Orientation.signs box12112_9_gram471_left 0 0 3 6 (61209304010476) true = box12112_9_gram472_right := by decide +kernel

private def box12112_9_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram472_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_9_gram473_run0 : Option (Grid 12) := box12112_9_gram473_run0Rows.map Grid.ofRows
private theorem box12112_9_gram473_run0_eq : (box12112_9_gram472_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_9_gram473_run0 := by decide +kernel

private theorem box12112_9_gram473_run : box12112_9_gram472_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_9_gram473_run0 :=
  box12112_9_gram473_run0_eq

private def box12112_9_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram473_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram473_left : Option (Grid 12) := box12112_9_gram473_leftRows.map Grid.ofRows
private theorem box12112_9_gram473_left_eq : splitChild? row12112Orientation.signs box12112_9_gram473_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram473_left := by decide +kernel

private def box12112_9_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram473_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram473_right : Option (Grid 12) := box12112_9_gram473_rightRows.map Grid.ofRows
private theorem box12112_9_gram473_right_eq : splitChild? row12112Orientation.signs box12112_9_gram473_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram473_right := by decide +kernel

private theorem box12112_9_gram474_run : box12112_9_gram473_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram473_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram473_left

private def box12112_9_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram473_left 0 0 2 3 (51440008553332) false).map Grid.toRows)
private def box12112_9_gram474_left : Option (Grid 12) := box12112_9_gram474_leftRows.map Grid.ofRows
private theorem box12112_9_gram474_left_eq : splitChild? row12112Orientation.signs box12112_9_gram473_left 0 0 2 3 (51440008553332) false = box12112_9_gram474_left := by decide +kernel

private def box12112_9_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram473_left 0 0 2 3 (51440008553332) true).map Grid.toRows)
private def box12112_9_gram474_right : Option (Grid 12) := box12112_9_gram474_rightRows.map Grid.ofRows
private theorem box12112_9_gram474_right_eq : splitChild? row12112Orientation.signs box12112_9_gram473_left 0 0 2 3 (51440008553332) true = box12112_9_gram474_right := by decide +kernel

private def box12112_9_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram474_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532))).map Grid.toRows)
private def box12112_9_gram475_run0 : Option (Grid 12) := box12112_9_gram475_run0Rows.map Grid.ofRows
private theorem box12112_9_gram475_run0_eq : (box12112_9_gram474_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532)) = box12112_9_gram475_run0 := by decide +kernel

private theorem box12112_9_gram475_run : box12112_9_gram474_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532) = box12112_9_gram475_run0 :=
  box12112_9_gram475_run0_eq

def box12112_9_gram475 : Tree 12 := .close 6 0x63b776836382863286526532
private theorem box12112_9_gram475_checked : box12112_9_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram474_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram475_run (by decide +kernel)

private def box12112_9_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram474_right.bind (run row12112Orientation.signs 3 0x516261322130))).map Grid.toRows)
private def box12112_9_gram476_run0 : Option (Grid 12) := box12112_9_gram476_run0Rows.map Grid.ofRows
private theorem box12112_9_gram476_run0_eq : (box12112_9_gram474_right.bind (run row12112Orientation.signs 3 0x516261322130)) = box12112_9_gram476_run0 := by decide +kernel

private theorem box12112_9_gram476_run : box12112_9_gram474_right.bind (run row12112Orientation.signs 3 0x516261322130) = box12112_9_gram476_run0 :=
  box12112_9_gram476_run0_eq

private def box12112_9_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram476_run0 0 0 3 6 (37138344233359) false).map Grid.toRows)
private def box12112_9_gram476_left : Option (Grid 12) := box12112_9_gram476_leftRows.map Grid.ofRows
private theorem box12112_9_gram476_left_eq : splitChild? row12112Orientation.signs box12112_9_gram476_run0 0 0 3 6 (37138344233359) false = box12112_9_gram476_left := by decide +kernel

private def box12112_9_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram476_run0 0 0 3 6 (37138344233359) true).map Grid.toRows)
private def box12112_9_gram476_right : Option (Grid 12) := box12112_9_gram476_rightRows.map Grid.ofRows
private theorem box12112_9_gram476_right_eq : splitChild? row12112Orientation.signs box12112_9_gram476_run0 0 0 3 6 (37138344233359) true = box12112_9_gram476_right := by decide +kernel

private def box12112_9_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram476_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_9_gram477_run0 : Option (Grid 12) := box12112_9_gram477_run0Rows.map Grid.ofRows
private theorem box12112_9_gram477_run0_eq : (box12112_9_gram476_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_9_gram477_run0 := by decide +kernel

private theorem box12112_9_gram477_run : box12112_9_gram476_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_9_gram477_run0 :=
  box12112_9_gram477_run0_eq

private def box12112_9_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram477_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram477_left : Option (Grid 12) := box12112_9_gram477_leftRows.map Grid.ofRows
private theorem box12112_9_gram477_left_eq : splitChild? row12112Orientation.signs box12112_9_gram477_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram477_left := by decide +kernel

private def box12112_9_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram477_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram477_right : Option (Grid 12) := box12112_9_gram477_rightRows.map Grid.ofRows
private theorem box12112_9_gram477_right_eq : splitChild? row12112Orientation.signs box12112_9_gram477_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram477_right := by decide +kernel

private def box12112_9_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram477_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram478_run0 : Option (Grid 12) := box12112_9_gram478_run0Rows.map Grid.ofRows
private theorem box12112_9_gram478_run0_eq : (box12112_9_gram477_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram478_run0 := by decide +kernel

private theorem box12112_9_gram478_run : box12112_9_gram477_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram478_run0 :=
  box12112_9_gram478_run0_eq

private def box12112_9_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram478_run0 0 0 2 3 (67938010509756) false).map Grid.toRows)
private def box12112_9_gram478_left : Option (Grid 12) := box12112_9_gram478_leftRows.map Grid.ofRows
private theorem box12112_9_gram478_left_eq : splitChild? row12112Orientation.signs box12112_9_gram478_run0 0 0 2 3 (67938010509756) false = box12112_9_gram478_left := by decide +kernel

private def box12112_9_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram478_run0 0 0 2 3 (67938010509756) true).map Grid.toRows)
private def box12112_9_gram478_right : Option (Grid 12) := box12112_9_gram478_rightRows.map Grid.ofRows
private theorem box12112_9_gram478_right_eq : splitChild? row12112Orientation.signs box12112_9_gram478_run0 0 0 2 3 (67938010509756) true = box12112_9_gram478_right := by decide +kernel

private def box12112_9_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram478_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130))).map Grid.toRows)
private def box12112_9_gram479_run0 : Option (Grid 12) := box12112_9_gram479_run0Rows.map Grid.ofRows
private theorem box12112_9_gram479_run0_eq : (box12112_9_gram478_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130)) = box12112_9_gram479_run0 := by decide +kernel

private theorem box12112_9_gram479_run : box12112_9_gram478_left.bind (run row12112Orientation.signs 9 0x819484619182863286526532813261322130) = box12112_9_gram479_run0 :=
  box12112_9_gram479_run0_eq

def box12112_9_gram479 : Tree 12 := .close 9 0x819484619182863286526532813261322130
private theorem box12112_9_gram479_checked : box12112_9_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram478_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram479_run (by decide +kernel)

private def box12112_9_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram478_right.bind (run row12112Orientation.signs 11 0x902191839362b1628652815281325132927172302130))).map Grid.toRows)
private def box12112_9_gram480_run0 : Option (Grid 12) := box12112_9_gram480_run0Rows.map Grid.ofRows
private theorem box12112_9_gram480_run0_eq : (box12112_9_gram478_right.bind (run row12112Orientation.signs 11 0x902191839362b1628652815281325132927172302130)) = box12112_9_gram480_run0 := by decide +kernel

private theorem box12112_9_gram480_run : box12112_9_gram478_right.bind (run row12112Orientation.signs 11 0x902191839362b1628652815281325132927172302130) = box12112_9_gram480_run0 :=
  box12112_9_gram480_run0_eq

private def box12112_9_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram480_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram480_left : Option (Grid 12) := box12112_9_gram480_leftRows.map Grid.ofRows
private theorem box12112_9_gram480_left_eq : splitChild? row12112Orientation.signs box12112_9_gram480_run0 0 0 3 6 (25102864344801) false = box12112_9_gram480_left := by decide +kernel

private def box12112_9_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram480_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram480_right : Option (Grid 12) := box12112_9_gram480_rightRows.map Grid.ofRows
private theorem box12112_9_gram480_right_eq : splitChild? row12112Orientation.signs box12112_9_gram480_run0 0 0 3 6 (25102864344801) true = box12112_9_gram480_right := by decide +kernel

private def box12112_9_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram480_left.bind (run row12112Orientation.signs 15 0xb372b263b3727283b26372b6b37676838632869090717063768390626032))).map Grid.toRows)
private def box12112_9_gram481_run0 : Option (Grid 12) := box12112_9_gram481_run0Rows.map Grid.ofRows
private theorem box12112_9_gram481_run0_eq : (box12112_9_gram480_left.bind (run row12112Orientation.signs 15 0xb372b263b3727283b26372b6b37676838632869090717063768390626032)) = box12112_9_gram481_run0 := by decide +kernel

private theorem box12112_9_gram481_run : box12112_9_gram480_left.bind (run row12112Orientation.signs 15 0xb372b263b3727283b26372b6b37676838632869090717063768390626032) = box12112_9_gram481_run0 :=
  box12112_9_gram481_run0_eq

private def box12112_9_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram481_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram481_left : Option (Grid 12) := box12112_9_gram481_leftRows.map Grid.ofRows
private theorem box12112_9_gram481_left_eq : splitChild? row12112Orientation.signs box12112_9_gram481_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram481_left := by decide +kernel

private def box12112_9_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram481_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram481_right : Option (Grid 12) := box12112_9_gram481_rightRows.map Grid.ofRows
private theorem box12112_9_gram481_right_eq : splitChild? row12112Orientation.signs box12112_9_gram481_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram481_right := by decide +kernel

private def box12112_9_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram481_left.bind (run row12112Orientation.signs 9 0x21b7b1a5a19472837183b563918251828132))).map Grid.toRows)
private def box12112_9_gram482_run0 : Option (Grid 12) := box12112_9_gram482_run0Rows.map Grid.ofRows
private theorem box12112_9_gram482_run0_eq : (box12112_9_gram481_left.bind (run row12112Orientation.signs 9 0x21b7b1a5a19472837183b563918251828132)) = box12112_9_gram482_run0 := by decide +kernel

private theorem box12112_9_gram482_run : box12112_9_gram481_left.bind (run row12112Orientation.signs 9 0x21b7b1a5a19472837183b563918251828132) = box12112_9_gram482_run0 :=
  box12112_9_gram482_run0_eq

def box12112_9_gram482 : Tree 12 := .close 9 0x21b7b1a5a19472837183b563918251828132
private theorem box12112_9_gram482_checked : box12112_9_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram482_run (by decide +kernel)

private def box12112_9_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram481_right.bind (run row12112Orientation.signs 11 0xb1a5a194b563658253829182518286326532b1328132))).map Grid.toRows)
private def box12112_9_gram483_run0 : Option (Grid 12) := box12112_9_gram483_run0Rows.map Grid.ofRows
private theorem box12112_9_gram483_run0_eq : (box12112_9_gram481_right.bind (run row12112Orientation.signs 11 0xb1a5a194b563658253829182518286326532b1328132)) = box12112_9_gram483_run0 := by decide +kernel

private theorem box12112_9_gram483_run : box12112_9_gram481_right.bind (run row12112Orientation.signs 11 0xb1a5a194b563658253829182518286326532b1328132) = box12112_9_gram483_run0 :=
  box12112_9_gram483_run0_eq

def box12112_9_gram483 : Tree 12 := .close 11 0xb1a5a194b563658253829182518286326532b1328132
private theorem box12112_9_gram483_checked : box12112_9_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram483_run (by decide +kernel)

def box12112_9_gram481 : Tree 12 := .split 15 0xb372b263b3727283b26372b6b37676838632869090717063768390626032 2 8 (-100340092529788) box12112_9_gram482 box12112_9_gram483
private theorem box12112_9_gram481_checked : box12112_9_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram481_run box12112_9_gram481_left_eq box12112_9_gram481_right_eq box12112_9_gram482_checked box12112_9_gram483_checked

private def box12112_9_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram480_right.bind (run row12112Orientation.signs 24 0x7263b37276b3b263b372b2637263653276b3b372b263b372b263b3727283b26372637683869090717063768390626032))).map Grid.toRows)
private def box12112_9_gram484_run0 : Option (Grid 12) := box12112_9_gram484_run0Rows.map Grid.ofRows
private theorem box12112_9_gram484_run0_eq : (box12112_9_gram480_right.bind (run row12112Orientation.signs 24 0x7263b37276b3b263b372b2637263653276b3b372b263b372b263b3727283b26372637683869090717063768390626032)) = box12112_9_gram484_run0 := by decide +kernel

private theorem box12112_9_gram484_run : box12112_9_gram480_right.bind (run row12112Orientation.signs 24 0x7263b37276b3b263b372b2637263653276b3b372b263b372b263b3727283b26372637683869090717063768390626032) = box12112_9_gram484_run0 :=
  box12112_9_gram484_run0_eq

private def box12112_9_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram484_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram484_left : Option (Grid 12) := box12112_9_gram484_leftRows.map Grid.ofRows
private theorem box12112_9_gram484_left_eq : splitChild? row12112Orientation.signs box12112_9_gram484_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram484_left := by decide +kernel

private def box12112_9_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram484_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram484_right : Option (Grid 12) := box12112_9_gram484_rightRows.map Grid.ofRows
private theorem box12112_9_gram484_right_eq : splitChild? row12112Orientation.signs box12112_9_gram484_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram484_right := by decide +kernel

private def box12112_9_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram484_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563538291825182b372b1328132))).map Grid.toRows)
private def box12112_9_gram485_run0 : Option (Grid 12) := box12112_9_gram485_run0Rows.map Grid.ofRows
private theorem box12112_9_gram485_run0_eq : (box12112_9_gram484_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563538291825182b372b1328132)) = box12112_9_gram485_run0 := by decide +kernel

private theorem box12112_9_gram485_run : box12112_9_gram484_left.bind (run row12112Orientation.signs 9 0xb1a5a194b563538291825182b372b1328132) = box12112_9_gram485_run0 :=
  box12112_9_gram485_run0_eq

def box12112_9_gram485 : Tree 12 := .close 9 0xb1a5a194b563538291825182b372b1328132
private theorem box12112_9_gram485_checked : box12112_9_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram484_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram485_run (by decide +kernel)

private def box12112_9_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram484_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56391825182b1328132))).map Grid.toRows)
private def box12112_9_gram486_run0 : Option (Grid 12) := box12112_9_gram486_run0Rows.map Grid.ofRows
private theorem box12112_9_gram486_run0_eq : (box12112_9_gram484_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56391825182b1328132)) = box12112_9_gram486_run0 := by decide +kernel

private theorem box12112_9_gram486_run : box12112_9_gram484_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56391825182b1328132) = box12112_9_gram486_run0 :=
  box12112_9_gram486_run0_eq

def box12112_9_gram486 : Tree 12 := .close 7 0xb1a5a194b56391825182b1328132
private theorem box12112_9_gram486_checked : box12112_9_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram484_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram486_run (by decide +kernel)

def box12112_9_gram484 : Tree 12 := .split 24 0x7263b37276b3b263b372b2637263653276b3b372b263b372b263b3727283b26372637683869090717063768390626032 2 8 (-100340092529788) box12112_9_gram485 box12112_9_gram486
private theorem box12112_9_gram484_checked : box12112_9_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram484_run box12112_9_gram484_left_eq box12112_9_gram484_right_eq box12112_9_gram485_checked box12112_9_gram486_checked

def box12112_9_gram480 : Tree 12 := .split 11 0x902191839362b1628652815281325132927172302130 3 6 (25102864344801) box12112_9_gram481 box12112_9_gram484
private theorem box12112_9_gram480_checked : box12112_9_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram480_run box12112_9_gram480_left_eq box12112_9_gram480_right_eq box12112_9_gram481_checked box12112_9_gram484_checked

def box12112_9_gram478 : Tree 12 := .split 1 0x7283 2 3 (67938010509756) box12112_9_gram479 box12112_9_gram480
private theorem box12112_9_gram478_checked : box12112_9_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram477_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram478_run box12112_9_gram478_left_eq box12112_9_gram478_right_eq box12112_9_gram479_checked box12112_9_gram480_checked

private def box12112_9_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram477_right.bind (run row12112Orientation.signs 32 0x21b7b186b1a5a19472837183b873b563b26382638163658263829182618286326532813251322130b387538692863286b873b86382638163658263826182b37286327281b2637263816386528132))).map Grid.toRows)
private def box12112_9_gram487_run0 : Option (Grid 12) := box12112_9_gram487_run0Rows.map Grid.ofRows
private theorem box12112_9_gram487_run0_eq : (box12112_9_gram477_right.bind (run row12112Orientation.signs 32 0x21b7b186b1a5a19472837183b873b563b26382638163658263829182618286326532813251322130b387538692863286b873b86382638163658263826182b37286327281b2637263816386528132)) = box12112_9_gram487_run0 := by decide +kernel

private def box12112_9_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram487_run0.bind (run row12112Orientation.signs 7 0x21b7b186b1a5a19472837183b873))).map Grid.toRows)
private def box12112_9_gram487_run32 : Option (Grid 12) := box12112_9_gram487_run32Rows.map Grid.ofRows
private theorem box12112_9_gram487_run32_eq : (box12112_9_gram487_run0.bind (run row12112Orientation.signs 7 0x21b7b186b1a5a19472837183b873)) = box12112_9_gram487_run32 := by decide +kernel

private theorem box12112_9_gram487_run : box12112_9_gram477_right.bind (run row12112Orientation.signs 39 0x21b7b186b1a5a19472837183b873b563b26382638163658263829182618286326532813251322130b387538692863286b873b86382638163658263826182b37286327281b2637263816386528132) = box12112_9_gram487_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x21b7b186b1a5a19472837183b873b563b26382638163658263829182618286326532813251322130b387538692863286b873b86382638163658263826182b37286327281b2637263816386528132 box12112_9_gram487_run0_eq (box12112_9_gram487_run32_eq)

def box12112_9_gram487 : Tree 12 := .close 39 0x21b7b186b1a5a19472837183b873b563b26382638163658263829182618286326532813251322130b387538692863286b873b86382638163658263826182b37286327281b2637263816386528132
private theorem box12112_9_gram487_checked : box12112_9_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram477_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram487_run (by decide +kernel)

def box12112_9_gram477 : Tree 12 := .split 1 0x7683 2 8 (-88640651402745) box12112_9_gram478 box12112_9_gram487
private theorem box12112_9_gram477_checked : box12112_9_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram476_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram477_run box12112_9_gram477_left_eq box12112_9_gram477_right_eq box12112_9_gram478_checked box12112_9_gram487_checked

private def box12112_9_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram476_right.bind (run row12112Orientation.signs 4 0x7563726376836532))).map Grid.toRows)
private def box12112_9_gram488_run0 : Option (Grid 12) := box12112_9_gram488_run0Rows.map Grid.ofRows
private theorem box12112_9_gram488_run0_eq : (box12112_9_gram476_right.bind (run row12112Orientation.signs 4 0x7563726376836532)) = box12112_9_gram488_run0 := by decide +kernel

private theorem box12112_9_gram488_run : box12112_9_gram476_right.bind (run row12112Orientation.signs 4 0x7563726376836532) = box12112_9_gram488_run0 :=
  box12112_9_gram488_run0_eq

private def box12112_9_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram488_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram488_left : Option (Grid 12) := box12112_9_gram488_leftRows.map Grid.ofRows
private theorem box12112_9_gram488_left_eq : splitChild? row12112Orientation.signs box12112_9_gram488_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram488_left := by decide +kernel

private def box12112_9_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram488_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram488_right : Option (Grid 12) := box12112_9_gram488_rightRows.map Grid.ofRows
private theorem box12112_9_gram488_right_eq : splitChild? row12112Orientation.signs box12112_9_gram488_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram488_right := by decide +kernel

private def box12112_9_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram488_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_9_gram489_run0 : Option (Grid 12) := box12112_9_gram489_run0Rows.map Grid.ofRows
private theorem box12112_9_gram489_run0_eq : (box12112_9_gram488_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_9_gram489_run0 := by decide +kernel

private theorem box12112_9_gram489_run : box12112_9_gram488_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_9_gram489_run0 :=
  box12112_9_gram489_run0_eq

private def box12112_9_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram489_run0 0 0 2 3 (67938010509756) false).map Grid.toRows)
private def box12112_9_gram489_left : Option (Grid 12) := box12112_9_gram489_leftRows.map Grid.ofRows
private theorem box12112_9_gram489_left_eq : splitChild? row12112Orientation.signs box12112_9_gram489_run0 0 0 2 3 (67938010509756) false = box12112_9_gram489_left := by decide +kernel

private def box12112_9_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram489_run0 0 0 2 3 (67938010509756) true).map Grid.toRows)
private def box12112_9_gram489_right : Option (Grid 12) := box12112_9_gram489_rightRows.map Grid.ofRows
private theorem box12112_9_gram489_right_eq : splitChild? row12112Orientation.signs box12112_9_gram489_run0 0 0 2 3 (67938010509756) true = box12112_9_gram489_right := by decide +kernel

private def box12112_9_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram489_left.bind (run row12112Orientation.signs 31 0x318781b671b6b1a5a1947683b873b563b372b17291628632653261329271b16572837183b263726381636382538291826182518286526532813251322130))).map Grid.toRows)
private def box12112_9_gram490_run0 : Option (Grid 12) := box12112_9_gram490_run0Rows.map Grid.ofRows
private theorem box12112_9_gram490_run0_eq : (box12112_9_gram489_left.bind (run row12112Orientation.signs 31 0x318781b671b6b1a5a1947683b873b563b372b17291628632653261329271b16572837183b263726381636382538291826182518286526532813251322130)) = box12112_9_gram490_run0 := by decide +kernel

private theorem box12112_9_gram490_run : box12112_9_gram489_left.bind (run row12112Orientation.signs 31 0x318781b671b6b1a5a1947683b873b563b372b17291628632653261329271b16572837183b263726381636382538291826182518286526532813251322130) = box12112_9_gram490_run0 :=
  box12112_9_gram490_run0_eq

def box12112_9_gram490 : Tree 12 := .close 31 0x318781b671b6b1a5a1947683b873b563b372b17291628632653261329271b16572837183b263726381636382538291826182518286526532813251322130
private theorem box12112_9_gram490_checked : box12112_9_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram490_run (by decide +kernel)

private def box12112_9_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram489_right.bind (run row12112Orientation.signs 7 0x91639362b1626132513292712130))).map Grid.toRows)
private def box12112_9_gram491_run0 : Option (Grid 12) := box12112_9_gram491_run0Rows.map Grid.ofRows
private theorem box12112_9_gram491_run0_eq : (box12112_9_gram489_right.bind (run row12112Orientation.signs 7 0x91639362b1626132513292712130)) = box12112_9_gram491_run0 := by decide +kernel

private theorem box12112_9_gram491_run : box12112_9_gram489_right.bind (run row12112Orientation.signs 7 0x91639362b1626132513292712130) = box12112_9_gram491_run0 :=
  box12112_9_gram491_run0_eq

private def box12112_9_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram491_run0 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram491_left : Option (Grid 12) := box12112_9_gram491_leftRows.map Grid.ofRows
private theorem box12112_9_gram491_left_eq : splitChild? row12112Orientation.signs box12112_9_gram491_run0 0 0 3 6 (49173824121917) false = box12112_9_gram491_left := by decide +kernel

private def box12112_9_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram491_run0 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram491_right : Option (Grid 12) := box12112_9_gram491_rightRows.map Grid.ofRows
private theorem box12112_9_gram491_right_eq : splitChild? row12112Orientation.signs box12112_9_gram491_run0 0 0 3 6 (49173824121917) true = box12112_9_gram491_right := by decide +kernel

private def box12112_9_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram491_left.bind (run row12112Orientation.signs 32 0xb196b98691a486b3b983b873b863b372a152a2b1b321b1a5b563b2635182b372b17293628632813286738173b263b372763271327283728575637263a1947683b263916265326132))).map Grid.toRows)
private def box12112_9_gram492_run0 : Option (Grid 12) := box12112_9_gram492_run0Rows.map Grid.ofRows
private theorem box12112_9_gram492_run0_eq : (box12112_9_gram491_left.bind (run row12112Orientation.signs 32 0xb196b98691a486b3b983b873b863b372a152a2b1b321b1a5b563b2635182b372b17293628632813286738173b263b372763271327283728575637263a1947683b263916265326132)) = box12112_9_gram492_run0 := by decide +kernel

private def box12112_9_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram492_run0.bind (run row12112Orientation.signs 4 0xb196b98691a486b3))).map Grid.toRows)
private def box12112_9_gram492_run32 : Option (Grid 12) := box12112_9_gram492_run32Rows.map Grid.ofRows
private theorem box12112_9_gram492_run32_eq : (box12112_9_gram492_run0.bind (run row12112Orientation.signs 4 0xb196b98691a486b3)) = box12112_9_gram492_run32 := by decide +kernel

private theorem box12112_9_gram492_run : box12112_9_gram491_left.bind (run row12112Orientation.signs 36 0xb196b98691a486b3b983b873b863b372a152a2b1b321b1a5b563b2635182b372b17293628632813286738173b263b372763271327283728575637263a1947683b263916265326132) = box12112_9_gram492_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb196b98691a486b3b983b873b863b372a152a2b1b321b1a5b563b2635182b372b17293628632813286738173b263b372763271327283728575637263a1947683b263916265326132 box12112_9_gram492_run0_eq (box12112_9_gram492_run32_eq)

def box12112_9_gram492 : Tree 12 := .close 36 0xb196b98691a486b3b983b873b863b372a152a2b1b321b1a5b563b2635182b372b17293628632813286738173b263b372763271327283728575637263a1947683b263916265326132
private theorem box12112_9_gram492_checked : box12112_9_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram492_run (by decide +kernel)

private def box12112_9_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram491_right.bind (run row12112Orientation.signs 19 0xb273b263b372b321b1a5b563b263b372b172728372637285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_9_gram493_run0 : Option (Grid 12) := box12112_9_gram493_run0Rows.map Grid.ofRows
private theorem box12112_9_gram493_run0_eq : (box12112_9_gram491_right.bind (run row12112Orientation.signs 19 0xb273b263b372b321b1a5b563b263b372b172728372637285a19476837563b263916265326132)) = box12112_9_gram493_run0 := by decide +kernel

private theorem box12112_9_gram493_run : box12112_9_gram491_right.bind (run row12112Orientation.signs 19 0xb273b263b372b321b1a5b563b263b372b172728372637285a19476837563b263916265326132) = box12112_9_gram493_run0 :=
  box12112_9_gram493_run0_eq

def box12112_9_gram493 : Tree 12 := .close 19 0xb273b263b372b321b1a5b563b263b372b172728372637285a19476837563b263916265326132
private theorem box12112_9_gram493_checked : box12112_9_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram493_run (by decide +kernel)

def box12112_9_gram491 : Tree 12 := .split 7 0x91639362b1626132513292712130 3 6 (49173824121917) box12112_9_gram492 box12112_9_gram493
private theorem box12112_9_gram491_checked : box12112_9_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram489_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram491_run box12112_9_gram491_left_eq box12112_9_gram491_right_eq box12112_9_gram492_checked box12112_9_gram493_checked

def box12112_9_gram489 : Tree 12 := .split 1 0x7285 2 3 (67938010509756) box12112_9_gram490 box12112_9_gram491
private theorem box12112_9_gram489_checked : box12112_9_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram488_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram489_run box12112_9_gram489_left_eq box12112_9_gram489_right_eq box12112_9_gram490_checked box12112_9_gram491_checked

private def box12112_9_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram488_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_9_gram494_run0 : Option (Grid 12) := box12112_9_gram494_run0Rows.map Grid.ofRows
private theorem box12112_9_gram494_run0_eq : (box12112_9_gram488_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_9_gram494_run0 := by decide +kernel

private theorem box12112_9_gram494_run : box12112_9_gram488_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_9_gram494_run0 :=
  box12112_9_gram494_run0_eq

def box12112_9_gram494 : Tree 12 := .close 2 0x86528632
private theorem box12112_9_gram494_checked : box12112_9_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram494_run (by decide +kernel)

def box12112_9_gram488 : Tree 12 := .split 4 0x7563726376836532 2 8 (-88640651402745) box12112_9_gram489 box12112_9_gram494
private theorem box12112_9_gram488_checked : box12112_9_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram476_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram488_run box12112_9_gram488_left_eq box12112_9_gram488_right_eq box12112_9_gram489_checked box12112_9_gram494_checked

def box12112_9_gram476 : Tree 12 := .split 3 0x516261322130 3 6 (37138344233359) box12112_9_gram477 box12112_9_gram488
private theorem box12112_9_gram476_checked : box12112_9_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram474_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram476_run box12112_9_gram476_left_eq box12112_9_gram476_right_eq box12112_9_gram477_checked box12112_9_gram488_checked

def box12112_9_gram474 : Tree 12 := .split 0 0x0 2 3 (51440008553332) box12112_9_gram475 box12112_9_gram476
private theorem box12112_9_gram474_checked : box12112_9_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram474_run box12112_9_gram474_left_eq box12112_9_gram474_right_eq box12112_9_gram475_checked box12112_9_gram476_checked

private def box12112_9_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram473_right.bind (run row12112Orientation.signs 3 0x836286528632))).map Grid.toRows)
private def box12112_9_gram495_run0 : Option (Grid 12) := box12112_9_gram495_run0Rows.map Grid.ofRows
private theorem box12112_9_gram495_run0_eq : (box12112_9_gram473_right.bind (run row12112Orientation.signs 3 0x836286528632)) = box12112_9_gram495_run0 := by decide +kernel

private theorem box12112_9_gram495_run : box12112_9_gram473_right.bind (run row12112Orientation.signs 3 0x836286528632) = box12112_9_gram495_run0 :=
  box12112_9_gram495_run0_eq

def box12112_9_gram495 : Tree 12 := .close 3 0x836286528632
private theorem box12112_9_gram495_checked : box12112_9_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram473_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram495_run (by decide +kernel)

def box12112_9_gram473 : Tree 12 := .split 3 0x613065326032 2 8 (-65241769148658) box12112_9_gram474 box12112_9_gram495
private theorem box12112_9_gram473_checked : box12112_9_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram472_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram473_run box12112_9_gram473_left_eq box12112_9_gram473_right_eq box12112_9_gram474_checked box12112_9_gram495_checked

private def box12112_9_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram472_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_9_gram496_run0 : Option (Grid 12) := box12112_9_gram496_run0Rows.map Grid.ofRows
private theorem box12112_9_gram496_run0_eq : (box12112_9_gram472_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_9_gram496_run0 := by decide +kernel

private theorem box12112_9_gram496_run : box12112_9_gram472_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_9_gram496_run0 :=
  box12112_9_gram496_run0_eq

private def box12112_9_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram496_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram496_left : Option (Grid 12) := box12112_9_gram496_leftRows.map Grid.ofRows
private theorem box12112_9_gram496_left_eq : splitChild? row12112Orientation.signs box12112_9_gram496_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram496_left := by decide +kernel

private def box12112_9_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram496_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram496_right : Option (Grid 12) := box12112_9_gram496_rightRows.map Grid.ofRows
private theorem box12112_9_gram496_right_eq : splitChild? row12112Orientation.signs box12112_9_gram496_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram496_right := by decide +kernel

private def box12112_9_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram496_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_9_gram497_run0 : Option (Grid 12) := box12112_9_gram497_run0Rows.map Grid.ofRows
private theorem box12112_9_gram497_run0_eq : (box12112_9_gram496_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_9_gram497_run0 := by decide +kernel

private theorem box12112_9_gram497_run : box12112_9_gram496_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_9_gram497_run0 :=
  box12112_9_gram497_run0_eq

private def box12112_9_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram497_run0 0 0 2 3 (51440008553332) false).map Grid.toRows)
private def box12112_9_gram497_left : Option (Grid 12) := box12112_9_gram497_leftRows.map Grid.ofRows
private theorem box12112_9_gram497_left_eq : splitChild? row12112Orientation.signs box12112_9_gram497_run0 0 0 2 3 (51440008553332) false = box12112_9_gram497_left := by decide +kernel

private def box12112_9_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram497_run0 0 0 2 3 (51440008553332) true).map Grid.toRows)
private def box12112_9_gram497_right : Option (Grid 12) := box12112_9_gram497_rightRows.map Grid.ofRows
private theorem box12112_9_gram497_right_eq : splitChild? row12112Orientation.signs box12112_9_gram497_run0 0 0 2 3 (51440008553332) true = box12112_9_gram497_right := by decide +kernel

private def box12112_9_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram497_left.bind (run row12112Orientation.signs 9 0x826363828620826580628652863265326032))).map Grid.toRows)
private def box12112_9_gram498_run0 : Option (Grid 12) := box12112_9_gram498_run0Rows.map Grid.ofRows
private theorem box12112_9_gram498_run0_eq : (box12112_9_gram497_left.bind (run row12112Orientation.signs 9 0x826363828620826580628652863265326032)) = box12112_9_gram498_run0 := by decide +kernel

private theorem box12112_9_gram498_run : box12112_9_gram497_left.bind (run row12112Orientation.signs 9 0x826363828620826580628652863265326032) = box12112_9_gram498_run0 :=
  box12112_9_gram498_run0_eq

def box12112_9_gram498 : Tree 12 := .close 9 0x826363828620826580628652863265326032
private theorem box12112_9_gram498_checked : box12112_9_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram497_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram498_run (by decide +kernel)

private def box12112_9_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram497_right.bind (run row12112Orientation.signs 5 0x51626532613260322130))).map Grid.toRows)
private def box12112_9_gram499_run0 : Option (Grid 12) := box12112_9_gram499_run0Rows.map Grid.ofRows
private theorem box12112_9_gram499_run0_eq : (box12112_9_gram497_right.bind (run row12112Orientation.signs 5 0x51626532613260322130)) = box12112_9_gram499_run0 := by decide +kernel

private theorem box12112_9_gram499_run : box12112_9_gram497_right.bind (run row12112Orientation.signs 5 0x51626532613260322130) = box12112_9_gram499_run0 :=
  box12112_9_gram499_run0_eq

private def box12112_9_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram499_run0 0 0 3 6 (85280263787593) false).map Grid.toRows)
private def box12112_9_gram499_left : Option (Grid 12) := box12112_9_gram499_leftRows.map Grid.ofRows
private theorem box12112_9_gram499_left_eq : splitChild? row12112Orientation.signs box12112_9_gram499_run0 0 0 3 6 (85280263787593) false = box12112_9_gram499_left := by decide +kernel

private def box12112_9_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram499_run0 0 0 3 6 (85280263787593) true).map Grid.toRows)
private def box12112_9_gram499_right : Option (Grid 12) := box12112_9_gram499_rightRows.map Grid.ofRows
private theorem box12112_9_gram499_right_eq : splitChild? row12112Orientation.signs box12112_9_gram499_run0 0 0 3 6 (85280263787593) true = box12112_9_gram499_right := by decide +kernel

private def box12112_9_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram499_left.bind (run row12112Orientation.signs 3 0x726376838652))).map Grid.toRows)
private def box12112_9_gram500_run0 : Option (Grid 12) := box12112_9_gram500_run0Rows.map Grid.ofRows
private theorem box12112_9_gram500_run0_eq : (box12112_9_gram499_left.bind (run row12112Orientation.signs 3 0x726376838652)) = box12112_9_gram500_run0 := by decide +kernel

private theorem box12112_9_gram500_run : box12112_9_gram499_left.bind (run row12112Orientation.signs 3 0x726376838652) = box12112_9_gram500_run0 :=
  box12112_9_gram500_run0_eq

private def box12112_9_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram500_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram500_left : Option (Grid 12) := box12112_9_gram500_leftRows.map Grid.ofRows
private theorem box12112_9_gram500_left_eq : splitChild? row12112Orientation.signs box12112_9_gram500_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram500_left := by decide +kernel

private def box12112_9_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram500_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram500_right : Option (Grid 12) := box12112_9_gram500_rightRows.map Grid.ofRows
private theorem box12112_9_gram500_right_eq : splitChild? row12112Orientation.signs box12112_9_gram500_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram500_right := by decide +kernel

private def box12112_9_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram500_left.bind (run row12112Orientation.signs 1 0x9172))).map Grid.toRows)
private def box12112_9_gram501_run0 : Option (Grid 12) := box12112_9_gram501_run0Rows.map Grid.ofRows
private theorem box12112_9_gram501_run0_eq : (box12112_9_gram500_left.bind (run row12112Orientation.signs 1 0x9172)) = box12112_9_gram501_run0 := by decide +kernel

private theorem box12112_9_gram501_run : box12112_9_gram500_left.bind (run row12112Orientation.signs 1 0x9172) = box12112_9_gram501_run0 :=
  box12112_9_gram501_run0_eq

private def box12112_9_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram501_run0 0 0 2 3 (67938010509756) false).map Grid.toRows)
private def box12112_9_gram501_left : Option (Grid 12) := box12112_9_gram501_leftRows.map Grid.ofRows
private theorem box12112_9_gram501_left_eq : splitChild? row12112Orientation.signs box12112_9_gram501_run0 0 0 2 3 (67938010509756) false = box12112_9_gram501_left := by decide +kernel

private def box12112_9_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram501_run0 0 0 2 3 (67938010509756) true).map Grid.toRows)
private def box12112_9_gram501_right : Option (Grid 12) := box12112_9_gram501_rightRows.map Grid.ofRows
private theorem box12112_9_gram501_right_eq : splitChild? row12112Orientation.signs box12112_9_gram501_run0 0 0 2 3 (67938010509756) true = box12112_9_gram501_right := by decide +kernel

private def box12112_9_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram501_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_9_gram502_run0 : Option (Grid 12) := box12112_9_gram502_run0Rows.map Grid.ofRows
private theorem box12112_9_gram502_run0_eq : (box12112_9_gram501_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_9_gram502_run0 := by decide +kernel

private theorem box12112_9_gram502_run : box12112_9_gram501_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_9_gram502_run0 :=
  box12112_9_gram502_run0_eq

def box12112_9_gram502 : Tree 12 := .close 3 0x865286326532
private theorem box12112_9_gram502_checked : box12112_9_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram502_run (by decide +kernel)

private def box12112_9_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram501_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b2635182b37281328173b26371327283b1607285a1947563b0639162653261325132603292712130))).map Grid.toRows)
private def box12112_9_gram503_run0 : Option (Grid 12) := box12112_9_gram503_run0Rows.map Grid.ofRows
private theorem box12112_9_gram503_run0_eq : (box12112_9_gram501_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b2635182b37281328173b26371327283b1607285a1947563b0639162653261325132603292712130)) = box12112_9_gram503_run0 := by decide +kernel

private theorem box12112_9_gram503_run : box12112_9_gram501_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b2635182b37281328173b26371327283b1607285a1947563b0639162653261325132603292712130) = box12112_9_gram503_run0 :=
  box12112_9_gram503_run0_eq

def box12112_9_gram503 : Tree 12 := .close 23 0x21b7b1a5b563b2635182b37281328173b26371327283b1607285a1947563b0639162653261325132603292712130
private theorem box12112_9_gram503_checked : box12112_9_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram503_run (by decide +kernel)

def box12112_9_gram501 : Tree 12 := .split 1 0x9172 2 3 (67938010509756) box12112_9_gram502 box12112_9_gram503
private theorem box12112_9_gram501_checked : box12112_9_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram501_run box12112_9_gram501_left_eq box12112_9_gram501_right_eq box12112_9_gram502_checked box12112_9_gram503_checked

private def box12112_9_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram500_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_9_gram504_run0 : Option (Grid 12) := box12112_9_gram504_run0Rows.map Grid.ofRows
private theorem box12112_9_gram504_run0_eq : (box12112_9_gram500_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_9_gram504_run0 := by decide +kernel

private theorem box12112_9_gram504_run : box12112_9_gram500_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_9_gram504_run0 :=
  box12112_9_gram504_run0_eq

def box12112_9_gram504 : Tree 12 := .close 2 0x86328620
private theorem box12112_9_gram504_checked : box12112_9_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram504_run (by decide +kernel)

def box12112_9_gram500 : Tree 12 := .split 3 0x726376838652 2 8 (-88640651402745) box12112_9_gram501 box12112_9_gram504
private theorem box12112_9_gram500_checked : box12112_9_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram499_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram500_run box12112_9_gram500_left_eq box12112_9_gram500_right_eq box12112_9_gram501_checked box12112_9_gram504_checked

private def box12112_9_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram499_right.bind (run row12112Orientation.signs 5 0x75637263768386526032))).map Grid.toRows)
private def box12112_9_gram505_run0 : Option (Grid 12) := box12112_9_gram505_run0Rows.map Grid.ofRows
private theorem box12112_9_gram505_run0_eq : (box12112_9_gram499_right.bind (run row12112Orientation.signs 5 0x75637263768386526032)) = box12112_9_gram505_run0 := by decide +kernel

private theorem box12112_9_gram505_run : box12112_9_gram499_right.bind (run row12112Orientation.signs 5 0x75637263768386526032) = box12112_9_gram505_run0 :=
  box12112_9_gram505_run0_eq

private def box12112_9_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram505_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram505_left : Option (Grid 12) := box12112_9_gram505_leftRows.map Grid.ofRows
private theorem box12112_9_gram505_left_eq : splitChild? row12112Orientation.signs box12112_9_gram505_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram505_left := by decide +kernel

private def box12112_9_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram505_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram505_right : Option (Grid 12) := box12112_9_gram505_rightRows.map Grid.ofRows
private theorem box12112_9_gram505_right_eq : splitChild? row12112Orientation.signs box12112_9_gram505_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram505_right := by decide +kernel

private def box12112_9_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram505_left.bind (run row12112Orientation.signs 11 0x32b6b283b873b372b362b263b372b3627283b2637285))).map Grid.toRows)
private def box12112_9_gram506_run0 : Option (Grid 12) := box12112_9_gram506_run0Rows.map Grid.ofRows
private theorem box12112_9_gram506_run0_eq : (box12112_9_gram505_left.bind (run row12112Orientation.signs 11 0x32b6b283b873b372b362b263b372b3627283b2637285)) = box12112_9_gram506_run0 := by decide +kernel

private theorem box12112_9_gram506_run : box12112_9_gram505_left.bind (run row12112Orientation.signs 11 0x32b6b283b873b372b362b263b372b3627283b2637285) = box12112_9_gram506_run0 :=
  box12112_9_gram506_run0_eq

def box12112_9_gram506 : Tree 12 := .close 11 0x32b6b283b873b372b362b263b372b3627283b2637285
private theorem box12112_9_gram506_checked : box12112_9_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram506_run (by decide +kernel)

private def box12112_9_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram505_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_9_gram507_run0 : Option (Grid 12) := box12112_9_gram507_run0Rows.map Grid.ofRows
private theorem box12112_9_gram507_run0_eq : (box12112_9_gram505_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_9_gram507_run0 := by decide +kernel

private theorem box12112_9_gram507_run : box12112_9_gram505_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_9_gram507_run0 :=
  box12112_9_gram507_run0_eq

def box12112_9_gram507 : Tree 12 := .close 2 0x86328620
private theorem box12112_9_gram507_checked : box12112_9_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram507_run (by decide +kernel)

def box12112_9_gram505 : Tree 12 := .split 5 0x75637263768386526032 2 8 (-88640651402745) box12112_9_gram506 box12112_9_gram507
private theorem box12112_9_gram505_checked : box12112_9_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram499_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram505_run box12112_9_gram505_left_eq box12112_9_gram505_right_eq box12112_9_gram506_checked box12112_9_gram507_checked

def box12112_9_gram499 : Tree 12 := .split 5 0x51626532613260322130 3 6 (85280263787593) box12112_9_gram500 box12112_9_gram505
private theorem box12112_9_gram499_checked : box12112_9_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram497_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram499_run box12112_9_gram499_left_eq box12112_9_gram499_right_eq box12112_9_gram500_checked box12112_9_gram505_checked

def box12112_9_gram497 : Tree 12 := .split 1 0x6582 2 3 (51440008553332) box12112_9_gram498 box12112_9_gram499
private theorem box12112_9_gram497_checked : box12112_9_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram497_run box12112_9_gram497_left_eq box12112_9_gram497_right_eq box12112_9_gram498_checked box12112_9_gram499_checked

private def box12112_9_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram496_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_9_gram508_run0 : Option (Grid 12) := box12112_9_gram508_run0Rows.map Grid.ofRows
private theorem box12112_9_gram508_run0_eq : (box12112_9_gram496_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_9_gram508_run0 := by decide +kernel

private theorem box12112_9_gram508_run : box12112_9_gram496_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_9_gram508_run0 :=
  box12112_9_gram508_run0_eq

private def box12112_9_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram508_run0 0 0 2 3 (51440008553332) false).map Grid.toRows)
private def box12112_9_gram508_left : Option (Grid 12) := box12112_9_gram508_leftRows.map Grid.ofRows
private theorem box12112_9_gram508_left_eq : splitChild? row12112Orientation.signs box12112_9_gram508_run0 0 0 2 3 (51440008553332) false = box12112_9_gram508_left := by decide +kernel

private def box12112_9_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram508_run0 0 0 2 3 (51440008553332) true).map Grid.toRows)
private def box12112_9_gram508_right : Option (Grid 12) := box12112_9_gram508_rightRows.map Grid.ofRows
private theorem box12112_9_gram508_right_eq : splitChild? row12112Orientation.signs box12112_9_gram508_run0 0 0 2 3 (51440008553332) true = box12112_9_gram508_right := by decide +kernel

private def box12112_9_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram508_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_9_gram509_run0 : Option (Grid 12) := box12112_9_gram509_run0Rows.map Grid.ofRows
private theorem box12112_9_gram509_run0_eq : (box12112_9_gram508_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_9_gram509_run0 := by decide +kernel

private theorem box12112_9_gram509_run : box12112_9_gram508_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_9_gram509_run0 :=
  box12112_9_gram509_run0_eq

def box12112_9_gram509 : Tree 12 := .close 2 0x63526532
private theorem box12112_9_gram509_checked : box12112_9_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram508_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram509_run (by decide +kernel)

private def box12112_9_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram508_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_9_gram510_run0 : Option (Grid 12) := box12112_9_gram510_run0Rows.map Grid.ofRows
private theorem box12112_9_gram510_run0_eq : (box12112_9_gram508_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_9_gram510_run0 := by decide +kernel

private theorem box12112_9_gram510_run : box12112_9_gram508_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_9_gram510_run0 :=
  box12112_9_gram510_run0_eq

def box12112_9_gram510 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_9_gram510_checked : box12112_9_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram508_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram510_run (by decide +kernel)

def box12112_9_gram508 : Tree 12 := .split 1 0x6582 2 3 (51440008553332) box12112_9_gram509 box12112_9_gram510
private theorem box12112_9_gram508_checked : box12112_9_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram508_run box12112_9_gram508_left_eq box12112_9_gram508_right_eq box12112_9_gram509_checked box12112_9_gram510_checked

def box12112_9_gram496 : Tree 12 := .split 2 0x61308673 2 8 (-65241769148658) box12112_9_gram497 box12112_9_gram508
private theorem box12112_9_gram496_checked : box12112_9_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram472_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram496_run box12112_9_gram496_left_eq box12112_9_gram496_right_eq box12112_9_gram497_checked box12112_9_gram508_checked

def box12112_9_gram472 : Tree 12 := .split 0 0x0 3 6 (61209304010476) box12112_9_gram473 box12112_9_gram496
theorem box12112_9_gram472_checked : box12112_9_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram471_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram472_run box12112_9_gram472_left_eq box12112_9_gram472_right_eq box12112_9_gram473_checked box12112_9_gram496_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
