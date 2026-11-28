module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram219_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_26_gram331_run0 : Option (Grid 12) := box12112_26_gram331_run0Rows.map Grid.ofRows
private theorem box12112_26_gram331_run0_eq : (box12112_26_gram219_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_26_gram331_run0 := by decide +kernel

private theorem box12112_26_gram331_run : box12112_26_gram219_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_26_gram331_run0 :=
  box12112_26_gram331_run0_eq

private def box12112_26_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram331_run0 0 0 3 6 (-3476440849032) false).map Grid.toRows)
private def box12112_26_gram331_left : Option (Grid 12) := box12112_26_gram331_leftRows.map Grid.ofRows
private theorem box12112_26_gram331_left_eq : splitChild? row12112Orientation.signs box12112_26_gram331_run0 0 0 3 6 (-3476440849032) false = box12112_26_gram331_left := by decide +kernel

private def box12112_26_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram331_run0 0 0 3 6 (-3476440849032) true).map Grid.toRows)
private def box12112_26_gram331_right : Option (Grid 12) := box12112_26_gram331_rightRows.map Grid.ofRows
private theorem box12112_26_gram331_right_eq : splitChild? row12112Orientation.signs box12112_26_gram331_run0 0 0 3 6 (-3476440849032) true = box12112_26_gram331_right := by decide +kernel

private def box12112_26_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132))).map Grid.toRows)
private def box12112_26_gram332_run0 : Option (Grid 12) := box12112_26_gram332_run0Rows.map Grid.ofRows
private theorem box12112_26_gram332_run0_eq : (box12112_26_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132)) = box12112_26_gram332_run0 := by decide +kernel

private theorem box12112_26_gram332_run : box12112_26_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132) = box12112_26_gram332_run0 :=
  box12112_26_gram332_run0_eq

private def box12112_26_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram332_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram332_left : Option (Grid 12) := box12112_26_gram332_leftRows.map Grid.ofRows
private theorem box12112_26_gram332_left_eq : splitChild? row12112Orientation.signs box12112_26_gram332_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram332_left := by decide +kernel

private def box12112_26_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram332_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram332_right : Option (Grid 12) := box12112_26_gram332_rightRows.map Grid.ofRows
private theorem box12112_26_gram332_right_eq : splitChild? row12112Orientation.signs box12112_26_gram332_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram332_right := by decide +kernel

private def box12112_26_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram332_left.bind (run row12112Orientation.signs 8 0x80328296928692717283918386328132))).map Grid.toRows)
private def box12112_26_gram333_run0 : Option (Grid 12) := box12112_26_gram333_run0Rows.map Grid.ofRows
private theorem box12112_26_gram333_run0_eq : (box12112_26_gram332_left.bind (run row12112Orientation.signs 8 0x80328296928692717283918386328132)) = box12112_26_gram333_run0 := by decide +kernel

private theorem box12112_26_gram333_run : box12112_26_gram332_left.bind (run row12112Orientation.signs 8 0x80328296928692717283918386328132) = box12112_26_gram333_run0 :=
  box12112_26_gram333_run0_eq

def box12112_26_gram333 : Tree 12 := .close 8 0x80328296928692717283918386328132
private theorem box12112_26_gram333_checked : box12112_26_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram333_run (by decide +kernel)

private theorem box12112_26_gram334_run : box12112_26_gram332_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram332_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram332_right

private def box12112_26_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram332_right 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram334_left : Option (Grid 12) := box12112_26_gram334_leftRows.map Grid.ofRows
private theorem box12112_26_gram334_left_eq : splitChild? row12112Orientation.signs box12112_26_gram332_right 0 0 2 3 (65247151483607) false = box12112_26_gram334_left := by decide +kernel

private def box12112_26_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram332_right 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram334_right : Option (Grid 12) := box12112_26_gram334_rightRows.map Grid.ofRows
private theorem box12112_26_gram334_right_eq : splitChild? row12112Orientation.signs box12112_26_gram332_right 0 0 2 3 (65247151483607) true = box12112_26_gram334_right := by decide +kernel

private def box12112_26_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram334_left.bind (run row12112Orientation.signs 4 0x5063513260322130))).map Grid.toRows)
private def box12112_26_gram335_run0 : Option (Grid 12) := box12112_26_gram335_run0Rows.map Grid.ofRows
private theorem box12112_26_gram335_run0_eq : (box12112_26_gram334_left.bind (run row12112Orientation.signs 4 0x5063513260322130)) = box12112_26_gram335_run0 := by decide +kernel

private theorem box12112_26_gram335_run : box12112_26_gram334_left.bind (run row12112Orientation.signs 4 0x5063513260322130) = box12112_26_gram335_run0 :=
  box12112_26_gram335_run0_eq

private def box12112_26_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram335_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram335_left : Option (Grid 12) := box12112_26_gram335_leftRows.map Grid.ofRows
private theorem box12112_26_gram335_left_eq : splitChild? row12112Orientation.signs box12112_26_gram335_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram335_left := by decide +kernel

private def box12112_26_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram335_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram335_right : Option (Grid 12) := box12112_26_gram335_rightRows.map Grid.ofRows
private theorem box12112_26_gram335_right_eq : splitChild? row12112Orientation.signs box12112_26_gram335_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram335_right := by decide +kernel

private def box12112_26_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram335_left.bind (run row12112Orientation.signs 5 0x86737263936261326032))).map Grid.toRows)
private def box12112_26_gram336_run0 : Option (Grid 12) := box12112_26_gram336_run0Rows.map Grid.ofRows
private theorem box12112_26_gram336_run0_eq : (box12112_26_gram335_left.bind (run row12112Orientation.signs 5 0x86737263936261326032)) = box12112_26_gram336_run0 := by decide +kernel

private theorem box12112_26_gram336_run : box12112_26_gram335_left.bind (run row12112Orientation.signs 5 0x86737263936261326032) = box12112_26_gram336_run0 :=
  box12112_26_gram336_run0_eq

private def box12112_26_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram336_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram336_left : Option (Grid 12) := box12112_26_gram336_leftRows.map Grid.ofRows
private theorem box12112_26_gram336_left_eq : splitChild? row12112Orientation.signs box12112_26_gram336_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram336_left := by decide +kernel

private def box12112_26_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram336_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram336_right : Option (Grid 12) := box12112_26_gram336_rightRows.map Grid.ofRows
private theorem box12112_26_gram336_right_eq : splitChild? row12112Orientation.signs box12112_26_gram336_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram336_right := by decide +kernel

private def box12112_26_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram336_left.bind (run row12112Orientation.signs 17 0x81968692619881969286819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_26_gram337_run0 : Option (Grid 12) := box12112_26_gram337_run0Rows.map Grid.ofRows
private theorem box12112_26_gram337_run0_eq : (box12112_26_gram336_left.bind (run row12112Orientation.signs 17 0x81968692619881969286819391838692936292719286728391837183815286328132)) = box12112_26_gram337_run0 := by decide +kernel

private theorem box12112_26_gram337_run : box12112_26_gram336_left.bind (run row12112Orientation.signs 17 0x81968692619881969286819391838692936292719286728391837183815286328132) = box12112_26_gram337_run0 :=
  box12112_26_gram337_run0_eq

def box12112_26_gram337 : Tree 12 := .close 17 0x81968692619881969286819391838692936292719286728391837183815286328132
private theorem box12112_26_gram337_checked : box12112_26_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram337_run (by decide +kernel)

private def box12112_26_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram336_right.bind (run row12112Orientation.signs 21 0x619464804081403184914391918393629271928691838063936286328132927186738173763271327283))).map Grid.toRows)
private def box12112_26_gram338_run0 : Option (Grid 12) := box12112_26_gram338_run0Rows.map Grid.ofRows
private theorem box12112_26_gram338_run0_eq : (box12112_26_gram336_right.bind (run row12112Orientation.signs 21 0x619464804081403184914391918393629271928691838063936286328132927186738173763271327283)) = box12112_26_gram338_run0 := by decide +kernel

private theorem box12112_26_gram338_run : box12112_26_gram336_right.bind (run row12112Orientation.signs 21 0x619464804081403184914391918393629271928691838063936286328132927186738173763271327283) = box12112_26_gram338_run0 :=
  box12112_26_gram338_run0_eq

def box12112_26_gram338 : Tree 12 := .close 21 0x619464804081403184914391918393629271928691838063936286328132927186738173763271327283
private theorem box12112_26_gram338_checked : box12112_26_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram336_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram338_run (by decide +kernel)

def box12112_26_gram336 : Tree 12 := .split 5 0x86737263936261326032 2 8 (-129547090978454) box12112_26_gram337 box12112_26_gram338
private theorem box12112_26_gram336_checked : box12112_26_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram336_run box12112_26_gram336_left_eq box12112_26_gram336_right_eq box12112_26_gram337_checked box12112_26_gram338_checked

private def box12112_26_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram335_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_26_gram339_run0 : Option (Grid 12) := box12112_26_gram339_run0Rows.map Grid.ofRows
private theorem box12112_26_gram339_run0_eq : (box12112_26_gram335_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_26_gram339_run0 := by decide +kernel

private theorem box12112_26_gram339_run : box12112_26_gram335_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_26_gram339_run0 :=
  box12112_26_gram339_run0_eq

private def box12112_26_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram339_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram339_left : Option (Grid 12) := box12112_26_gram339_leftRows.map Grid.ofRows
private theorem box12112_26_gram339_left_eq : splitChild? row12112Orientation.signs box12112_26_gram339_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram339_left := by decide +kernel

private def box12112_26_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram339_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram339_right : Option (Grid 12) := box12112_26_gram339_rightRows.map Grid.ofRows
private theorem box12112_26_gram339_right_eq : splitChild? row12112Orientation.signs box12112_26_gram339_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram339_right := by decide +kernel

private def box12112_26_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram339_left.bind (run row12112Orientation.signs 16 0x7132728575217132728591837063936290629271752192867683728386328132))).map Grid.toRows)
private def box12112_26_gram340_run0 : Option (Grid 12) := box12112_26_gram340_run0Rows.map Grid.ofRows
private theorem box12112_26_gram340_run0_eq : (box12112_26_gram339_left.bind (run row12112Orientation.signs 16 0x7132728575217132728591837063936290629271752192867683728386328132)) = box12112_26_gram340_run0 := by decide +kernel

private theorem box12112_26_gram340_run : box12112_26_gram339_left.bind (run row12112Orientation.signs 16 0x7132728575217132728591837063936290629271752192867683728386328132) = box12112_26_gram340_run0 :=
  box12112_26_gram340_run0_eq

private def box12112_26_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram340_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram340_left : Option (Grid 12) := box12112_26_gram340_leftRows.map Grid.ofRows
private theorem box12112_26_gram340_left_eq : splitChild? row12112Orientation.signs box12112_26_gram340_run0 0 0 2 3 (58986341586727) false = box12112_26_gram340_left := by decide +kernel

private def box12112_26_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram340_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram340_right : Option (Grid 12) := box12112_26_gram340_rightRows.map Grid.ofRows
private theorem box12112_26_gram340_right_eq : splitChild? row12112Orientation.signs box12112_26_gram340_run0 0 0 2 3 (58986341586727) true = box12112_26_gram340_right := by decide +kernel

private def box12112_26_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram340_left.bind (run row12112Orientation.signs 26 0x86418690619881969086816380638491907186909183706393629062815280528632813271326132513260325032927190712130))).map Grid.toRows)
private def box12112_26_gram341_run0 : Option (Grid 12) := box12112_26_gram341_run0Rows.map Grid.ofRows
private theorem box12112_26_gram341_run0_eq : (box12112_26_gram340_left.bind (run row12112Orientation.signs 26 0x86418690619881969086816380638491907186909183706393629062815280528632813271326132513260325032927190712130)) = box12112_26_gram341_run0 := by decide +kernel

private theorem box12112_26_gram341_run : box12112_26_gram340_left.bind (run row12112Orientation.signs 26 0x86418690619881969086816380638491907186909183706393629062815280528632813271326132513260325032927190712130) = box12112_26_gram341_run0 :=
  box12112_26_gram341_run0_eq

def box12112_26_gram341 : Tree 12 := .close 26 0x86418690619881969086816380638491907186909183706393629062815280528632813271326132513260325032927190712130
private theorem box12112_26_gram341_checked : box12112_26_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram341_run (by decide +kernel)

private def box12112_26_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram340_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_26_gram342_run0 : Option (Grid 12) := box12112_26_gram342_run0Rows.map Grid.ofRows
private theorem box12112_26_gram342_run0_eq : (box12112_26_gram340_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_26_gram342_run0 := by decide +kernel

private theorem box12112_26_gram342_run : box12112_26_gram340_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_26_gram342_run0 :=
  box12112_26_gram342_run0_eq

def box12112_26_gram342 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_26_gram342_checked : box12112_26_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram342_run (by decide +kernel)

def box12112_26_gram340 : Tree 12 := .split 16 0x7132728575217132728591837063936290629271752192867683728386328132 2 3 (58986341586727) box12112_26_gram341 box12112_26_gram342
private theorem box12112_26_gram340_checked : box12112_26_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram339_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram340_run box12112_26_gram340_left_eq box12112_26_gram340_right_eq box12112_26_gram341_checked box12112_26_gram342_checked

private def box12112_26_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram339_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b3729071b2639182b3729062928686328132b276b1658673817376327132703272835382))).map Grid.toRows)
private def box12112_26_gram343_run0 : Option (Grid 12) := box12112_26_gram343_run0Rows.map Grid.ofRows
private theorem box12112_26_gram343_run0_eq : (box12112_26_gram339_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b3729071b2639182b3729062928686328132b276b1658673817376327132703272835382)) = box12112_26_gram343_run0 := by decide +kernel

private theorem box12112_26_gram343_run : box12112_26_gram339_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b3729071b2639182b3729062928686328132b276b1658673817376327132703272835382) = box12112_26_gram343_run0 :=
  box12112_26_gram343_run0_eq

private def box12112_26_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram343_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram343_left : Option (Grid 12) := box12112_26_gram343_leftRows.map Grid.ofRows
private theorem box12112_26_gram343_left_eq : splitChild? row12112Orientation.signs box12112_26_gram343_run0 0 0 2 3 (58986341586727) false = box12112_26_gram343_left := by decide +kernel

private def box12112_26_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram343_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram343_right : Option (Grid 12) := box12112_26_gram343_rightRows.map Grid.ofRows
private theorem box12112_26_gram343_right_eq : splitChild? row12112Orientation.signs box12112_26_gram343_run0 0 0 2 3 (58986341586727) true = box12112_26_gram343_right := by decide +kernel

private def box12112_26_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram343_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635182b37293626532b132813292712130))).map Grid.toRows)
private def box12112_26_gram344_run0 : Option (Grid 12) := box12112_26_gram344_run0Rows.map Grid.ofRows
private theorem box12112_26_gram344_run0_eq : (box12112_26_gram343_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635182b37293626532b132813292712130)) = box12112_26_gram344_run0 := by decide +kernel

private theorem box12112_26_gram344_run : box12112_26_gram343_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635182b37293626532b132813292712130) = box12112_26_gram344_run0 :=
  box12112_26_gram344_run0_eq

def box12112_26_gram344 : Tree 12 := .close 12 0xb1a5a1949183b5635182b37293626532b132813292712130
private theorem box12112_26_gram344_checked : box12112_26_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram344_run (by decide +kernel)

private def box12112_26_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram343_right.bind (run row12112Orientation.signs 31 0x5481846154616521869051ba61b781969086b1a5a19476839183b563806353825182b37293629062863276326532b1328132713261325132603292712130))).map Grid.toRows)
private def box12112_26_gram345_run0 : Option (Grid 12) := box12112_26_gram345_run0Rows.map Grid.ofRows
private theorem box12112_26_gram345_run0_eq : (box12112_26_gram343_right.bind (run row12112Orientation.signs 31 0x5481846154616521869051ba61b781969086b1a5a19476839183b563806353825182b37293629062863276326532b1328132713261325132603292712130)) = box12112_26_gram345_run0 := by decide +kernel

private theorem box12112_26_gram345_run : box12112_26_gram343_right.bind (run row12112Orientation.signs 31 0x5481846154616521869051ba61b781969086b1a5a19476839183b563806353825182b37293629062863276326532b1328132713261325132603292712130) = box12112_26_gram345_run0 :=
  box12112_26_gram345_run0_eq

def box12112_26_gram345 : Tree 12 := .close 31 0x5481846154616521869051ba61b781969086b1a5a19476839183b563806353825182b37293629062863276326532b1328132713261325132603292712130
private theorem box12112_26_gram345_checked : box12112_26_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram345_run (by decide +kernel)

def box12112_26_gram343 : Tree 12 := .split 23 0xb263b372b263b372b263b3729071b2639182b3729062928686328132b276b1658673817376327132703272835382 2 3 (58986341586727) box12112_26_gram344 box12112_26_gram345
private theorem box12112_26_gram343_checked : box12112_26_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram339_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram343_run box12112_26_gram343_left_eq box12112_26_gram343_right_eq box12112_26_gram344_checked box12112_26_gram345_checked

def box12112_26_gram339 : Tree 12 := .split 1 0x8673 2 8 (-129547090978454) box12112_26_gram340 box12112_26_gram343
private theorem box12112_26_gram339_checked : box12112_26_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram339_run box12112_26_gram339_left_eq box12112_26_gram339_right_eq box12112_26_gram340_checked box12112_26_gram343_checked

def box12112_26_gram335 : Tree 12 := .split 4 0x5063513260322130 3 6 (-15268202445207) box12112_26_gram336 box12112_26_gram339
private theorem box12112_26_gram335_checked : box12112_26_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram335_run box12112_26_gram335_left_eq box12112_26_gram335_right_eq box12112_26_gram336_checked box12112_26_gram339_checked

private def box12112_26_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram334_right.bind (run row12112Orientation.signs 11 0x92717283918371837263936281528632813251322130))).map Grid.toRows)
private def box12112_26_gram346_run0 : Option (Grid 12) := box12112_26_gram346_run0Rows.map Grid.ofRows
private theorem box12112_26_gram346_run0_eq : (box12112_26_gram334_right.bind (run row12112Orientation.signs 11 0x92717283918371837263936281528632813251322130)) = box12112_26_gram346_run0 := by decide +kernel

private theorem box12112_26_gram346_run : box12112_26_gram334_right.bind (run row12112Orientation.signs 11 0x92717283918371837263936281528632813251322130) = box12112_26_gram346_run0 :=
  box12112_26_gram346_run0_eq

private def box12112_26_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram346_run0 0 0 3 6 (-15268202445207) false).map Grid.toRows)
private def box12112_26_gram346_left : Option (Grid 12) := box12112_26_gram346_leftRows.map Grid.ofRows
private theorem box12112_26_gram346_left_eq : splitChild? row12112Orientation.signs box12112_26_gram346_run0 0 0 3 6 (-15268202445207) false = box12112_26_gram346_left := by decide +kernel

private def box12112_26_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram346_run0 0 0 3 6 (-15268202445207) true).map Grid.toRows)
private def box12112_26_gram346_right : Option (Grid 12) := box12112_26_gram346_rightRows.map Grid.ofRows
private theorem box12112_26_gram346_right_eq : splitChild? row12112Orientation.signs box12112_26_gram346_run0 0 0 3 6 (-15268202445207) true = box12112_26_gram346_right := by decide +kernel

private def box12112_26_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram346_left.bind (run row12112Orientation.signs 4 0x8032829692868632))).map Grid.toRows)
private def box12112_26_gram347_run0 : Option (Grid 12) := box12112_26_gram347_run0Rows.map Grid.ofRows
private theorem box12112_26_gram347_run0_eq : (box12112_26_gram346_left.bind (run row12112Orientation.signs 4 0x8032829692868632)) = box12112_26_gram347_run0 := by decide +kernel

private theorem box12112_26_gram347_run : box12112_26_gram346_left.bind (run row12112Orientation.signs 4 0x8032829692868632) = box12112_26_gram347_run0 :=
  box12112_26_gram347_run0_eq

def box12112_26_gram347 : Tree 12 := .close 4 0x8032829692868632
private theorem box12112_26_gram347_checked : box12112_26_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram347_run (by decide +kernel)

private def box12112_26_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram346_right.bind (run row12112Orientation.signs 20 0x81968692863281326198829692868163869092719071903191837063936292867683867361326032))).map Grid.toRows)
private def box12112_26_gram348_run0 : Option (Grid 12) := box12112_26_gram348_run0Rows.map Grid.ofRows
private theorem box12112_26_gram348_run0_eq : (box12112_26_gram346_right.bind (run row12112Orientation.signs 20 0x81968692863281326198829692868163869092719071903191837063936292867683867361326032)) = box12112_26_gram348_run0 := by decide +kernel

private theorem box12112_26_gram348_run : box12112_26_gram346_right.bind (run row12112Orientation.signs 20 0x81968692863281326198829692868163869092719071903191837063936292867683867361326032) = box12112_26_gram348_run0 :=
  box12112_26_gram348_run0_eq

def box12112_26_gram348 : Tree 12 := .close 20 0x81968692863281326198829692868163869092719071903191837063936292867683867361326032
private theorem box12112_26_gram348_checked : box12112_26_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram348_run (by decide +kernel)

def box12112_26_gram346 : Tree 12 := .split 11 0x92717283918371837263936281528632813251322130 3 6 (-15268202445207) box12112_26_gram347 box12112_26_gram348
private theorem box12112_26_gram346_checked : box12112_26_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram346_run box12112_26_gram346_left_eq box12112_26_gram346_right_eq box12112_26_gram347_checked box12112_26_gram348_checked

def box12112_26_gram334 : Tree 12 := .split 0 0x0 2 3 (65247151483607) box12112_26_gram335 box12112_26_gram346
private theorem box12112_26_gram334_checked : box12112_26_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram334_run box12112_26_gram334_left_eq box12112_26_gram334_right_eq box12112_26_gram335_checked box12112_26_gram346_checked

def box12112_26_gram332 : Tree 12 := .split 7 0x9362927186737263516265326132 2 8 (-140865401964690) box12112_26_gram333 box12112_26_gram334
private theorem box12112_26_gram332_checked : box12112_26_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram332_run box12112_26_gram332_left_eq box12112_26_gram332_right_eq box12112_26_gram333_checked box12112_26_gram334_checked

private def box12112_26_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram331_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032))).map Grid.toRows)
private def box12112_26_gram349_run0 : Option (Grid 12) := box12112_26_gram349_run0Rows.map Grid.ofRows
private theorem box12112_26_gram349_run0_eq : (box12112_26_gram331_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032)) = box12112_26_gram349_run0 := by decide +kernel

private theorem box12112_26_gram349_run : box12112_26_gram331_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032) = box12112_26_gram349_run0 :=
  box12112_26_gram349_run0_eq

private def box12112_26_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram349_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram349_left : Option (Grid 12) := box12112_26_gram349_leftRows.map Grid.ofRows
private theorem box12112_26_gram349_left_eq : splitChild? row12112Orientation.signs box12112_26_gram349_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram349_left := by decide +kernel

private def box12112_26_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram349_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram349_right : Option (Grid 12) := box12112_26_gram349_rightRows.map Grid.ofRows
private theorem box12112_26_gram349_right_eq : splitChild? row12112Orientation.signs box12112_26_gram349_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram349_right := by decide +kernel

private def box12112_26_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram349_left.bind (run row12112Orientation.signs 5 0x72857521928672838632))).map Grid.toRows)
private def box12112_26_gram350_run0 : Option (Grid 12) := box12112_26_gram350_run0Rows.map Grid.ofRows
private theorem box12112_26_gram350_run0_eq : (box12112_26_gram349_left.bind (run row12112Orientation.signs 5 0x72857521928672838632)) = box12112_26_gram350_run0 := by decide +kernel

private theorem box12112_26_gram350_run : box12112_26_gram349_left.bind (run row12112Orientation.signs 5 0x72857521928672838632) = box12112_26_gram350_run0 :=
  box12112_26_gram350_run0_eq

private def box12112_26_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram350_run0 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram350_left : Option (Grid 12) := box12112_26_gram350_leftRows.map Grid.ofRows
private theorem box12112_26_gram350_left_eq : splitChild? row12112Orientation.signs box12112_26_gram350_run0 0 0 2 3 (65247151483607) false = box12112_26_gram350_left := by decide +kernel

private def box12112_26_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram350_run0 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram350_right : Option (Grid 12) := box12112_26_gram350_rightRows.map Grid.ofRows
private theorem box12112_26_gram350_right_eq : splitChild? row12112Orientation.signs box12112_26_gram350_run0 0 0 2 3 (65247151483607) true = box12112_26_gram350_right := by decide +kernel

private def box12112_26_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram350_left.bind (run row12112Orientation.signs 26 0x81966194648186908490648090864031869084914391907190319183718393628152805281326132513270326032503292712130))).map Grid.toRows)
private def box12112_26_gram351_run0 : Option (Grid 12) := box12112_26_gram351_run0Rows.map Grid.ofRows
private theorem box12112_26_gram351_run0_eq : (box12112_26_gram350_left.bind (run row12112Orientation.signs 26 0x81966194648186908490648090864031869084914391907190319183718393628152805281326132513270326032503292712130)) = box12112_26_gram351_run0 := by decide +kernel

private theorem box12112_26_gram351_run : box12112_26_gram350_left.bind (run row12112Orientation.signs 26 0x81966194648186908490648090864031869084914391907190319183718393628152805281326132513270326032503292712130) = box12112_26_gram351_run0 :=
  box12112_26_gram351_run0_eq

def box12112_26_gram351 : Tree 12 := .close 26 0x81966194648186908490648090864031869084914391907190319183718393628152805281326132513270326032503292712130
private theorem box12112_26_gram351_checked : box12112_26_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram350_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram351_run (by decide +kernel)

private def box12112_26_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram350_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram352_run0 : Option (Grid 12) := box12112_26_gram352_run0Rows.map Grid.ofRows
private theorem box12112_26_gram352_run0_eq : (box12112_26_gram350_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram352_run0 := by decide +kernel

private theorem box12112_26_gram352_run : box12112_26_gram350_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram352_run0 :=
  box12112_26_gram352_run0_eq

def box12112_26_gram352 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram352_checked : box12112_26_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram350_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram352_run (by decide +kernel)

def box12112_26_gram350 : Tree 12 := .split 5 0x72857521928672838632 2 3 (65247151483607) box12112_26_gram351 box12112_26_gram352
private theorem box12112_26_gram350_checked : box12112_26_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram350_run box12112_26_gram350_left_eq box12112_26_gram350_right_eq box12112_26_gram351_checked box12112_26_gram352_checked

private theorem box12112_26_gram353_run : box12112_26_gram349_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram349_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram349_right

private def box12112_26_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram349_right 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram353_left : Option (Grid 12) := box12112_26_gram353_leftRows.map Grid.ofRows
private theorem box12112_26_gram353_left_eq : splitChild? row12112Orientation.signs box12112_26_gram349_right 0 0 2 3 (65247151483607) false = box12112_26_gram353_left := by decide +kernel

private def box12112_26_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram349_right 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram353_right : Option (Grid 12) := box12112_26_gram353_rightRows.map Grid.ofRows
private theorem box12112_26_gram353_right_eq : splitChild? row12112Orientation.signs box12112_26_gram349_right 0 0 2 3 (65247151483607) true = box12112_26_gram353_right := by decide +kernel

private def box12112_26_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram353_left.bind (run row12112Orientation.signs 10 0x728592717521728575217285b165728351322130))).map Grid.toRows)
private def box12112_26_gram354_run0 : Option (Grid 12) := box12112_26_gram354_run0Rows.map Grid.ofRows
private theorem box12112_26_gram354_run0_eq : (box12112_26_gram353_left.bind (run row12112Orientation.signs 10 0x728592717521728575217285b165728351322130)) = box12112_26_gram354_run0 := by decide +kernel

private theorem box12112_26_gram354_run : box12112_26_gram353_left.bind (run row12112Orientation.signs 10 0x728592717521728575217285b165728351322130) = box12112_26_gram354_run0 :=
  box12112_26_gram354_run0_eq

private def box12112_26_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram354_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram354_left : Option (Grid 12) := box12112_26_gram354_leftRows.map Grid.ofRows
private theorem box12112_26_gram354_left_eq : splitChild? row12112Orientation.signs box12112_26_gram354_run0 0 0 3 6 (8315320747142) false = box12112_26_gram354_left := by decide +kernel

private def box12112_26_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram354_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram354_right : Option (Grid 12) := box12112_26_gram354_rightRows.map Grid.ofRows
private theorem box12112_26_gram354_right_eq : splitChild? row12112Orientation.signs box12112_26_gram354_run0 0 0 3 6 (8315320747142) true = box12112_26_gram354_right := by decide +kernel

private def box12112_26_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram354_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_26_gram355_run0 : Option (Grid 12) := box12112_26_gram355_run0Rows.map Grid.ofRows
private theorem box12112_26_gram355_run0_eq : (box12112_26_gram354_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_26_gram355_run0 := by decide +kernel

private theorem box12112_26_gram355_run : box12112_26_gram354_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_26_gram355_run0 :=
  box12112_26_gram355_run0_eq

private def box12112_26_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram355_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram355_left : Option (Grid 12) := box12112_26_gram355_leftRows.map Grid.ofRows
private theorem box12112_26_gram355_left_eq : splitChild? row12112Orientation.signs box12112_26_gram355_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram355_left := by decide +kernel

private def box12112_26_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram355_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram355_right : Option (Grid 12) := box12112_26_gram355_rightRows.map Grid.ofRows
private theorem box12112_26_gram355_right_eq : splitChild? row12112Orientation.signs box12112_26_gram355_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram355_right := by decide +kernel

private def box12112_26_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram355_left.bind (run row12112Orientation.signs 10 0x7285706375217683728391837183815286328132))).map Grid.toRows)
private def box12112_26_gram356_run0 : Option (Grid 12) := box12112_26_gram356_run0Rows.map Grid.ofRows
private theorem box12112_26_gram356_run0_eq : (box12112_26_gram355_left.bind (run row12112Orientation.signs 10 0x7285706375217683728391837183815286328132)) = box12112_26_gram356_run0 := by decide +kernel

private theorem box12112_26_gram356_run : box12112_26_gram355_left.bind (run row12112Orientation.signs 10 0x7285706375217683728391837183815286328132) = box12112_26_gram356_run0 :=
  box12112_26_gram356_run0_eq

private def box12112_26_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram356_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram356_left : Option (Grid 12) := box12112_26_gram356_leftRows.map Grid.ofRows
private theorem box12112_26_gram356_left_eq : splitChild? row12112Orientation.signs box12112_26_gram356_run0 0 0 2 3 (58986341586727) false = box12112_26_gram356_left := by decide +kernel

private def box12112_26_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram356_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram356_right : Option (Grid 12) := box12112_26_gram356_rightRows.map Grid.ofRows
private theorem box12112_26_gram356_right_eq : splitChild? row12112Orientation.signs box12112_26_gram356_run0 0 0 2 3 (58986341586727) true = box12112_26_gram356_right := by decide +kernel

private def box12112_26_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram356_left.bind (run row12112Orientation.signs 32 0x619464818690648081969086918381639362906284914031869092869183936290624391927190718690928691837063936290628652815280528632653281327132613251326032503290712130))).map Grid.toRows)
private def box12112_26_gram357_run0 : Option (Grid 12) := box12112_26_gram357_run0Rows.map Grid.ofRows
private theorem box12112_26_gram357_run0_eq : (box12112_26_gram356_left.bind (run row12112Orientation.signs 32 0x619464818690648081969086918381639362906284914031869092869183936290624391927190718690928691837063936290628652815280528632653281327132613251326032503290712130)) = box12112_26_gram357_run0 := by decide +kernel

private def box12112_26_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram357_run0.bind (run row12112Orientation.signs 7 0x6194648186906480819690869183))).map Grid.toRows)
private def box12112_26_gram357_run32 : Option (Grid 12) := box12112_26_gram357_run32Rows.map Grid.ofRows
private theorem box12112_26_gram357_run32_eq : (box12112_26_gram357_run0.bind (run row12112Orientation.signs 7 0x6194648186906480819690869183)) = box12112_26_gram357_run32 := by decide +kernel

private theorem box12112_26_gram357_run : box12112_26_gram356_left.bind (run row12112Orientation.signs 39 0x619464818690648081969086918381639362906284914031869092869183936290624391927190718690928691837063936290628652815280528632653281327132613251326032503290712130) = box12112_26_gram357_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619464818690648081969086918381639362906284914031869092869183936290624391927190718690928691837063936290628652815280528632653281327132613251326032503290712130 box12112_26_gram357_run0_eq (box12112_26_gram357_run32_eq)

def box12112_26_gram357 : Tree 12 := .close 39 0x619464818690648081969086918381639362906284914031869092869183936290624391927190718690928691837063936290628652815280528632653281327132613251326032503290712130
private theorem box12112_26_gram357_checked : box12112_26_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram357_run (by decide +kernel)

private def box12112_26_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram356_right.bind (run row12112Orientation.signs 17 0x81968193869293629271928672839183718386528152863265328132613251322130))).map Grid.toRows)
private def box12112_26_gram358_run0 : Option (Grid 12) := box12112_26_gram358_run0Rows.map Grid.ofRows
private theorem box12112_26_gram358_run0_eq : (box12112_26_gram356_right.bind (run row12112Orientation.signs 17 0x81968193869293629271928672839183718386528152863265328132613251322130)) = box12112_26_gram358_run0 := by decide +kernel

private theorem box12112_26_gram358_run : box12112_26_gram356_right.bind (run row12112Orientation.signs 17 0x81968193869293629271928672839183718386528152863265328132613251322130) = box12112_26_gram358_run0 :=
  box12112_26_gram358_run0_eq

def box12112_26_gram358 : Tree 12 := .close 17 0x81968193869293629271928672839183718386528152863265328132613251322130
private theorem box12112_26_gram358_checked : box12112_26_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram358_run (by decide +kernel)

def box12112_26_gram356 : Tree 12 := .split 10 0x7285706375217683728391837183815286328132 2 3 (58986341586727) box12112_26_gram357 box12112_26_gram358
private theorem box12112_26_gram356_checked : box12112_26_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram356_run box12112_26_gram356_left_eq box12112_26_gram356_right_eq box12112_26_gram357_checked box12112_26_gram358_checked

private def box12112_26_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram355_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3728173b263713272835382))).map Grid.toRows)
private def box12112_26_gram359_run0 : Option (Grid 12) := box12112_26_gram359_run0Rows.map Grid.ofRows
private theorem box12112_26_gram359_run0_eq : (box12112_26_gram355_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3728173b263713272835382)) = box12112_26_gram359_run0 := by decide +kernel

private theorem box12112_26_gram359_run : box12112_26_gram355_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b3728173b263713272835382) = box12112_26_gram359_run0 :=
  box12112_26_gram359_run0_eq

private def box12112_26_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram359_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram359_left : Option (Grid 12) := box12112_26_gram359_leftRows.map Grid.ofRows
private theorem box12112_26_gram359_left_eq : splitChild? row12112Orientation.signs box12112_26_gram359_run0 0 0 2 3 (58986341586727) false = box12112_26_gram359_left := by decide +kernel

private def box12112_26_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram359_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram359_right : Option (Grid 12) := box12112_26_gram359_rightRows.map Grid.ofRows
private theorem box12112_26_gram359_right_eq : splitChild? row12112Orientation.signs box12112_26_gram359_run0 0 0 2 3 (58986341586727) true = box12112_26_gram359_right := by decide +kernel

private def box12112_26_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram359_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56353825182b37293626532b13281322130))).map Grid.toRows)
private def box12112_26_gram360_run0 : Option (Grid 12) := box12112_26_gram360_run0Rows.map Grid.ofRows
private theorem box12112_26_gram360_run0_eq : (box12112_26_gram359_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56353825182b37293626532b13281322130)) = box12112_26_gram360_run0 := by decide +kernel

private theorem box12112_26_gram360_run : box12112_26_gram359_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56353825182b37293626532b13281322130) = box12112_26_gram360_run0 :=
  box12112_26_gram360_run0_eq

def box12112_26_gram360 : Tree 12 := .close 12 0xb1a5a1949183b56353825182b37293626532b13281322130
private theorem box12112_26_gram360_checked : box12112_26_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram360_run (by decide +kernel)

private def box12112_26_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram359_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram361_run0 : Option (Grid 12) := box12112_26_gram361_run0Rows.map Grid.ofRows
private theorem box12112_26_gram361_run0_eq : (box12112_26_gram359_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_26_gram361_run0 := by decide +kernel

private theorem box12112_26_gram361_run : box12112_26_gram359_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130) = box12112_26_gram361_run0 :=
  box12112_26_gram361_run0_eq

def box12112_26_gram361 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_26_gram361_checked : box12112_26_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram361_run (by decide +kernel)

def box12112_26_gram359 : Tree 12 := .split 11 0xb263b372b263b372b263b3728173b263713272835382 2 3 (58986341586727) box12112_26_gram360 box12112_26_gram361
private theorem box12112_26_gram359_checked : box12112_26_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram355_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram359_run box12112_26_gram359_left_eq box12112_26_gram359_right_eq box12112_26_gram360_checked box12112_26_gram361_checked

def box12112_26_gram355 : Tree 12 := .split 3 0x936290626032 2 8 (-129547090978454) box12112_26_gram356 box12112_26_gram359
private theorem box12112_26_gram355_checked : box12112_26_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram355_run box12112_26_gram355_left_eq box12112_26_gram355_right_eq box12112_26_gram356_checked box12112_26_gram359_checked

private def box12112_26_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram354_right.bind (run row12112Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box12112_26_gram362_run0 : Option (Grid 12) := box12112_26_gram362_run0Rows.map Grid.ofRows
private theorem box12112_26_gram362_run0_eq : (box12112_26_gram354_right.bind (run row12112Orientation.signs 2 0x90626032)) = box12112_26_gram362_run0 := by decide +kernel

private theorem box12112_26_gram362_run : box12112_26_gram354_right.bind (run row12112Orientation.signs 2 0x90626032) = box12112_26_gram362_run0 :=
  box12112_26_gram362_run0_eq

private def box12112_26_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram362_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram362_left : Option (Grid 12) := box12112_26_gram362_leftRows.map Grid.ofRows
private theorem box12112_26_gram362_left_eq : splitChild? row12112Orientation.signs box12112_26_gram362_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram362_left := by decide +kernel

private def box12112_26_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram362_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram362_right : Option (Grid 12) := box12112_26_gram362_rightRows.map Grid.ofRows
private theorem box12112_26_gram362_right_eq : splitChild? row12112Orientation.signs box12112_26_gram362_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram362_right := by decide +kernel

private def box12112_26_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram362_left.bind (run row12112Orientation.signs 32 0xb2637063b37272859183b263b37293627632b263b37275217285b263b37275217285b263b372713275217285b263b37275217285b263713275217285752172857283718381528132))).map Grid.toRows)
private def box12112_26_gram363_run0 : Option (Grid 12) := box12112_26_gram363_run0Rows.map Grid.ofRows
private theorem box12112_26_gram363_run0_eq : (box12112_26_gram362_left.bind (run row12112Orientation.signs 32 0xb2637063b37272859183b263b37293627632b263b37275217285b263b37275217285b263b372713275217285b263b37275217285b263713275217285752172857283718381528132)) = box12112_26_gram363_run0 := by decide +kernel

private def box12112_26_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram363_run0.bind (run row12112Orientation.signs 4 0xb2637063b3727285))).map Grid.toRows)
private def box12112_26_gram363_run32 : Option (Grid 12) := box12112_26_gram363_run32Rows.map Grid.ofRows
private theorem box12112_26_gram363_run32_eq : (box12112_26_gram363_run0.bind (run row12112Orientation.signs 4 0xb2637063b3727285)) = box12112_26_gram363_run32 := by decide +kernel

private theorem box12112_26_gram363_run : box12112_26_gram362_left.bind (run row12112Orientation.signs 36 0xb2637063b37272859183b263b37293627632b263b37275217285b263b37275217285b263b372713275217285b263b37275217285b263713275217285752172857283718381528132) = box12112_26_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb2637063b37272859183b263b37293627632b263b37275217285b263b37275217285b263b372713275217285b263b37275217285b263713275217285752172857283718381528132 box12112_26_gram363_run0_eq (box12112_26_gram363_run32_eq)

private def box12112_26_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram363_run32 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram363_left : Option (Grid 12) := box12112_26_gram363_leftRows.map Grid.ofRows
private theorem box12112_26_gram363_left_eq : splitChild? row12112Orientation.signs box12112_26_gram363_run32 0 0 2 3 (58986341586727) false = box12112_26_gram363_left := by decide +kernel

private def box12112_26_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram363_run32 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram363_right : Option (Grid 12) := box12112_26_gram363_rightRows.map Grid.ofRows
private theorem box12112_26_gram363_right_eq : splitChild? row12112Orientation.signs box12112_26_gram363_run32 0 0 2 3 (58986341586727) true = box12112_26_gram363_right := by decide +kernel

private def box12112_26_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram363_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a152b132a2b1b321b1a57285a19472839183b563b263b37293626532b132513275212130))).map Grid.toRows)
private def box12112_26_gram364_run0 : Option (Grid 12) := box12112_26_gram364_run0Rows.map Grid.ofRows
private theorem box12112_26_gram364_run0_eq : (box12112_26_gram363_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a152b132a2b1b321b1a57285a19472839183b563b263b37293626532b132513275212130)) = box12112_26_gram364_run0 := by decide +kernel

private theorem box12112_26_gram364_run : box12112_26_gram363_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a152b132a2b1b321b1a57285a19472839183b563b263b37293626532b132513275212130) = box12112_26_gram364_run0 :=
  box12112_26_gram364_run0_eq

def box12112_26_gram364 : Tree 12 := .close 22 0x51bab1a5b563b372a152b132a2b1b321b1a57285a19472839183b563b263b37293626532b132513275212130
private theorem box12112_26_gram364_checked : box12112_26_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram364_run (by decide +kernel)

private def box12112_26_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram363_right.bind (run row12112Orientation.signs 32 0x846242818461645186418690648054ba819690869183b563b37293629062b4328491439190715461869042109286728391837183b26370634253b3729362906286528152805286327632653281326132513260325032927190712130))).map Grid.toRows)
private def box12112_26_gram365_run0 : Option (Grid 12) := box12112_26_gram365_run0Rows.map Grid.ofRows
private theorem box12112_26_gram365_run0_eq : (box12112_26_gram363_right.bind (run row12112Orientation.signs 32 0x846242818461645186418690648054ba819690869183b563b37293629062b4328491439190715461869042109286728391837183b26370634253b3729362906286528152805286327632653281326132513260325032927190712130)) = box12112_26_gram365_run0 := by decide +kernel

private def box12112_26_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram365_run0.bind (run row12112Orientation.signs 14 0x846242818461645186418690648054ba819690869183b563b3729362))).map Grid.toRows)
private def box12112_26_gram365_run32 : Option (Grid 12) := box12112_26_gram365_run32Rows.map Grid.ofRows
private theorem box12112_26_gram365_run32_eq : (box12112_26_gram365_run0.bind (run row12112Orientation.signs 14 0x846242818461645186418690648054ba819690869183b563b3729362)) = box12112_26_gram365_run32 := by decide +kernel

private theorem box12112_26_gram365_run : box12112_26_gram363_right.bind (run row12112Orientation.signs 46 0x846242818461645186418690648054ba819690869183b563b37293629062b4328491439190715461869042109286728391837183b26370634253b3729362906286528152805286327632653281326132513260325032927190712130) = box12112_26_gram365_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x846242818461645186418690648054ba819690869183b563b37293629062b4328491439190715461869042109286728391837183b26370634253b3729362906286528152805286327632653281326132513260325032927190712130 box12112_26_gram365_run0_eq (box12112_26_gram365_run32_eq)

def box12112_26_gram365 : Tree 12 := .close 46 0x846242818461645186418690648054ba819690869183b563b37293629062b4328491439190715461869042109286728391837183b26370634253b3729362906286528152805286327632653281326132513260325032927190712130
private theorem box12112_26_gram365_checked : box12112_26_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram365_run (by decide +kernel)

def box12112_26_gram363 : Tree 12 := .split 36 0xb2637063b37272859183b263b37293627632b263b37275217285b263b37275217285b263b372713275217285b263b37275217285b263713275217285752172857283718381528132 2 3 (58986341586727) box12112_26_gram364 box12112_26_gram365
private theorem box12112_26_gram363_checked : box12112_26_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram363_run box12112_26_gram363_left_eq box12112_26_gram363_right_eq box12112_26_gram364_checked box12112_26_gram365_checked

private def box12112_26_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram362_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2638152513272835382))).map Grid.toRows)
private def box12112_26_gram366_run0 : Option (Grid 12) := box12112_26_gram366_run0Rows.map Grid.ofRows
private theorem box12112_26_gram366_run0_eq : (box12112_26_gram362_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2638152513272835382)) = box12112_26_gram366_run0 := by decide +kernel

private theorem box12112_26_gram366_run : box12112_26_gram362_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2638152513272835382) = box12112_26_gram366_run0 :=
  box12112_26_gram366_run0_eq

private def box12112_26_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram366_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram366_left : Option (Grid 12) := box12112_26_gram366_leftRows.map Grid.ofRows
private theorem box12112_26_gram366_left_eq : splitChild? row12112Orientation.signs box12112_26_gram366_run0 0 0 2 3 (58986341586727) false = box12112_26_gram366_left := by decide +kernel

private def box12112_26_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram366_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram366_right : Option (Grid 12) := box12112_26_gram366_rightRows.map Grid.ofRows
private theorem box12112_26_gram366_right_eq : splitChild? row12112Orientation.signs box12112_26_gram366_run0 0 0 2 3 (58986341586727) true = box12112_26_gram366_right := by decide +kernel

private def box12112_26_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram366_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56353825182b37293626532b13281322130))).map Grid.toRows)
private def box12112_26_gram367_run0 : Option (Grid 12) := box12112_26_gram367_run0Rows.map Grid.ofRows
private theorem box12112_26_gram367_run0_eq : (box12112_26_gram366_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56353825182b37293626532b13281322130)) = box12112_26_gram367_run0 := by decide +kernel

private theorem box12112_26_gram367_run : box12112_26_gram366_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b56353825182b37293626532b13281322130) = box12112_26_gram367_run0 :=
  box12112_26_gram367_run0_eq

def box12112_26_gram367 : Tree 12 := .close 12 0xb1a5a1949183b56353825182b37293626532b13281322130
private theorem box12112_26_gram367_checked : box12112_26_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram367_run (by decide +kernel)

private def box12112_26_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram366_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram368_run0 : Option (Grid 12) := box12112_26_gram368_run0Rows.map Grid.ofRows
private theorem box12112_26_gram368_run0_eq : (box12112_26_gram366_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635182b37293626532b132813251322130)) = box12112_26_gram368_run0 := by decide +kernel

private theorem box12112_26_gram368_run : box12112_26_gram366_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b5635182b37293626532b132813251322130) = box12112_26_gram368_run0 :=
  box12112_26_gram368_run0_eq

def box12112_26_gram368 : Tree 12 := .close 12 0xb1a5a1949183b5635182b37293626532b132813251322130
private theorem box12112_26_gram368_checked : box12112_26_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram368_run (by decide +kernel)

def box12112_26_gram366 : Tree 12 := .split 9 0xb263b372b263b372b2638152513272835382 2 3 (58986341586727) box12112_26_gram367 box12112_26_gram368
private theorem box12112_26_gram366_checked : box12112_26_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram366_run box12112_26_gram366_left_eq box12112_26_gram366_right_eq box12112_26_gram367_checked box12112_26_gram368_checked

def box12112_26_gram362 : Tree 12 := .split 2 0x90626032 2 8 (-129547090978454) box12112_26_gram363 box12112_26_gram366
private theorem box12112_26_gram362_checked : box12112_26_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram362_run box12112_26_gram362_left_eq box12112_26_gram362_right_eq box12112_26_gram363_checked box12112_26_gram366_checked

def box12112_26_gram354 : Tree 12 := .split 10 0x728592717521728575217285b165728351322130 3 6 (8315320747142) box12112_26_gram355 box12112_26_gram362
private theorem box12112_26_gram354_checked : box12112_26_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram354_run box12112_26_gram354_left_eq box12112_26_gram354_right_eq box12112_26_gram355_checked box12112_26_gram362_checked

private def box12112_26_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram353_right.bind (run row12112Orientation.signs 11 0x72859271752172837183726342538152813251322130))).map Grid.toRows)
private def box12112_26_gram369_run0 : Option (Grid 12) := box12112_26_gram369_run0Rows.map Grid.ofRows
private theorem box12112_26_gram369_run0_eq : (box12112_26_gram353_right.bind (run row12112Orientation.signs 11 0x72859271752172837183726342538152813251322130)) = box12112_26_gram369_run0 := by decide +kernel

private theorem box12112_26_gram369_run : box12112_26_gram353_right.bind (run row12112Orientation.signs 11 0x72859271752172837183726342538152813251322130) = box12112_26_gram369_run0 :=
  box12112_26_gram369_run0_eq

private def box12112_26_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram369_run0 0 0 3 6 (8315320747142) false).map Grid.toRows)
private def box12112_26_gram369_left : Option (Grid 12) := box12112_26_gram369_leftRows.map Grid.ofRows
private theorem box12112_26_gram369_left_eq : splitChild? row12112Orientation.signs box12112_26_gram369_run0 0 0 3 6 (8315320747142) false = box12112_26_gram369_left := by decide +kernel

private def box12112_26_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram369_run0 0 0 3 6 (8315320747142) true).map Grid.toRows)
private def box12112_26_gram369_right : Option (Grid 12) := box12112_26_gram369_rightRows.map Grid.ofRows
private theorem box12112_26_gram369_right_eq : splitChild? row12112Orientation.signs box12112_26_gram369_run0 0 0 3 6 (8315320747142) true = box12112_26_gram369_right := by decide +kernel

private def box12112_26_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram369_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032))).map Grid.toRows)
private def box12112_26_gram370_run0 : Option (Grid 12) := box12112_26_gram370_run0Rows.map Grid.ofRows
private theorem box12112_26_gram370_run0_eq : (box12112_26_gram369_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032)) = box12112_26_gram370_run0 := by decide +kernel

private theorem box12112_26_gram370_run : box12112_26_gram369_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032) = box12112_26_gram370_run0 :=
  box12112_26_gram370_run0_eq

private def box12112_26_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram370_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram370_left : Option (Grid 12) := box12112_26_gram370_leftRows.map Grid.ofRows
private theorem box12112_26_gram370_left_eq : splitChild? row12112Orientation.signs box12112_26_gram370_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram370_left := by decide +kernel

private def box12112_26_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram370_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram370_right : Option (Grid 12) := box12112_26_gram370_rightRows.map Grid.ofRows
private theorem box12112_26_gram370_right_eq : splitChild? row12112Orientation.signs box12112_26_gram370_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram370_right := by decide +kernel

private def box12112_26_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram370_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_26_gram371_run0 : Option (Grid 12) := box12112_26_gram371_run0Rows.map Grid.ofRows
private theorem box12112_26_gram371_run0_eq : (box12112_26_gram370_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_26_gram371_run0 := by decide +kernel

private theorem box12112_26_gram371_run : box12112_26_gram370_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_26_gram371_run0 :=
  box12112_26_gram371_run0_eq

def box12112_26_gram371 : Tree 12 := .close 3 0x829692868632
private theorem box12112_26_gram371_checked : box12112_26_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram371_run (by decide +kernel)

private def box12112_26_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram370_right.bind (run row12112Orientation.signs 6 0x907190319183718381528132))).map Grid.toRows)
private def box12112_26_gram372_run0 : Option (Grid 12) := box12112_26_gram372_run0Rows.map Grid.ofRows
private theorem box12112_26_gram372_run0_eq : (box12112_26_gram370_right.bind (run row12112Orientation.signs 6 0x907190319183718381528132)) = box12112_26_gram372_run0 := by decide +kernel

private theorem box12112_26_gram372_run : box12112_26_gram370_right.bind (run row12112Orientation.signs 6 0x907190319183718381528132) = box12112_26_gram372_run0 :=
  box12112_26_gram372_run0_eq

private def box12112_26_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram372_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram372_left : Option (Grid 12) := box12112_26_gram372_leftRows.map Grid.ofRows
private theorem box12112_26_gram372_left_eq : splitChild? row12112Orientation.signs box12112_26_gram372_run0 0 0 2 3 (71507961380487) false = box12112_26_gram372_left := by decide +kernel

private def box12112_26_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram372_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram372_right : Option (Grid 12) := box12112_26_gram372_rightRows.map Grid.ofRows
private theorem box12112_26_gram372_right_eq : splitChild? row12112Orientation.signs box12112_26_gram372_run0 0 0 2 3 (71507961380487) true = box12112_26_gram372_right := by decide +kernel

private def box12112_26_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram372_left.bind (run row12112Orientation.signs 27 0x631061988196869291729271928691837183816393829362927186909286728572839062865280528632653281326132603250322130))).map Grid.toRows)
private def box12112_26_gram373_run0 : Option (Grid 12) := box12112_26_gram373_run0Rows.map Grid.ofRows
private theorem box12112_26_gram373_run0_eq : (box12112_26_gram372_left.bind (run row12112Orientation.signs 27 0x631061988196869291729271928691837183816393829362927186909286728572839062865280528632653281326132603250322130)) = box12112_26_gram373_run0 := by decide +kernel

private theorem box12112_26_gram373_run : box12112_26_gram372_left.bind (run row12112Orientation.signs 27 0x631061988196869291729271928691837183816393829362927186909286728572839062865280528632653281326132603250322130) = box12112_26_gram373_run0 :=
  box12112_26_gram373_run0_eq

def box12112_26_gram373 : Tree 12 := .close 27 0x631061988196869291729271928691837183816393829362927186909286728572839062865280528632653281326132603250322130
private theorem box12112_26_gram373_checked : box12112_26_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram373_run (by decide +kernel)

private def box12112_26_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram372_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_26_gram374_run0 : Option (Grid 12) := box12112_26_gram374_run0Rows.map Grid.ofRows
private theorem box12112_26_gram374_run0_eq : (box12112_26_gram372_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_26_gram374_run0 := by decide +kernel

private theorem box12112_26_gram374_run : box12112_26_gram372_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_26_gram374_run0 :=
  box12112_26_gram374_run0_eq

def box12112_26_gram374 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_26_gram374_checked : box12112_26_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram374_run (by decide +kernel)

def box12112_26_gram372 : Tree 12 := .split 6 0x907190319183718381528132 2 3 (71507961380487) box12112_26_gram373 box12112_26_gram374
private theorem box12112_26_gram372_checked : box12112_26_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram370_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram372_run box12112_26_gram372_left_eq box12112_26_gram372_right_eq box12112_26_gram373_checked box12112_26_gram374_checked

def box12112_26_gram370 : Tree 12 := .split 7 0x7063927176839183936286326032 2 8 (-129547090978454) box12112_26_gram371 box12112_26_gram372
private theorem box12112_26_gram370_checked : box12112_26_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram370_run box12112_26_gram370_left_eq box12112_26_gram370_right_eq box12112_26_gram371_checked box12112_26_gram372_checked

private def box12112_26_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram369_right.bind (run row12112Orientation.signs 7 0x9271918386739362906265326032))).map Grid.toRows)
private def box12112_26_gram375_run0 : Option (Grid 12) := box12112_26_gram375_run0Rows.map Grid.ofRows
private theorem box12112_26_gram375_run0_eq : (box12112_26_gram369_right.bind (run row12112Orientation.signs 7 0x9271918386739362906265326032)) = box12112_26_gram375_run0 := by decide +kernel

private theorem box12112_26_gram375_run : box12112_26_gram369_right.bind (run row12112Orientation.signs 7 0x9271918386739362906265326032) = box12112_26_gram375_run0 :=
  box12112_26_gram375_run0_eq

private def box12112_26_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram375_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram375_left : Option (Grid 12) := box12112_26_gram375_leftRows.map Grid.ofRows
private theorem box12112_26_gram375_left_eq : splitChild? row12112Orientation.signs box12112_26_gram375_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram375_left := by decide +kernel

private def box12112_26_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram375_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram375_right : Option (Grid 12) := box12112_26_gram375_rightRows.map Grid.ofRows
private theorem box12112_26_gram375_right_eq : splitChild? row12112Orientation.signs box12112_26_gram375_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram375_right := by decide +kernel

private def box12112_26_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram375_left.bind (run row12112Orientation.signs 12 0x928686928632927182969286728391837183815286328132))).map Grid.toRows)
private def box12112_26_gram376_run0 : Option (Grid 12) := box12112_26_gram376_run0Rows.map Grid.ofRows
private theorem box12112_26_gram376_run0_eq : (box12112_26_gram375_left.bind (run row12112Orientation.signs 12 0x928686928632927182969286728391837183815286328132)) = box12112_26_gram376_run0 := by decide +kernel

private theorem box12112_26_gram376_run : box12112_26_gram375_left.bind (run row12112Orientation.signs 12 0x928686928632927182969286728391837183815286328132) = box12112_26_gram376_run0 :=
  box12112_26_gram376_run0_eq

def box12112_26_gram376 : Tree 12 := .close 12 0x928686928632927182969286728391837183815286328132
private theorem box12112_26_gram376_checked : box12112_26_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram376_run (by decide +kernel)

private def box12112_26_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram375_right.bind (run row12112Orientation.signs 5 0x86909071706376328652))).map Grid.toRows)
private def box12112_26_gram377_run0 : Option (Grid 12) := box12112_26_gram377_run0Rows.map Grid.ofRows
private theorem box12112_26_gram377_run0_eq : (box12112_26_gram375_right.bind (run row12112Orientation.signs 5 0x86909071706376328652)) = box12112_26_gram377_run0 := by decide +kernel

private theorem box12112_26_gram377_run : box12112_26_gram375_right.bind (run row12112Orientation.signs 5 0x86909071706376328652) = box12112_26_gram377_run0 :=
  box12112_26_gram377_run0_eq

private def box12112_26_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram377_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram377_left : Option (Grid 12) := box12112_26_gram377_leftRows.map Grid.ofRows
private theorem box12112_26_gram377_left_eq : splitChild? row12112Orientation.signs box12112_26_gram377_run0 0 0 2 3 (71507961380487) false = box12112_26_gram377_left := by decide +kernel

private def box12112_26_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram377_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram377_right : Option (Grid 12) := box12112_26_gram377_rightRows.map Grid.ofRows
private theorem box12112_26_gram377_right_eq : splitChild? row12112Orientation.signs box12112_26_gram377_run0 0 0 2 3 (71507961380487) true = box12112_26_gram377_right := by decide +kernel

private def box12112_26_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram377_left.bind (run row12112Orientation.signs 20 0x61946481869064309071403143218491439142109183718393629062815281326132513260322130))).map Grid.toRows)
private def box12112_26_gram378_run0 : Option (Grid 12) := box12112_26_gram378_run0Rows.map Grid.ofRows
private theorem box12112_26_gram378_run0_eq : (box12112_26_gram377_left.bind (run row12112Orientation.signs 20 0x61946481869064309071403143218491439142109183718393629062815281326132513260322130)) = box12112_26_gram378_run0 := by decide +kernel

private theorem box12112_26_gram378_run : box12112_26_gram377_left.bind (run row12112Orientation.signs 20 0x61946481869064309071403143218491439142109183718393629062815281326132513260322130) = box12112_26_gram378_run0 :=
  box12112_26_gram378_run0_eq

def box12112_26_gram378 : Tree 12 := .close 20 0x61946481869064309071403143218491439142109183718393629062815281326132513260322130
private theorem box12112_26_gram378_checked : box12112_26_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram378_run (by decide +kernel)

private def box12112_26_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram377_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130))).map Grid.toRows)
private def box12112_26_gram379_run0 : Option (Grid 12) := box12112_26_gram379_run0Rows.map Grid.ofRows
private theorem box12112_26_gram379_run0_eq : (box12112_26_gram377_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130)) = box12112_26_gram379_run0 := by decide +kernel

private theorem box12112_26_gram379_run : box12112_26_gram377_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130) = box12112_26_gram379_run0 :=
  box12112_26_gram379_run0_eq

def box12112_26_gram379 : Tree 12 := .close 12 0x819681939183869293629271928672838632813261322130
private theorem box12112_26_gram379_checked : box12112_26_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram379_run (by decide +kernel)

def box12112_26_gram377 : Tree 12 := .split 5 0x86909071706376328652 2 3 (71507961380487) box12112_26_gram378 box12112_26_gram379
private theorem box12112_26_gram377_checked : box12112_26_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram377_run box12112_26_gram377_left_eq box12112_26_gram377_right_eq box12112_26_gram378_checked box12112_26_gram379_checked

def box12112_26_gram375 : Tree 12 := .split 7 0x9271918386739362906265326032 2 8 (-129547090978454) box12112_26_gram376 box12112_26_gram377
private theorem box12112_26_gram375_checked : box12112_26_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram375_run box12112_26_gram375_left_eq box12112_26_gram375_right_eq box12112_26_gram376_checked box12112_26_gram377_checked

def box12112_26_gram369 : Tree 12 := .split 11 0x72859271752172837183726342538152813251322130 3 6 (8315320747142) box12112_26_gram370 box12112_26_gram375
private theorem box12112_26_gram369_checked : box12112_26_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram369_run box12112_26_gram369_left_eq box12112_26_gram369_right_eq box12112_26_gram370_checked box12112_26_gram375_checked

def box12112_26_gram353 : Tree 12 := .split 0 0x0 2 3 (65247151483607) box12112_26_gram354 box12112_26_gram369
private theorem box12112_26_gram353_checked : box12112_26_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram353_run box12112_26_gram353_left_eq box12112_26_gram353_right_eq box12112_26_gram354_checked box12112_26_gram369_checked

def box12112_26_gram349 : Tree 12 := .split 7 0x5132867350635162653261326032 2 8 (-140865401964690) box12112_26_gram350 box12112_26_gram353
private theorem box12112_26_gram349_checked : box12112_26_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram349_run box12112_26_gram349_left_eq box12112_26_gram349_right_eq box12112_26_gram350_checked box12112_26_gram353_checked

def box12112_26_gram331 : Tree 12 := .split 2 0x72832130 3 6 (-3476440849032) box12112_26_gram332 box12112_26_gram349
theorem box12112_26_gram331_checked : box12112_26_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram331_run box12112_26_gram331_left_eq box12112_26_gram331_right_eq box12112_26_gram332_checked box12112_26_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
