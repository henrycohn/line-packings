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
private def box12112_26_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram841_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032))).map Grid.toRows)
private def box12112_26_gram842_run0 : Option (Grid 12) := box12112_26_gram842_run0Rows.map Grid.ofRows
private theorem box12112_26_gram842_run0_eq : (box12112_26_gram841_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032)) = box12112_26_gram842_run0 := by decide +kernel

private theorem box12112_26_gram842_run : box12112_26_gram841_left.bind (run row12112Orientation.signs 6 0x768350635162653261326032) = box12112_26_gram842_run0 :=
  box12112_26_gram842_run0_eq

private def box12112_26_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram842_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram842_left : Option (Grid 12) := box12112_26_gram842_leftRows.map Grid.ofRows
private theorem box12112_26_gram842_left_eq : splitChild? row12112Orientation.signs box12112_26_gram842_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram842_left := by decide +kernel

private def box12112_26_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram842_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram842_right : Option (Grid 12) := box12112_26_gram842_rightRows.map Grid.ofRows
private theorem box12112_26_gram842_right_eq : splitChild? row12112Orientation.signs box12112_26_gram842_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram842_right := by decide +kernel

private def box12112_26_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram842_left.bind (run row12112Orientation.signs 2 0xb120b063))).map Grid.toRows)
private def box12112_26_gram843_run0 : Option (Grid 12) := box12112_26_gram843_run0Rows.map Grid.ofRows
private theorem box12112_26_gram843_run0_eq : (box12112_26_gram842_left.bind (run row12112Orientation.signs 2 0xb120b063)) = box12112_26_gram843_run0 := by decide +kernel

private theorem box12112_26_gram843_run : box12112_26_gram842_left.bind (run row12112Orientation.signs 2 0xb120b063) = box12112_26_gram843_run0 :=
  box12112_26_gram843_run0_eq

private def box12112_26_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram843_run0 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram843_left : Option (Grid 12) := box12112_26_gram843_leftRows.map Grid.ofRows
private theorem box12112_26_gram843_left_eq : splitChild? row12112Orientation.signs box12112_26_gram843_run0 0 0 2 3 (65247151483607) false = box12112_26_gram843_left := by decide +kernel

private def box12112_26_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram843_run0 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram843_right : Option (Grid 12) := box12112_26_gram843_rightRows.map Grid.ofRows
private theorem box12112_26_gram843_right_eq : splitChild? row12112Orientation.signs box12112_26_gram843_run0 0 0 2 3 (65247151483607) true = box12112_26_gram843_right := by decide +kernel

private def box12112_26_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram843_left.bind (run row12112Orientation.signs 6 0x927175217283513250322130))).map Grid.toRows)
private def box12112_26_gram844_run0 : Option (Grid 12) := box12112_26_gram844_run0Rows.map Grid.ofRows
private theorem box12112_26_gram844_run0_eq : (box12112_26_gram843_left.bind (run row12112Orientation.signs 6 0x927175217283513250322130)) = box12112_26_gram844_run0 := by decide +kernel

private theorem box12112_26_gram844_run : box12112_26_gram843_left.bind (run row12112Orientation.signs 6 0x927175217283513250322130) = box12112_26_gram844_run0 :=
  box12112_26_gram844_run0_eq

private def box12112_26_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram844_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram844_left : Option (Grid 12) := box12112_26_gram844_leftRows.map Grid.ofRows
private theorem box12112_26_gram844_left_eq : splitChild? row12112Orientation.signs box12112_26_gram844_run0 0 0 3 6 (79065890324188) false = box12112_26_gram844_left := by decide +kernel

private def box12112_26_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram844_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram844_right : Option (Grid 12) := box12112_26_gram844_rightRows.map Grid.ofRows
private theorem box12112_26_gram844_right_eq : splitChild? row12112Orientation.signs box12112_26_gram844_run0 0 0 3 6 (79065890324188) true = box12112_26_gram844_right := by decide +kernel

private theorem box12112_26_gram845_run : box12112_26_gram844_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram844_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram844_left

private def box12112_26_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram844_left 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram845_left : Option (Grid 12) := box12112_26_gram845_leftRows.map Grid.ofRows
private theorem box12112_26_gram845_left_eq : splitChild? row12112Orientation.signs box12112_26_gram844_left 0 0 2 8 (-152183712950926) false = box12112_26_gram845_left := by decide +kernel

private def box12112_26_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram844_left 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram845_right : Option (Grid 12) := box12112_26_gram845_rightRows.map Grid.ofRows
private theorem box12112_26_gram845_right_eq : splitChild? row12112Orientation.signs box12112_26_gram844_left 0 0 2 8 (-152183712950926) true = box12112_26_gram845_right := by decide +kernel

private def box12112_26_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram845_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram846_run0 : Option (Grid 12) := box12112_26_gram846_run0Rows.map Grid.ofRows
private theorem box12112_26_gram846_run0_eq : (box12112_26_gram845_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram846_run0 := by decide +kernel

private theorem box12112_26_gram846_run : box12112_26_gram845_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram846_run0 :=
  box12112_26_gram846_run0_eq

def box12112_26_gram846 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram846_checked : box12112_26_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram845_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram846_run (by decide +kernel)

private def box12112_26_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram845_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_26_gram847_run0 : Option (Grid 12) := box12112_26_gram847_run0Rows.map Grid.ofRows
private theorem box12112_26_gram847_run0_eq : (box12112_26_gram845_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263b372b2637285)) = box12112_26_gram847_run0 := by decide +kernel

private theorem box12112_26_gram847_run : box12112_26_gram845_right.bind (run row12112Orientation.signs 7 0xb372b263b372b263b372b2637285) = box12112_26_gram847_run0 :=
  box12112_26_gram847_run0_eq

private def box12112_26_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram847_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram847_left : Option (Grid 12) := box12112_26_gram847_leftRows.map Grid.ofRows
private theorem box12112_26_gram847_left_eq : splitChild? row12112Orientation.signs box12112_26_gram847_run0 0 0 2 3 (58986341586727) false = box12112_26_gram847_left := by decide +kernel

private def box12112_26_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram847_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram847_right : Option (Grid 12) := box12112_26_gram847_rightRows.map Grid.ofRows
private theorem box12112_26_gram847_right_eq : splitChild? row12112Orientation.signs box12112_26_gram847_run0 0 0 2 3 (58986341586727) true = box12112_26_gram847_right := by decide +kernel

private def box12112_26_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram847_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_26_gram848_run0 : Option (Grid 12) := box12112_26_gram848_run0Rows.map Grid.ofRows
private theorem box12112_26_gram848_run0_eq : (box12112_26_gram847_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130)) = box12112_26_gram848_run0 := by decide +kernel

private theorem box12112_26_gram848_run : box12112_26_gram847_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130) = box12112_26_gram848_run0 :=
  box12112_26_gram848_run0_eq

def box12112_26_gram848 : Tree 12 := .close 10 0x51bab1a5a194b56391626532b132613251322130
private theorem box12112_26_gram848_checked : box12112_26_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram847_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram848_run (by decide +kernel)

private def box12112_26_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram847_right.bind (run row12112Orientation.signs 13 0xb1a5a19491835183b563b382538293626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram849_run0 : Option (Grid 12) := box12112_26_gram849_run0Rows.map Grid.ofRows
private theorem box12112_26_gram849_run0_eq : (box12112_26_gram847_right.bind (run row12112Orientation.signs 13 0xb1a5a19491835183b563b382538293626532b132813251322130)) = box12112_26_gram849_run0 := by decide +kernel

private theorem box12112_26_gram849_run : box12112_26_gram847_right.bind (run row12112Orientation.signs 13 0xb1a5a19491835183b563b382538293626532b132813251322130) = box12112_26_gram849_run0 :=
  box12112_26_gram849_run0_eq

def box12112_26_gram849 : Tree 12 := .close 13 0xb1a5a19491835183b563b382538293626532b132813251322130
private theorem box12112_26_gram849_checked : box12112_26_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram847_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram849_run (by decide +kernel)

def box12112_26_gram847 : Tree 12 := .split 7 0xb372b263b372b263b372b2637285 2 3 (58986341586727) box12112_26_gram848 box12112_26_gram849
private theorem box12112_26_gram847_checked : box12112_26_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram845_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram847_run box12112_26_gram847_left_eq box12112_26_gram847_right_eq box12112_26_gram848_checked box12112_26_gram849_checked

def box12112_26_gram845 : Tree 12 := .split 0 0x0 2 8 (-152183712950926) box12112_26_gram846 box12112_26_gram847
private theorem box12112_26_gram845_checked : box12112_26_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram844_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram845_run box12112_26_gram845_left_eq box12112_26_gram845_right_eq box12112_26_gram846_checked box12112_26_gram847_checked

private def box12112_26_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram844_right.bind (run row12112Orientation.signs 32 0x72857563b263706376b2b372b362421072857563b26376b2b372b362403172857563b263b06376b2b372b3624391b263b372b362936292717285b263b372b2639162b0629062653261326032))).map Grid.toRows)
private def box12112_26_gram850_run0 : Option (Grid 12) := box12112_26_gram850_run0Rows.map Grid.ofRows
private theorem box12112_26_gram850_run0_eq : (box12112_26_gram844_right.bind (run row12112Orientation.signs 32 0x72857563b263706376b2b372b362421072857563b26376b2b372b362403172857563b263b06376b2b372b3624391b263b372b362936292717285b263b372b2639162b0629062653261326032)) = box12112_26_gram850_run0 := by decide +kernel

private def box12112_26_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram850_run0.bind (run row12112Orientation.signs 6 0x72857563b263706376b2b372))).map Grid.toRows)
private def box12112_26_gram850_run32 : Option (Grid 12) := box12112_26_gram850_run32Rows.map Grid.ofRows
private theorem box12112_26_gram850_run32_eq : (box12112_26_gram850_run0.bind (run row12112Orientation.signs 6 0x72857563b263706376b2b372)) = box12112_26_gram850_run32 := by decide +kernel

private theorem box12112_26_gram850_run : box12112_26_gram844_right.bind (run row12112Orientation.signs 38 0x72857563b263706376b2b372b362421072857563b26376b2b372b362403172857563b263b06376b2b372b3624391b263b372b362936292717285b263b372b2639162b0629062653261326032) = box12112_26_gram850_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x72857563b263706376b2b372b362421072857563b26376b2b372b362403172857563b263b06376b2b372b3624391b263b372b362936292717285b263b372b2639162b0629062653261326032 box12112_26_gram850_run0_eq (box12112_26_gram850_run32_eq)

private def box12112_26_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram850_run32 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram850_left : Option (Grid 12) := box12112_26_gram850_leftRows.map Grid.ofRows
private theorem box12112_26_gram850_left_eq : splitChild? row12112Orientation.signs box12112_26_gram850_run32 0 0 2 8 (-152183712950926) false = box12112_26_gram850_left := by decide +kernel

private def box12112_26_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram850_run32 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram850_right : Option (Grid 12) := box12112_26_gram850_rightRows.map Grid.ofRows
private theorem box12112_26_gram850_right_eq : splitChild? row12112Orientation.signs box12112_26_gram850_run32 0 0 2 8 (-152183712950926) true = box12112_26_gram850_right := by decide +kernel

private def box12112_26_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram850_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram851_run0 : Option (Grid 12) := box12112_26_gram851_run0Rows.map Grid.ofRows
private theorem box12112_26_gram851_run0_eq : (box12112_26_gram850_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram851_run0 := by decide +kernel

private theorem box12112_26_gram851_run : box12112_26_gram850_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram851_run0 :=
  box12112_26_gram851_run0_eq

def box12112_26_gram851 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram851_checked : box12112_26_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram850_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram851_run (by decide +kernel)

private def box12112_26_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram850_right.bind (run row12112Orientation.signs 32 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b893b6a8b5a194b873b563b263b372b17291729362a1526532b132713251329271b980a2b8a8b572857183b873b563b2635382b372b362815280528132b0329071))).map Grid.toRows)
private def box12112_26_gram852_run0 : Option (Grid 12) := box12112_26_gram852_run0Rows.map Grid.ofRows
private theorem box12112_26_gram852_run0_eq : (box12112_26_gram850_right.bind (run row12112Orientation.signs 32 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b893b6a8b5a194b873b563b263b372b17291729362a1526532b132713251329271b980a2b8a8b572857183b873b563b2635382b372b362815280528132b0329071)) = box12112_26_gram852_run0 := by decide +kernel

private def box12112_26_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram852_run0.bind (run row12112Orientation.signs 25 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b8))).map Grid.toRows)
private def box12112_26_gram852_run32 : Option (Grid 12) := box12112_26_gram852_run32Rows.map Grid.ofRows
private theorem box12112_26_gram852_run32_eq : (box12112_26_gram852_run0.bind (run row12112Orientation.signs 25 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b8)) = box12112_26_gram852_run32 := by decide +kernel

private theorem box12112_26_gram852_run : box12112_26_gram850_right.bind (run row12112Orientation.signs 57 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b893b6a8b5a194b873b563b263b372b17291729362a1526532b132713251329271b980a2b8a8b572857183b873b563b2635382b372b362815280528132b0329071) = box12112_26_gram852_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b893b6a8b5a194b873b563b263b372b17291729362a1526532b132713251329271b980a2b8a8b572857183b873b563b2635382b372b362815280528132b0329071 box12112_26_gram852_run0_eq (box12112_26_gram852_run32_eq)

def box12112_26_gram852 : Tree 12 := .close 57 0x514343b2b372b432543242b143514251532154ba51bab1a4b563b263b372b362a1526532b432b13243914251532151baa2b893b6a8b5a194b873b563b263b372b17291729362a1526532b132713251329271b980a2b8a8b572857183b873b563b2635382b372b362815280528132b0329071
private theorem box12112_26_gram852_checked : box12112_26_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram850_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram852_run (by decide +kernel)

def box12112_26_gram850 : Tree 12 := .split 38 0x72857563b263706376b2b372b362421072857563b26376b2b372b362403172857563b263b06376b2b372b3624391b263b372b362936292717285b263b372b2639162b0629062653261326032 2 8 (-152183712950926) box12112_26_gram851 box12112_26_gram852
private theorem box12112_26_gram850_checked : box12112_26_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram844_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram850_run box12112_26_gram850_left_eq box12112_26_gram850_right_eq box12112_26_gram851_checked box12112_26_gram852_checked

def box12112_26_gram844 : Tree 12 := .split 6 0x927175217283513250322130 3 6 (79065890324188) box12112_26_gram845 box12112_26_gram850
private theorem box12112_26_gram844_checked : box12112_26_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram843_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram844_run box12112_26_gram844_left_eq box12112_26_gram844_right_eq box12112_26_gram845_checked box12112_26_gram850_checked

private def box12112_26_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram843_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram853_run0 : Option (Grid 12) := box12112_26_gram853_run0Rows.map Grid.ofRows
private theorem box12112_26_gram853_run0_eq : (box12112_26_gram843_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram853_run0 := by decide +kernel

private theorem box12112_26_gram853_run : box12112_26_gram843_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram853_run0 :=
  box12112_26_gram853_run0_eq

def box12112_26_gram853 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram853_checked : box12112_26_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram843_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram853_run (by decide +kernel)

def box12112_26_gram843 : Tree 12 := .split 2 0xb120b063 2 3 (65247151483607) box12112_26_gram844 box12112_26_gram853
private theorem box12112_26_gram843_checked : box12112_26_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram842_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram843_run box12112_26_gram843_left_eq box12112_26_gram843_right_eq box12112_26_gram844_checked box12112_26_gram853_checked

private theorem box12112_26_gram854_run : box12112_26_gram842_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram842_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram842_right

private def box12112_26_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram842_right 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram854_left : Option (Grid 12) := box12112_26_gram854_leftRows.map Grid.ofRows
private theorem box12112_26_gram854_left_eq : splitChild? row12112Orientation.signs box12112_26_gram842_right 0 0 2 3 (65247151483607) false = box12112_26_gram854_left := by decide +kernel

private def box12112_26_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram842_right 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram854_right : Option (Grid 12) := box12112_26_gram854_rightRows.map Grid.ofRows
private theorem box12112_26_gram854_right_eq : splitChild? row12112Orientation.signs box12112_26_gram842_right 0 0 2 3 (65247151483607) true = box12112_26_gram854_right := by decide +kernel

private def box12112_26_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram854_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b1628152653251322130))).map Grid.toRows)
private def box12112_26_gram855_run0 : Option (Grid 12) := box12112_26_gram855_run0Rows.map Grid.ofRows
private theorem box12112_26_gram855_run0_eq : (box12112_26_gram854_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b1628152653251322130)) = box12112_26_gram855_run0 := by decide +kernel

private theorem box12112_26_gram855_run : box12112_26_gram854_left.bind (run row12112Orientation.signs 19 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b1628152653251322130) = box12112_26_gram855_run0 :=
  box12112_26_gram855_run0_eq

private def box12112_26_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram855_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram855_left : Option (Grid 12) := box12112_26_gram855_leftRows.map Grid.ofRows
private theorem box12112_26_gram855_left_eq : splitChild? row12112Orientation.signs box12112_26_gram855_run0 0 0 3 6 (79065890324188) false = box12112_26_gram855_left := by decide +kernel

private def box12112_26_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram855_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram855_right : Option (Grid 12) := box12112_26_gram855_rightRows.map Grid.ofRows
private theorem box12112_26_gram855_right_eq : splitChild? row12112Orientation.signs box12112_26_gram855_run0 0 0 3 6 (79065890324188) true = box12112_26_gram855_right := by decide +kernel

private def box12112_26_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram855_left.bind (run row12112Orientation.signs 11 0xb263b37272857563b2637263a1947683936291626132))).map Grid.toRows)
private def box12112_26_gram856_run0 : Option (Grid 12) := box12112_26_gram856_run0Rows.map Grid.ofRows
private theorem box12112_26_gram856_run0_eq : (box12112_26_gram855_left.bind (run row12112Orientation.signs 11 0xb263b37272857563b2637263a1947683936291626132)) = box12112_26_gram856_run0 := by decide +kernel

private theorem box12112_26_gram856_run : box12112_26_gram855_left.bind (run row12112Orientation.signs 11 0xb263b37272857563b2637263a1947683936291626132) = box12112_26_gram856_run0 :=
  box12112_26_gram856_run0_eq

private def box12112_26_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram856_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram856_left : Option (Grid 12) := box12112_26_gram856_leftRows.map Grid.ofRows
private theorem box12112_26_gram856_left_eq : splitChild? row12112Orientation.signs box12112_26_gram856_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram856_left := by decide +kernel

private def box12112_26_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram856_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram856_right : Option (Grid 12) := box12112_26_gram856_rightRows.map Grid.ofRows
private theorem box12112_26_gram856_right_eq : splitChild? row12112Orientation.signs box12112_26_gram856_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram856_right := by decide +kernel

private def box12112_26_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram856_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b362b263b372b362))).map Grid.toRows)
private def box12112_26_gram857_run0 : Option (Grid 12) := box12112_26_gram857_run0Rows.map Grid.ofRows
private theorem box12112_26_gram857_run0_eq : (box12112_26_gram856_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b362b263b372b362)) = box12112_26_gram857_run0 := by decide +kernel

private theorem box12112_26_gram857_run : box12112_26_gram856_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b362b263b372b362) = box12112_26_gram857_run0 :=
  box12112_26_gram857_run0_eq

private def box12112_26_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram857_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram857_left : Option (Grid 12) := box12112_26_gram857_leftRows.map Grid.ofRows
private theorem box12112_26_gram857_left_eq : splitChild? row12112Orientation.signs box12112_26_gram857_run0 0 0 2 3 (58986341586727) false = box12112_26_gram857_left := by decide +kernel

private def box12112_26_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram857_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram857_right : Option (Grid 12) := box12112_26_gram857_rightRows.map Grid.ofRows
private theorem box12112_26_gram857_right_eq : splitChild? row12112Orientation.signs box12112_26_gram857_run0 0 0 2 3 (58986341586727) true = box12112_26_gram857_right := by decide +kernel

private def box12112_26_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram857_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_26_gram858_run0 : Option (Grid 12) := box12112_26_gram858_run0Rows.map Grid.ofRows
private theorem box12112_26_gram858_run0_eq : (box12112_26_gram857_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130)) = box12112_26_gram858_run0 := by decide +kernel

private theorem box12112_26_gram858_run : box12112_26_gram857_left.bind (run row12112Orientation.signs 10 0x51bab1a5a194b56391626532b132613251322130) = box12112_26_gram858_run0 :=
  box12112_26_gram858_run0_eq

def box12112_26_gram858 : Tree 12 := .close 10 0x51bab1a5a194b56391626532b132613251322130
private theorem box12112_26_gram858_checked : box12112_26_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram857_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram858_run (by decide +kernel)

private def box12112_26_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram857_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a194b563b3629162b132613251322130))).map Grid.toRows)
private def box12112_26_gram859_run0 : Option (Grid 12) := box12112_26_gram859_run0Rows.map Grid.ofRows
private theorem box12112_26_gram859_run0_eq : (box12112_26_gram857_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a194b563b3629162b132613251322130)) = box12112_26_gram859_run0 := by decide +kernel

private theorem box12112_26_gram859_run : box12112_26_gram857_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a194b563b3629162b132613251322130) = box12112_26_gram859_run0 :=
  box12112_26_gram859_run0_eq

def box12112_26_gram859 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5a194b563b3629162b132613251322130
private theorem box12112_26_gram859_checked : box12112_26_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram857_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram859_run (by decide +kernel)

def box12112_26_gram857 : Tree 12 := .split 8 0xb263b372b263b372b362b263b372b362 2 3 (58986341586727) box12112_26_gram858 box12112_26_gram859
private theorem box12112_26_gram857_checked : box12112_26_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram856_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram857_run box12112_26_gram857_left_eq box12112_26_gram857_right_eq box12112_26_gram858_checked box12112_26_gram859_checked

private def box12112_26_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram856_right.bind (run row12112Orientation.signs 32 0xb43242b1b47174514351425174317521432151ba5496429695865386928642a5b1a5b563b263b372b362a1528632b13243916451a2b893b654969586a8b5b8738673b563b263b372b83276326532713251327283b2635382b372b362))).map Grid.toRows)
private def box12112_26_gram860_run0 : Option (Grid 12) := box12112_26_gram860_run0Rows.map Grid.ofRows
private theorem box12112_26_gram860_run0_eq : (box12112_26_gram856_right.bind (run row12112Orientation.signs 32 0xb43242b1b47174514351425174317521432151ba5496429695865386928642a5b1a5b563b263b372b362a1528632b13243916451a2b893b654969586a8b5b8738673b563b263b372b83276326532713251327283b2635382b372b362)) = box12112_26_gram860_run0 := by decide +kernel

private def box12112_26_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram860_run0.bind (run row12112Orientation.signs 14 0xb43242b1b47174514351425174317521432151ba5496429695865386))).map Grid.toRows)
private def box12112_26_gram860_run32 : Option (Grid 12) := box12112_26_gram860_run32Rows.map Grid.ofRows
private theorem box12112_26_gram860_run32_eq : (box12112_26_gram860_run0.bind (run row12112Orientation.signs 14 0xb43242b1b47174514351425174317521432151ba5496429695865386)) = box12112_26_gram860_run32 := by decide +kernel

private theorem box12112_26_gram860_run : box12112_26_gram856_right.bind (run row12112Orientation.signs 46 0xb43242b1b47174514351425174317521432151ba5496429695865386928642a5b1a5b563b263b372b362a1528632b13243916451a2b893b654969586a8b5b8738673b563b263b372b83276326532713251327283b2635382b372b362) = box12112_26_gram860_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb43242b1b47174514351425174317521432151ba5496429695865386928642a5b1a5b563b263b372b362a1528632b13243916451a2b893b654969586a8b5b8738673b563b263b372b83276326532713251327283b2635382b372b362 box12112_26_gram860_run0_eq (box12112_26_gram860_run32_eq)

def box12112_26_gram860 : Tree 12 := .close 46 0xb43242b1b47174514351425174317521432151ba5496429695865386928642a5b1a5b563b263b372b362a1528632b13243916451a2b893b654969586a8b5b8738673b563b263b372b83276326532713251327283b2635382b372b362
private theorem box12112_26_gram860_checked : box12112_26_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram856_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram860_run (by decide +kernel)

def box12112_26_gram856 : Tree 12 := .split 11 0xb263b37272857563b2637263a1947683936291626132 2 8 (-129547090978454) box12112_26_gram857 box12112_26_gram860
private theorem box12112_26_gram856_checked : box12112_26_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram855_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram856_run box12112_26_gram856_left_eq box12112_26_gram856_right_eq box12112_26_gram857_checked box12112_26_gram860_checked

private def box12112_26_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram855_right.bind (run row12112Orientation.signs 32 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b572b3b873b563b2637063b372b3627132439172857563b2637263b372b362936292717285768371837563b26372638163b372b3629162b0629062653261326032))).map Grid.toRows)
private def box12112_26_gram861_run0 : Option (Grid 12) := box12112_26_gram861_run0Rows.map Grid.ofRows
private theorem box12112_26_gram861_run0_eq : (box12112_26_gram855_right.bind (run row12112Orientation.signs 32 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b572b3b873b563b2637063b372b3627132439172857563b2637263b372b362936292717285768371837563b26372638163b372b3629162b0629062653261326032)) = box12112_26_gram861_run0 := by decide +kernel

private def box12112_26_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram861_run0.bind (run row12112Orientation.signs 17 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b5))).map Grid.toRows)
private def box12112_26_gram861_run32 : Option (Grid 12) := box12112_26_gram861_run32Rows.map Grid.ofRows
private theorem box12112_26_gram861_run32_eq : (box12112_26_gram861_run0.bind (run row12112Orientation.signs 17 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b5)) = box12112_26_gram861_run32 := by decide +kernel

private theorem box12112_26_gram861_run : box12112_26_gram855_right.bind (run row12112Orientation.signs 49 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b572b3b873b563b2637063b372b3627132439172857563b2637263b372b362936292717285768371837563b26372638163b372b3629162b0629062653261326032) = box12112_26_gram861_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b572b3b873b563b2637063b372b3627132439172857563b2637263b372b362936292717285768371837563b26372638163b372b3629162b0629062653261326032 box12112_26_gram861_run0_eq (box12112_26_gram861_run32_eq)

def box12112_26_gram861 : Tree 12 := .close 49 0xb194b432b1324321b980421042a580b3b873b263b063b372b36290714031a2b8a8b572b3b873b563b2637063b372b3627132439172857563b2637263b372b362936292717285768371837563b26372638163b372b3629162b0629062653261326032
private theorem box12112_26_gram861_checked : box12112_26_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram855_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram861_run (by decide +kernel)

def box12112_26_gram855 : Tree 12 := .split 19 0xb263b372b362b263b372b263b372b263b3729271728572837563b263b1628152653251322130 3 6 (79065890324188) box12112_26_gram856 box12112_26_gram861
private theorem box12112_26_gram855_checked : box12112_26_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram854_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram855_run box12112_26_gram855_left_eq box12112_26_gram855_right_eq box12112_26_gram856_checked box12112_26_gram861_checked

private def box12112_26_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram854_right.bind (run row12112Orientation.signs 8 0x92717521b1607283b063425351322130))).map Grid.toRows)
private def box12112_26_gram862_run0 : Option (Grid 12) := box12112_26_gram862_run0Rows.map Grid.ofRows
private theorem box12112_26_gram862_run0_eq : (box12112_26_gram854_right.bind (run row12112Orientation.signs 8 0x92717521b1607283b063425351322130)) = box12112_26_gram862_run0 := by decide +kernel

private theorem box12112_26_gram862_run : box12112_26_gram854_right.bind (run row12112Orientation.signs 8 0x92717521b1607283b063425351322130) = box12112_26_gram862_run0 :=
  box12112_26_gram862_run0_eq

private def box12112_26_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram862_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram862_left : Option (Grid 12) := box12112_26_gram862_leftRows.map Grid.ofRows
private theorem box12112_26_gram862_left_eq : splitChild? row12112Orientation.signs box12112_26_gram862_run0 0 0 3 6 (79065890324188) false = box12112_26_gram862_left := by decide +kernel

private def box12112_26_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram862_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram862_right : Option (Grid 12) := box12112_26_gram862_rightRows.map Grid.ofRows
private theorem box12112_26_gram862_right_eq : splitChild? row12112Orientation.signs box12112_26_gram862_run0 0 0 3 6 (79065890324188) true = box12112_26_gram862_right := by decide +kernel

private def box12112_26_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram862_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_26_gram863_run0 : Option (Grid 12) := box12112_26_gram863_run0Rows.map Grid.ofRows
private theorem box12112_26_gram863_run0_eq : (box12112_26_gram862_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_26_gram863_run0 := by decide +kernel

private theorem box12112_26_gram863_run : box12112_26_gram862_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_26_gram863_run0 :=
  box12112_26_gram863_run0_eq

private def box12112_26_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram863_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram863_left : Option (Grid 12) := box12112_26_gram863_leftRows.map Grid.ofRows
private theorem box12112_26_gram863_left_eq : splitChild? row12112Orientation.signs box12112_26_gram863_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram863_left := by decide +kernel

private def box12112_26_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram863_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram863_right : Option (Grid 12) := box12112_26_gram863_rightRows.map Grid.ofRows
private theorem box12112_26_gram863_right_eq : splitChild? row12112Orientation.signs box12112_26_gram863_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram863_right := by decide +kernel

private def box12112_26_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram863_left.bind (run row12112Orientation.signs 15 0xb2634391b372936292717285b263b3727521728572837183b26381528132))).map Grid.toRows)
private def box12112_26_gram864_run0 : Option (Grid 12) := box12112_26_gram864_run0Rows.map Grid.ofRows
private theorem box12112_26_gram864_run0_eq : (box12112_26_gram863_left.bind (run row12112Orientation.signs 15 0xb2634391b372936292717285b263b3727521728572837183b26381528132)) = box12112_26_gram864_run0 := by decide +kernel

private theorem box12112_26_gram864_run : box12112_26_gram863_left.bind (run row12112Orientation.signs 15 0xb2634391b372936292717285b263b3727521728572837183b26381528132) = box12112_26_gram864_run0 :=
  box12112_26_gram864_run0_eq

private def box12112_26_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram864_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram864_left : Option (Grid 12) := box12112_26_gram864_leftRows.map Grid.ofRows
private theorem box12112_26_gram864_left_eq : splitChild? row12112Orientation.signs box12112_26_gram864_run0 0 0 2 3 (71507961380487) false = box12112_26_gram864_left := by decide +kernel

private def box12112_26_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram864_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram864_right : Option (Grid 12) := box12112_26_gram864_rightRows.map Grid.ofRows
private theorem box12112_26_gram864_right_eq : splitChild? row12112Orientation.signs box12112_26_gram864_run0 0 0 2 3 (71507961380487) true = box12112_26_gram864_right := by decide +kernel

private def box12112_26_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram864_left.bind (run row12112Orientation.signs 23 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b26342535382b372b1729162815265327132613251322130))).map Grid.toRows)
private def box12112_26_gram865_run0 : Option (Grid 12) := box12112_26_gram865_run0Rows.map Grid.ofRows
private theorem box12112_26_gram865_run0_eq : (box12112_26_gram864_left.bind (run row12112Orientation.signs 23 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b26342535382b372b1729162815265327132613251322130)) = box12112_26_gram865_run0 := by decide +kernel

private theorem box12112_26_gram865_run : box12112_26_gram864_left.bind (run row12112Orientation.signs 23 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b26342535382b372b1729162815265327132613251322130) = box12112_26_gram865_run0 :=
  box12112_26_gram865_run0_eq

def box12112_26_gram865 : Tree 12 := .close 23 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b26342535382b372b1729162815265327132613251322130
private theorem box12112_26_gram865_checked : box12112_26_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram864_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram865_run (by decide +kernel)

private def box12112_26_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram864_right.bind (run row12112Orientation.signs 26 0xb194b483b972b872b372b172b962b832849192714321421092869186728391837183b2634253b3825382b3728632813261322130))).map Grid.toRows)
private def box12112_26_gram866_run0 : Option (Grid 12) := box12112_26_gram866_run0Rows.map Grid.ofRows
private theorem box12112_26_gram866_run0_eq : (box12112_26_gram864_right.bind (run row12112Orientation.signs 26 0xb194b483b972b872b372b172b962b832849192714321421092869186728391837183b2634253b3825382b3728632813261322130)) = box12112_26_gram866_run0 := by decide +kernel

private theorem box12112_26_gram866_run : box12112_26_gram864_right.bind (run row12112Orientation.signs 26 0xb194b483b972b872b372b172b962b832849192714321421092869186728391837183b2634253b3825382b3728632813261322130) = box12112_26_gram866_run0 :=
  box12112_26_gram866_run0_eq

def box12112_26_gram866 : Tree 12 := .close 26 0xb194b483b972b872b372b172b962b832849192714321421092869186728391837183b2634253b3825382b3728632813261322130
private theorem box12112_26_gram866_checked : box12112_26_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram864_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram866_run (by decide +kernel)

def box12112_26_gram864 : Tree 12 := .split 15 0xb2634391b372936292717285b263b3727521728572837183b26381528132 2 3 (71507961380487) box12112_26_gram865 box12112_26_gram866
private theorem box12112_26_gram864_checked : box12112_26_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram863_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram864_run box12112_26_gram864_left_eq box12112_26_gram864_right_eq box12112_26_gram865_checked box12112_26_gram866_checked

private def box12112_26_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram863_right.bind (run row12112Orientation.signs 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132))).map Grid.toRows)
private def box12112_26_gram867_run0 : Option (Grid 12) := box12112_26_gram867_run0Rows.map Grid.ofRows
private theorem box12112_26_gram867_run0_eq : (box12112_26_gram863_right.bind (run row12112Orientation.signs 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132)) = box12112_26_gram867_run0 := by decide +kernel

private theorem box12112_26_gram867_run : box12112_26_gram863_right.bind (run row12112Orientation.signs 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132) = box12112_26_gram867_run0 :=
  box12112_26_gram867_run0_eq

private def box12112_26_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram867_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram867_left : Option (Grid 12) := box12112_26_gram867_leftRows.map Grid.ofRows
private theorem box12112_26_gram867_left_eq : splitChild? row12112Orientation.signs box12112_26_gram867_run0 0 0 2 3 (71507961380487) false = box12112_26_gram867_left := by decide +kernel

private def box12112_26_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram867_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram867_right : Option (Grid 12) := box12112_26_gram867_rightRows.map Grid.ofRows
private theorem box12112_26_gram867_right_eq : splitChild? row12112Orientation.signs box12112_26_gram867_run0 0 0 2 3 (71507961380487) true = box12112_26_gram867_right := by decide +kernel

private def box12112_26_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram867_left.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_26_gram868_run0 : Option (Grid 12) := box12112_26_gram868_run0Rows.map Grid.ofRows
private theorem box12112_26_gram868_run0_eq : (box12112_26_gram867_left.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b1326132513292712130)) = box12112_26_gram868_run0 := by decide +kernel

private def box12112_26_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram868_run0.bind (run row12112Orientation.signs 3 0x54b15461b451))).map Grid.toRows)
private def box12112_26_gram868_run32 : Option (Grid 12) := box12112_26_gram868_run32Rows.map Grid.ofRows
private theorem box12112_26_gram868_run32_eq : (box12112_26_gram868_run0.bind (run row12112Orientation.signs 3 0x54b15461b451)) = box12112_26_gram868_run32 := by decide +kernel

private theorem box12112_26_gram868_run : box12112_26_gram867_left.bind (run row12112Orientation.signs 35 0x54b15461b451b52154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b1326132513292712130) = box12112_26_gram868_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x54b15461b451b52154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b1326132513292712130 box12112_26_gram868_run0_eq (box12112_26_gram868_run32_eq)

def box12112_26_gram868 : Tree 12 := .close 35 0x54b15461b451b52154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a251b3214210b1a5a1947283b563b263b372936291626532b1326132513292712130
private theorem box12112_26_gram868_checked : box12112_26_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram868_run (by decide +kernel)

private def box12112_26_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram867_right.bind (run row12112Orientation.signs 21 0xb241b4214296b172b43264514251432154bab563b263b432439142104253b37293629162653261322130))).map Grid.toRows)
private def box12112_26_gram869_run0 : Option (Grid 12) := box12112_26_gram869_run0Rows.map Grid.ofRows
private theorem box12112_26_gram869_run0_eq : (box12112_26_gram867_right.bind (run row12112Orientation.signs 21 0xb241b4214296b172b43264514251432154bab563b263b432439142104253b37293629162653261322130)) = box12112_26_gram869_run0 := by decide +kernel

private theorem box12112_26_gram869_run : box12112_26_gram867_right.bind (run row12112Orientation.signs 21 0xb241b4214296b172b43264514251432154bab563b263b432439142104253b37293629162653261322130) = box12112_26_gram869_run0 :=
  box12112_26_gram869_run0_eq

def box12112_26_gram869 : Tree 12 := .close 21 0xb241b4214296b172b43264514251432154bab563b263b432439142104253b37293629162653261322130
private theorem box12112_26_gram869_checked : box12112_26_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram867_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram869_run (by decide +kernel)

def box12112_26_gram867 : Tree 12 := .split 19 0xb263b372b263b3724031b263b37243917285b263b37293629271752172857183b26381528132 2 3 (71507961380487) box12112_26_gram868 box12112_26_gram869
private theorem box12112_26_gram867_checked : box12112_26_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram863_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram867_run box12112_26_gram867_left_eq box12112_26_gram867_right_eq box12112_26_gram868_checked box12112_26_gram869_checked

def box12112_26_gram863 : Tree 12 := .split 2 0x91626132 2 8 (-129547090978454) box12112_26_gram864 box12112_26_gram867
private theorem box12112_26_gram863_checked : box12112_26_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram862_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram863_run box12112_26_gram863_left_eq box12112_26_gram863_right_eq box12112_26_gram864_checked box12112_26_gram867_checked

private def box12112_26_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram862_right.bind (run row12112Orientation.signs 5 0x75637263768391626132))).map Grid.toRows)
private def box12112_26_gram870_run0 : Option (Grid 12) := box12112_26_gram870_run0Rows.map Grid.ofRows
private theorem box12112_26_gram870_run0_eq : (box12112_26_gram862_right.bind (run row12112Orientation.signs 5 0x75637263768391626132)) = box12112_26_gram870_run0 := by decide +kernel

private theorem box12112_26_gram870_run : box12112_26_gram862_right.bind (run row12112Orientation.signs 5 0x75637263768391626132) = box12112_26_gram870_run0 :=
  box12112_26_gram870_run0_eq

private def box12112_26_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram870_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram870_left : Option (Grid 12) := box12112_26_gram870_leftRows.map Grid.ofRows
private theorem box12112_26_gram870_left_eq : splitChild? row12112Orientation.signs box12112_26_gram870_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram870_left := by decide +kernel

private def box12112_26_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram870_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram870_right : Option (Grid 12) := box12112_26_gram870_rightRows.map Grid.ofRows
private theorem box12112_26_gram870_right_eq : splitChild? row12112Orientation.signs box12112_26_gram870_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram870_right := by decide +kernel

private def box12112_26_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram870_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b372b3624031b263b3724391b263b37293629271728572837183b26381528132))).map Grid.toRows)
private def box12112_26_gram871_run0 : Option (Grid 12) := box12112_26_gram871_run0Rows.map Grid.ofRows
private theorem box12112_26_gram871_run0_eq : (box12112_26_gram870_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b372b3624031b263b3724391b263b37293629271728572837183b26381528132)) = box12112_26_gram871_run0 := by decide +kernel

private theorem box12112_26_gram871_run : box12112_26_gram870_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b372b3624031b263b3724391b263b37293629271728572837183b26381528132) = box12112_26_gram871_run0 :=
  box12112_26_gram871_run0_eq

private def box12112_26_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram871_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram871_left : Option (Grid 12) := box12112_26_gram871_leftRows.map Grid.ofRows
private theorem box12112_26_gram871_left_eq : splitChild? row12112Orientation.signs box12112_26_gram871_run0 0 0 2 3 (71507961380487) false = box12112_26_gram871_left := by decide +kernel

private def box12112_26_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram871_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram871_right : Option (Grid 12) := box12112_26_gram871_rightRows.map Grid.ofRows
private theorem box12112_26_gram871_right_eq : splitChild? row12112Orientation.signs box12112_26_gram871_run0 0 0 2 3 (71507961380487) true = box12112_26_gram871_right := by decide +kernel

private def box12112_26_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram871_left.bind (run row12112Orientation.signs 32 0xb194b964b172b43242b1b451645143514251b98054bab1a5a1947183b873b563b263b06342535382b372b172b3629162b0629062815280526532b432613251326032503243212130))).map Grid.toRows)
private def box12112_26_gram872_run0 : Option (Grid 12) := box12112_26_gram872_run0Rows.map Grid.ofRows
private theorem box12112_26_gram872_run0_eq : (box12112_26_gram871_left.bind (run row12112Orientation.signs 32 0xb194b964b172b43242b1b451645143514251b98054bab1a5a1947183b873b563b263b06342535382b372b172b3629162b0629062815280526532b432613251326032503243212130)) = box12112_26_gram872_run0 := by decide +kernel

private def box12112_26_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram872_run0.bind (run row12112Orientation.signs 4 0xb194b964b172b432))).map Grid.toRows)
private def box12112_26_gram872_run32 : Option (Grid 12) := box12112_26_gram872_run32Rows.map Grid.ofRows
private theorem box12112_26_gram872_run32_eq : (box12112_26_gram872_run0.bind (run row12112Orientation.signs 4 0xb194b964b172b432)) = box12112_26_gram872_run32 := by decide +kernel

private theorem box12112_26_gram872_run : box12112_26_gram871_left.bind (run row12112Orientation.signs 36 0xb194b964b172b43242b1b451645143514251b98054bab1a5a1947183b873b563b263b06342535382b372b172b3629162b0629062815280526532b432613251326032503243212130) = box12112_26_gram872_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb194b964b172b43242b1b451645143514251b98054bab1a5a1947183b873b563b263b06342535382b372b172b3629162b0629062815280526532b432613251326032503243212130 box12112_26_gram872_run0_eq (box12112_26_gram872_run32_eq)

def box12112_26_gram872 : Tree 12 := .close 36 0xb194b964b172b43242b1b451645143514251b98054bab1a5a1947183b873b563b263b06342535382b372b172b3629162b0629062815280526532b432613251326032503243212130
private theorem box12112_26_gram872_checked : box12112_26_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram871_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram872_run (by decide +kernel)

private def box12112_26_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram871_right.bind (run row12112Orientation.signs 32 0x8173814343b271b2b372b142b43242b18461b45143514251849054ba51ba9086b1a5a1949183b563b2638453b38253825182906286326532b432b132813261325132803260329271403143212130))).map Grid.toRows)
private def box12112_26_gram873_run0 : Option (Grid 12) := box12112_26_gram873_run0Rows.map Grid.ofRows
private theorem box12112_26_gram873_run0_eq : (box12112_26_gram871_right.bind (run row12112Orientation.signs 32 0x8173814343b271b2b372b142b43242b18461b45143514251849054ba51ba9086b1a5a1949183b563b2638453b38253825182906286326532b432b132813261325132803260329271403143212130)) = box12112_26_gram873_run0 := by decide +kernel

private def box12112_26_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram873_run0.bind (run row12112Orientation.signs 7 0x8173814343b271b2b372b142b432))).map Grid.toRows)
private def box12112_26_gram873_run32 : Option (Grid 12) := box12112_26_gram873_run32Rows.map Grid.ofRows
private theorem box12112_26_gram873_run32_eq : (box12112_26_gram873_run0.bind (run row12112Orientation.signs 7 0x8173814343b271b2b372b142b432)) = box12112_26_gram873_run32 := by decide +kernel

private theorem box12112_26_gram873_run : box12112_26_gram871_right.bind (run row12112Orientation.signs 39 0x8173814343b271b2b372b142b43242b18461b45143514251849054ba51ba9086b1a5a1949183b563b2638453b38253825182906286326532b432b132813261325132803260329271403143212130) = box12112_26_gram873_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x8173814343b271b2b372b142b43242b18461b45143514251849054ba51ba9086b1a5a1949183b563b2638453b38253825182906286326532b432b132813261325132803260329271403143212130 box12112_26_gram873_run0_eq (box12112_26_gram873_run32_eq)

def box12112_26_gram873 : Tree 12 := .close 39 0x8173814343b271b2b372b142b43242b18461b45143514251849054ba51ba9086b1a5a1949183b563b2638453b38253825182906286326532b432b132813261325132803260329271403143212130
private theorem box12112_26_gram873_checked : box12112_26_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram871_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram873_run (by decide +kernel)

def box12112_26_gram871 : Tree 12 := .split 20 0xb263b3724210b263b372b3624031b263b3724391b263b37293629271728572837183b26381528132 2 3 (71507961380487) box12112_26_gram872 box12112_26_gram873
private theorem box12112_26_gram871_checked : box12112_26_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram870_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram871_run box12112_26_gram871_left_eq box12112_26_gram871_right_eq box12112_26_gram872_checked box12112_26_gram873_checked

private def box12112_26_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram870_right.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b372936292717285b263))).map Grid.toRows)
private def box12112_26_gram874_run0 : Option (Grid 12) := box12112_26_gram874_run0Rows.map Grid.ofRows
private theorem box12112_26_gram874_run0_eq : (box12112_26_gram870_right.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b372936292717285b263)) = box12112_26_gram874_run0 := by decide +kernel

private theorem box12112_26_gram874_run : box12112_26_gram870_right.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b372936292717285b263) = box12112_26_gram874_run0 :=
  box12112_26_gram874_run0_eq

private def box12112_26_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram874_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram874_left : Option (Grid 12) := box12112_26_gram874_leftRows.map Grid.ofRows
private theorem box12112_26_gram874_left_eq : splitChild? row12112Orientation.signs box12112_26_gram874_run0 0 0 2 3 (71507961380487) false = box12112_26_gram874_left := by decide +kernel

private def box12112_26_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram874_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram874_right : Option (Grid 12) := box12112_26_gram874_rightRows.map Grid.ofRows
private theorem box12112_26_gram874_right_eq : splitChild? row12112Orientation.signs box12112_26_gram874_run0 0 0 2 3 (71507961380487) true = box12112_26_gram874_right := by decide +kernel

private def box12112_26_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram874_left.bind (run row12112Orientation.signs 16 0xb1a4a194a152b432b132a2b8a8b5b873b563b263b372b3629162653243212130))).map Grid.toRows)
private def box12112_26_gram875_run0 : Option (Grid 12) := box12112_26_gram875_run0Rows.map Grid.ofRows
private theorem box12112_26_gram875_run0_eq : (box12112_26_gram874_left.bind (run row12112Orientation.signs 16 0xb1a4a194a152b432b132a2b8a8b5b873b563b263b372b3629162653243212130)) = box12112_26_gram875_run0 := by decide +kernel

private theorem box12112_26_gram875_run : box12112_26_gram874_left.bind (run row12112Orientation.signs 16 0xb1a4a194a152b432b132a2b8a8b5b873b563b263b372b3629162653243212130) = box12112_26_gram875_run0 :=
  box12112_26_gram875_run0_eq

def box12112_26_gram875 : Tree 12 := .close 16 0xb1a4a194a152b432b132a2b8a8b5b873b563b263b372b3629162653243212130
private theorem box12112_26_gram875_checked : box12112_26_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram874_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram875_run (by decide +kernel)

private def box12112_26_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram874_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263b372b362916281526532b432b13281326132513243212130))).map Grid.toRows)
private def box12112_26_gram876_run0 : Option (Grid 12) := box12112_26_gram876_run0Rows.map Grid.ofRows
private theorem box12112_26_gram876_run0_eq : (box12112_26_gram874_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263b372b362916281526532b432b13281326132513243212130)) = box12112_26_gram876_run0 := by decide +kernel

private def box12112_26_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram876_run0.bind (run row12112Orientation.signs 4 0xb4214296b1a4a194))).map Grid.toRows)
private def box12112_26_gram876_run32 : Option (Grid 12) := box12112_26_gram876_run32Rows.map Grid.ofRows
private theorem box12112_26_gram876_run32_eq : (box12112_26_gram876_run0.bind (run row12112Orientation.signs 4 0xb4214296b1a4a194)) = box12112_26_gram876_run32 := by decide +kernel

private theorem box12112_26_gram876_run : box12112_26_gram874_right.bind (run row12112Orientation.signs 36 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263b372b362916281526532b432b13281326132513243212130) = box12112_26_gram876_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263b372b362916281526532b432b13281326132513243212130 box12112_26_gram876_run0_eq (box12112_26_gram876_run32_eq)

def box12112_26_gram876 : Tree 12 := .close 36 0xb4214296b1a4a194a95442b3b2639582b372b172a142b432a2b142b1927164514351425154baa19472837183b563b263b372b362916281526532b432b13281326132513243212130
private theorem box12112_26_gram876_checked : box12112_26_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram874_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram876_run (by decide +kernel)

def box12112_26_gram874 : Tree 12 := .split 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b372936292717285b263 2 3 (71507961380487) box12112_26_gram875 box12112_26_gram876
private theorem box12112_26_gram874_checked : box12112_26_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram870_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram874_run box12112_26_gram874_left_eq box12112_26_gram874_right_eq box12112_26_gram875_checked box12112_26_gram876_checked

def box12112_26_gram870 : Tree 12 := .split 5 0x75637263768391626132 2 8 (-129547090978454) box12112_26_gram871 box12112_26_gram874
private theorem box12112_26_gram870_checked : box12112_26_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram862_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram870_run box12112_26_gram870_left_eq box12112_26_gram870_right_eq box12112_26_gram871_checked box12112_26_gram874_checked

def box12112_26_gram862 : Tree 12 := .split 8 0x92717521b1607283b063425351322130 3 6 (79065890324188) box12112_26_gram863 box12112_26_gram870
private theorem box12112_26_gram862_checked : box12112_26_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram854_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram862_run box12112_26_gram862_left_eq box12112_26_gram862_right_eq box12112_26_gram863_checked box12112_26_gram870_checked

def box12112_26_gram854 : Tree 12 := .split 0 0x0 2 3 (65247151483607) box12112_26_gram855 box12112_26_gram862
private theorem box12112_26_gram854_checked : box12112_26_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram842_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram854_run box12112_26_gram854_left_eq box12112_26_gram854_right_eq box12112_26_gram855_checked box12112_26_gram862_checked

def box12112_26_gram842 : Tree 12 := .split 6 0x768350635162653261326032 2 8 (-140865401964690) box12112_26_gram843 box12112_26_gram854
theorem box12112_26_gram842_checked : box12112_26_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram841_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram842_run box12112_26_gram842_left_eq box12112_26_gram842_right_eq box12112_26_gram843_checked box12112_26_gram854_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
