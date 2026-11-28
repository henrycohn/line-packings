module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram215_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_21_gram287_run0 : Option (Grid 12) := box12112_21_gram287_run0Rows.map Grid.ofRows
private theorem box12112_21_gram287_run0_eq : (box12112_21_gram215_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_21_gram287_run0 := by decide +kernel

private theorem box12112_21_gram287_run : box12112_21_gram215_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_21_gram287_run0 :=
  box12112_21_gram287_run0_eq

private def box12112_21_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram287_run0 0 0 3 6 (-5726427362695) false).map Grid.toRows)
private def box12112_21_gram287_left : Option (Grid 12) := box12112_21_gram287_leftRows.map Grid.ofRows
private theorem box12112_21_gram287_left_eq : splitChild? row12112Orientation.signs box12112_21_gram287_run0 0 0 3 6 (-5726427362695) false = box12112_21_gram287_left := by decide +kernel

private def box12112_21_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram287_run0 0 0 3 6 (-5726427362695) true).map Grid.toRows)
private def box12112_21_gram287_right : Option (Grid 12) := box12112_21_gram287_rightRows.map Grid.ofRows
private theorem box12112_21_gram287_right_eq : splitChild? row12112Orientation.signs box12112_21_gram287_run0 0 0 3 6 (-5726427362695) true = box12112_21_gram287_right := by decide +kernel

private def box12112_21_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram287_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032))).map Grid.toRows)
private def box12112_21_gram288_run0 : Option (Grid 12) := box12112_21_gram288_run0Rows.map Grid.ofRows
private theorem box12112_21_gram288_run0_eq : (box12112_21_gram287_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032)) = box12112_21_gram288_run0 := by decide +kernel

private theorem box12112_21_gram288_run : box12112_21_gram287_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032) = box12112_21_gram288_run0 :=
  box12112_21_gram288_run0_eq

private def box12112_21_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram288_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram288_left : Option (Grid 12) := box12112_21_gram288_leftRows.map Grid.ofRows
private theorem box12112_21_gram288_left_eq : splitChild? row12112Orientation.signs box12112_21_gram288_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram288_left := by decide +kernel

private def box12112_21_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram288_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram288_right : Option (Grid 12) := box12112_21_gram288_rightRows.map Grid.ofRows
private theorem box12112_21_gram288_right_eq : splitChild? row12112Orientation.signs box12112_21_gram288_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram288_right := by decide +kernel

private def box12112_21_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram288_left.bind (run row12112Orientation.signs 19 0x3298829692868692936286329271329882967285918393629271752192867283918386328132))).map Grid.toRows)
private def box12112_21_gram289_run0 : Option (Grid 12) := box12112_21_gram289_run0Rows.map Grid.ofRows
private theorem box12112_21_gram289_run0_eq : (box12112_21_gram288_left.bind (run row12112Orientation.signs 19 0x3298829692868692936286329271329882967285918393629271752192867283918386328132)) = box12112_21_gram289_run0 := by decide +kernel

private theorem box12112_21_gram289_run : box12112_21_gram288_left.bind (run row12112Orientation.signs 19 0x3298829692868692936286329271329882967285918393629271752192867283918386328132) = box12112_21_gram289_run0 :=
  box12112_21_gram289_run0_eq

def box12112_21_gram289 : Tree 12 := .close 19 0x3298829692868692936286329271329882967285918393629271752192867283918386328132
private theorem box12112_21_gram289_checked : box12112_21_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram289_run (by decide +kernel)

private theorem box12112_21_gram290_run : box12112_21_gram288_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram288_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram288_right

private def box12112_21_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram288_right 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram290_left : Option (Grid 12) := box12112_21_gram290_leftRows.map Grid.ofRows
private theorem box12112_21_gram290_left_eq : splitChild? row12112Orientation.signs box12112_21_gram288_right 0 0 2 3 (64579533259247) false = box12112_21_gram290_left := by decide +kernel

private def box12112_21_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram288_right 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram290_right : Option (Grid 12) := box12112_21_gram290_rightRows.map Grid.ofRows
private theorem box12112_21_gram290_right_eq : splitChild? row12112Orientation.signs box12112_21_gram288_right 0 0 2 3 (64579533259247) true = box12112_21_gram290_right := by decide +kernel

private def box12112_21_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram290_left.bind (run row12112Orientation.signs 2 0x50322130))).map Grid.toRows)
private def box12112_21_gram291_run0 : Option (Grid 12) := box12112_21_gram291_run0Rows.map Grid.ofRows
private theorem box12112_21_gram291_run0_eq : (box12112_21_gram290_left.bind (run row12112Orientation.signs 2 0x50322130)) = box12112_21_gram291_run0 := by decide +kernel

private theorem box12112_21_gram291_run : box12112_21_gram290_left.bind (run row12112Orientation.signs 2 0x50322130) = box12112_21_gram291_run0 :=
  box12112_21_gram291_run0_eq

private def box12112_21_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram291_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram291_left : Option (Grid 12) := box12112_21_gram291_leftRows.map Grid.ofRows
private theorem box12112_21_gram291_left_eq : splitChild? row12112Orientation.signs box12112_21_gram291_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram291_left := by decide +kernel

private def box12112_21_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram291_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram291_right : Option (Grid 12) := box12112_21_gram291_rightRows.map Grid.ofRows
private theorem box12112_21_gram291_right_eq : splitChild? row12112Orientation.signs box12112_21_gram291_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram291_right := by decide +kernel

private def box12112_21_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram291_left.bind (run row12112Orientation.signs 6 0x867393629062653261326032))).map Grid.toRows)
private def box12112_21_gram292_run0 : Option (Grid 12) := box12112_21_gram292_run0Rows.map Grid.ofRows
private theorem box12112_21_gram292_run0_eq : (box12112_21_gram291_left.bind (run row12112Orientation.signs 6 0x867393629062653261326032)) = box12112_21_gram292_run0 := by decide +kernel

private theorem box12112_21_gram292_run : box12112_21_gram291_left.bind (run row12112Orientation.signs 6 0x867393629062653261326032) = box12112_21_gram292_run0 :=
  box12112_21_gram292_run0_eq

private def box12112_21_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram292_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram292_left : Option (Grid 12) := box12112_21_gram292_leftRows.map Grid.ofRows
private theorem box12112_21_gram292_left_eq : splitChild? row12112Orientation.signs box12112_21_gram292_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram292_left := by decide +kernel

private def box12112_21_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram292_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram292_right : Option (Grid 12) := box12112_21_gram292_rightRows.map Grid.ofRows
private theorem box12112_21_gram292_right_eq : splitChild? row12112Orientation.signs box12112_21_gram292_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram292_right := by decide +kernel

private def box12112_21_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram292_left.bind (run row12112Orientation.signs 28 0x6310619860988196908681638063907186907132907172859065918370639582956293629271752192867683728391835082805286328132))).map Grid.toRows)
private def box12112_21_gram293_run0 : Option (Grid 12) := box12112_21_gram293_run0Rows.map Grid.ofRows
private theorem box12112_21_gram293_run0_eq : (box12112_21_gram292_left.bind (run row12112Orientation.signs 28 0x6310619860988196908681638063907186907132907172859065918370639582956293629271752192867683728391835082805286328132)) = box12112_21_gram293_run0 := by decide +kernel

private theorem box12112_21_gram293_run : box12112_21_gram292_left.bind (run row12112Orientation.signs 28 0x6310619860988196908681638063907186907132907172859065918370639582956293629271752192867683728391835082805286328132) = box12112_21_gram293_run0 :=
  box12112_21_gram293_run0_eq

def box12112_21_gram293 : Tree 12 := .close 28 0x6310619860988196908681638063907186907132907172859065918370639582956293629271752192867683728391835082805286328132
private theorem box12112_21_gram293_checked : box12112_21_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram293_run (by decide +kernel)

private def box12112_21_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram292_right.bind (run row12112Orientation.signs 32 0x632161b721b7b1a57683b563b2636582b372b172869090869065b263806395826582b3729271907186909065a1949183b2639582b3729362927190719286b276b16576838063863265327132513270325032728391835382508286528132))).map Grid.toRows)
private def box12112_21_gram294_run0 : Option (Grid 12) := box12112_21_gram294_run0Rows.map Grid.ofRows
private theorem box12112_21_gram294_run0_eq : (box12112_21_gram292_right.bind (run row12112Orientation.signs 32 0x632161b721b7b1a57683b563b2636582b372b172869090869065b263806395826582b3729271907186909065a1949183b2639582b3729362927190719286b276b16576838063863265327132513270325032728391835382508286528132)) = box12112_21_gram294_run0 := by decide +kernel

private def box12112_21_gram294_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram294_run0.bind (run row12112Orientation.signs 15 0x632161b721b7b1a57683b563b2636582b372b172869090869065b2638063))).map Grid.toRows)
private def box12112_21_gram294_run32 : Option (Grid 12) := box12112_21_gram294_run32Rows.map Grid.ofRows
private theorem box12112_21_gram294_run32_eq : (box12112_21_gram294_run0.bind (run row12112Orientation.signs 15 0x632161b721b7b1a57683b563b2636582b372b172869090869065b2638063)) = box12112_21_gram294_run32 := by decide +kernel

private theorem box12112_21_gram294_run : box12112_21_gram292_right.bind (run row12112Orientation.signs 47 0x632161b721b7b1a57683b563b2636582b372b172869090869065b263806395826582b3729271907186909065a1949183b2639582b3729362927190719286b276b16576838063863265327132513270325032728391835382508286528132) = box12112_21_gram294_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x632161b721b7b1a57683b563b2636582b372b172869090869065b263806395826582b3729271907186909065a1949183b2639582b3729362927190719286b276b16576838063863265327132513270325032728391835382508286528132 box12112_21_gram294_run0_eq (box12112_21_gram294_run32_eq)

def box12112_21_gram294 : Tree 12 := .close 47 0x632161b721b7b1a57683b563b2636582b372b172869090869065b263806395826582b3729271907186909065a1949183b2639582b3729362927190719286b276b16576838063863265327132513270325032728391835382508286528132
private theorem box12112_21_gram294_checked : box12112_21_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram292_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram294_run (by decide +kernel)

def box12112_21_gram292 : Tree 12 := .split 6 0x867393629062653261326032 2 8 (-127832457398718) box12112_21_gram293 box12112_21_gram294
private theorem box12112_21_gram292_checked : box12112_21_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram292_run box12112_21_gram292_left_eq box12112_21_gram292_right_eq box12112_21_gram293_checked box12112_21_gram294_checked

private def box12112_21_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram291_right.bind (run row12112Orientation.signs 6 0xb26393629062653261326032))).map Grid.toRows)
private def box12112_21_gram295_run0 : Option (Grid 12) := box12112_21_gram295_run0Rows.map Grid.ofRows
private theorem box12112_21_gram295_run0_eq : (box12112_21_gram291_right.bind (run row12112Orientation.signs 6 0xb26393629062653261326032)) = box12112_21_gram295_run0 := by decide +kernel

private theorem box12112_21_gram295_run : box12112_21_gram291_right.bind (run row12112Orientation.signs 6 0xb26393629062653261326032) = box12112_21_gram295_run0 :=
  box12112_21_gram295_run0_eq

private def box12112_21_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram295_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram295_left : Option (Grid 12) := box12112_21_gram295_leftRows.map Grid.ofRows
private theorem box12112_21_gram295_left_eq : splitChild? row12112Orientation.signs box12112_21_gram295_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram295_left := by decide +kernel

private def box12112_21_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram295_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram295_right : Option (Grid 12) := box12112_21_gram295_rightRows.map Grid.ofRows
private theorem box12112_21_gram295_right_eq : splitChild? row12112Orientation.signs box12112_21_gram295_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram295_right := by decide +kernel

private def box12112_21_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram295_left.bind (run row12112Orientation.signs 10 0x7132728575327063752176837283918386328132))).map Grid.toRows)
private def box12112_21_gram296_run0 : Option (Grid 12) := box12112_21_gram296_run0Rows.map Grid.ofRows
private theorem box12112_21_gram296_run0_eq : (box12112_21_gram295_left.bind (run row12112Orientation.signs 10 0x7132728575327063752176837283918386328132)) = box12112_21_gram296_run0 := by decide +kernel

private theorem box12112_21_gram296_run : box12112_21_gram295_left.bind (run row12112Orientation.signs 10 0x7132728575327063752176837283918386328132) = box12112_21_gram296_run0 :=
  box12112_21_gram296_run0_eq

private def box12112_21_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram296_run0 0 0 2 3 (57974711414766) false).map Grid.toRows)
private def box12112_21_gram296_left : Option (Grid 12) := box12112_21_gram296_leftRows.map Grid.ofRows
private theorem box12112_21_gram296_left_eq : splitChild? row12112Orientation.signs box12112_21_gram296_run0 0 0 2 3 (57974711414766) false = box12112_21_gram296_left := by decide +kernel

private def box12112_21_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram296_run0 0 0 2 3 (57974711414766) true).map Grid.toRows)
private def box12112_21_gram296_right : Option (Grid 12) := box12112_21_gram296_rightRows.map Grid.ofRows
private theorem box12112_21_gram296_right_eq : splitChild? row12112Orientation.signs box12112_21_gram296_run0 0 0 2 3 (57974711414766) true = box12112_21_gram296_right := by decide +kernel

private def box12112_21_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram296_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691838063936290628690928690628652815265328132613251326032927190712130))).map Grid.toRows)
private def box12112_21_gram297_run0 : Option (Grid 12) := box12112_21_gram297_run0Rows.map Grid.ofRows
private theorem box12112_21_gram297_run0_eq : (box12112_21_gram296_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691838063936290628690928690628652815265328132613251326032927190712130)) = box12112_21_gram297_run0 := by decide +kernel

private theorem box12112_21_gram297_run : box12112_21_gram296_left.bind (run row12112Orientation.signs 23 0x84918461869061988196908691838063936290628690928690628652815265328132613251326032927190712130) = box12112_21_gram297_run0 :=
  box12112_21_gram297_run0_eq

def box12112_21_gram297 : Tree 12 := .close 23 0x84918461869061988196908691838063936290628690928690628652815265328132613251326032927190712130
private theorem box12112_21_gram297_checked : box12112_21_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram296_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram297_run (by decide +kernel)

private def box12112_21_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram296_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130))).map Grid.toRows)
private def box12112_21_gram298_run0 : Option (Grid 12) := box12112_21_gram298_run0Rows.map Grid.ofRows
private theorem box12112_21_gram298_run0_eq : (box12112_21_gram296_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130)) = box12112_21_gram298_run0 := by decide +kernel

private theorem box12112_21_gram298_run : box12112_21_gram296_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130) = box12112_21_gram298_run0 :=
  box12112_21_gram298_run0_eq

def box12112_21_gram298 : Tree 12 := .close 6 0x829692868652863292712130
private theorem box12112_21_gram298_checked : box12112_21_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram296_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram298_run (by decide +kernel)

def box12112_21_gram296 : Tree 12 := .split 10 0x7132728575327063752176837283918386328132 2 3 (57974711414766) box12112_21_gram297 box12112_21_gram298
private theorem box12112_21_gram296_checked : box12112_21_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram296_run box12112_21_gram296_left_eq box12112_21_gram296_right_eq box12112_21_gram297_checked box12112_21_gram298_checked

private def box12112_21_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram295_right.bind (run row12112Orientation.signs 28 0x2183817371b2817272b1b271b1a5b563b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652))).map Grid.toRows)
private def box12112_21_gram299_run0 : Option (Grid 12) := box12112_21_gram299_run0Rows.map Grid.ofRows
private theorem box12112_21_gram299_run0_eq : (box12112_21_gram295_right.bind (run row12112Orientation.signs 28 0x2183817371b2817272b1b271b1a5b563b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652)) = box12112_21_gram299_run0 := by decide +kernel

private theorem box12112_21_gram299_run : box12112_21_gram295_right.bind (run row12112Orientation.signs 28 0x2183817371b2817272b1b271b1a5b563b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652) = box12112_21_gram299_run0 :=
  box12112_21_gram299_run0_eq

def box12112_21_gram299 : Tree 12 := .close 28 0x2183817371b2817272b1b271b1a5b563b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652
private theorem box12112_21_gram299_checked : box12112_21_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram299_run (by decide +kernel)

def box12112_21_gram295 : Tree 12 := .split 6 0xb26393629062653261326032 2 8 (-127832457398718) box12112_21_gram296 box12112_21_gram299
private theorem box12112_21_gram295_checked : box12112_21_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram291_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram295_run box12112_21_gram295_left_eq box12112_21_gram295_right_eq box12112_21_gram296_checked box12112_21_gram299_checked

def box12112_21_gram291 : Tree 12 := .split 2 0x50322130 3 6 (-17591877666999) box12112_21_gram292 box12112_21_gram295
private theorem box12112_21_gram291_checked : box12112_21_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram290_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram291_run box12112_21_gram291_left_eq box12112_21_gram291_right_eq box12112_21_gram292_checked box12112_21_gram295_checked

private def box12112_21_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram290_right.bind (run row12112Orientation.signs 9 0x927175217283918386328132513250322130))).map Grid.toRows)
private def box12112_21_gram300_run0 : Option (Grid 12) := box12112_21_gram300_run0Rows.map Grid.ofRows
private theorem box12112_21_gram300_run0_eq : (box12112_21_gram290_right.bind (run row12112Orientation.signs 9 0x927175217283918386328132513250322130)) = box12112_21_gram300_run0 := by decide +kernel

private theorem box12112_21_gram300_run : box12112_21_gram290_right.bind (run row12112Orientation.signs 9 0x927175217283918386328132513250322130) = box12112_21_gram300_run0 :=
  box12112_21_gram300_run0_eq

private def box12112_21_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram300_run0 0 0 3 6 (-17591877666999) false).map Grid.toRows)
private def box12112_21_gram300_left : Option (Grid 12) := box12112_21_gram300_leftRows.map Grid.ofRows
private theorem box12112_21_gram300_left_eq : splitChild? row12112Orientation.signs box12112_21_gram300_run0 0 0 3 6 (-17591877666999) false = box12112_21_gram300_left := by decide +kernel

private def box12112_21_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram300_run0 0 0 3 6 (-17591877666999) true).map Grid.toRows)
private def box12112_21_gram300_right : Option (Grid 12) := box12112_21_gram300_rightRows.map Grid.ofRows
private theorem box12112_21_gram300_right_eq : splitChild? row12112Orientation.signs box12112_21_gram300_run0 0 0 3 6 (-17591877666999) true = box12112_21_gram300_right := by decide +kernel

private def box12112_21_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram300_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632))).map Grid.toRows)
private def box12112_21_gram301_run0 : Option (Grid 12) := box12112_21_gram301_run0Rows.map Grid.ofRows
private theorem box12112_21_gram301_run0_eq : (box12112_21_gram300_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632)) = box12112_21_gram301_run0 := by decide +kernel

private theorem box12112_21_gram301_run : box12112_21_gram300_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632) = box12112_21_gram301_run0 :=
  box12112_21_gram301_run0_eq

def box12112_21_gram301 : Tree 12 := .close 8 0x98628632927182969286867372638632
private theorem box12112_21_gram301_checked : box12112_21_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram301_run (by decide +kernel)

private def box12112_21_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram300_right.bind (run row12112Orientation.signs 9 0x706390317683918386739362653261326032))).map Grid.toRows)
private def box12112_21_gram302_run0 : Option (Grid 12) := box12112_21_gram302_run0Rows.map Grid.ofRows
private theorem box12112_21_gram302_run0_eq : (box12112_21_gram300_right.bind (run row12112Orientation.signs 9 0x706390317683918386739362653261326032)) = box12112_21_gram302_run0 := by decide +kernel

private theorem box12112_21_gram302_run : box12112_21_gram300_right.bind (run row12112Orientation.signs 9 0x706390317683918386739362653261326032) = box12112_21_gram302_run0 :=
  box12112_21_gram302_run0_eq

private def box12112_21_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram302_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram302_left : Option (Grid 12) := box12112_21_gram302_leftRows.map Grid.ofRows
private theorem box12112_21_gram302_left_eq : splitChild? row12112Orientation.signs box12112_21_gram302_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram302_left := by decide +kernel

private def box12112_21_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram302_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram302_right : Option (Grid 12) := box12112_21_gram302_rightRows.map Grid.ofRows
private theorem box12112_21_gram302_right_eq : splitChild? row12112Orientation.signs box12112_21_gram302_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram302_right := by decide +kernel

private def box12112_21_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram302_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_21_gram303_run0 : Option (Grid 12) := box12112_21_gram303_run0Rows.map Grid.ofRows
private theorem box12112_21_gram303_run0_eq : (box12112_21_gram302_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_21_gram303_run0 := by decide +kernel

private theorem box12112_21_gram303_run : box12112_21_gram302_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_21_gram303_run0 :=
  box12112_21_gram303_run0_eq

def box12112_21_gram303 : Tree 12 := .close 2 0x82968632
private theorem box12112_21_gram303_checked : box12112_21_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram303_run (by decide +kernel)

private def box12112_21_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram302_right.bind (run row12112Orientation.signs 22 0x8196918386929362863281326198829692868163869090659582956292719071728591837183508281528132))).map Grid.toRows)
private def box12112_21_gram304_run0 : Option (Grid 12) := box12112_21_gram304_run0Rows.map Grid.ofRows
private theorem box12112_21_gram304_run0_eq : (box12112_21_gram302_right.bind (run row12112Orientation.signs 22 0x8196918386929362863281326198829692868163869090659582956292719071728591837183508281528132)) = box12112_21_gram304_run0 := by decide +kernel

private theorem box12112_21_gram304_run : box12112_21_gram302_right.bind (run row12112Orientation.signs 22 0x8196918386929362863281326198829692868163869090659582956292719071728591837183508281528132) = box12112_21_gram304_run0 :=
  box12112_21_gram304_run0_eq

def box12112_21_gram304 : Tree 12 := .close 22 0x8196918386929362863281326198829692868163869090659582956292719071728591837183508281528132
private theorem box12112_21_gram304_checked : box12112_21_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram302_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram304_run (by decide +kernel)

def box12112_21_gram302 : Tree 12 := .split 9 0x706390317683918386739362653261326032 2 8 (-127832457398718) box12112_21_gram303 box12112_21_gram304
private theorem box12112_21_gram302_checked : box12112_21_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram300_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram302_run box12112_21_gram302_left_eq box12112_21_gram302_right_eq box12112_21_gram303_checked box12112_21_gram304_checked

def box12112_21_gram300 : Tree 12 := .split 9 0x927175217283918386328132513250322130 3 6 (-17591877666999) box12112_21_gram301 box12112_21_gram302
private theorem box12112_21_gram300_checked : box12112_21_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram290_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram300_run box12112_21_gram300_left_eq box12112_21_gram300_right_eq box12112_21_gram301_checked box12112_21_gram302_checked

def box12112_21_gram290 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram291 box12112_21_gram300
private theorem box12112_21_gram290_checked : box12112_21_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram288_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram290_run box12112_21_gram290_left_eq box12112_21_gram290_right_eq box12112_21_gram291_checked box12112_21_gram300_checked

def box12112_21_gram288 : Tree 12 := .split 9 0x936251329271512086737263506365326032 2 8 (-139263774643869) box12112_21_gram289 box12112_21_gram290
private theorem box12112_21_gram288_checked : box12112_21_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram287_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram288_run box12112_21_gram288_left_eq box12112_21_gram288_right_eq box12112_21_gram289_checked box12112_21_gram290_checked

private def box12112_21_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram287_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_21_gram305_run0 : Option (Grid 12) := box12112_21_gram305_run0Rows.map Grid.ofRows
private theorem box12112_21_gram305_run0_eq : (box12112_21_gram287_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_21_gram305_run0 := by decide +kernel

private theorem box12112_21_gram305_run : box12112_21_gram287_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_21_gram305_run0 :=
  box12112_21_gram305_run0_eq

private def box12112_21_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram305_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram305_left : Option (Grid 12) := box12112_21_gram305_leftRows.map Grid.ofRows
private theorem box12112_21_gram305_left_eq : splitChild? row12112Orientation.signs box12112_21_gram305_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram305_left := by decide +kernel

private def box12112_21_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram305_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram305_right : Option (Grid 12) := box12112_21_gram305_rightRows.map Grid.ofRows
private theorem box12112_21_gram305_right_eq : splitChild? row12112Orientation.signs box12112_21_gram305_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram305_right := by decide +kernel

private theorem box12112_21_gram306_run : box12112_21_gram305_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram305_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram305_left

private def box12112_21_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram305_left 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram306_left : Option (Grid 12) := box12112_21_gram306_leftRows.map Grid.ofRows
private theorem box12112_21_gram306_left_eq : splitChild? row12112Orientation.signs box12112_21_gram305_left 0 0 2 3 (64579533259247) false = box12112_21_gram306_left := by decide +kernel

private def box12112_21_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram305_left 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram306_right : Option (Grid 12) := box12112_21_gram306_rightRows.map Grid.ofRows
private theorem box12112_21_gram306_right_eq : splitChild? row12112Orientation.signs box12112_21_gram305_left 0 0 2 3 (64579533259247) true = box12112_21_gram306_right := by decide +kernel

private def box12112_21_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram306_left.bind (run row12112Orientation.signs 19 0x9071703292717285752172839183718393629062815280528632813251326032503292712130))).map Grid.toRows)
private def box12112_21_gram307_run0 : Option (Grid 12) := box12112_21_gram307_run0Rows.map Grid.ofRows
private theorem box12112_21_gram307_run0_eq : (box12112_21_gram306_left.bind (run row12112Orientation.signs 19 0x9071703292717285752172839183718393629062815280528632813251326032503292712130)) = box12112_21_gram307_run0 := by decide +kernel

private theorem box12112_21_gram307_run : box12112_21_gram306_left.bind (run row12112Orientation.signs 19 0x9071703292717285752172839183718393629062815280528632813251326032503292712130) = box12112_21_gram307_run0 :=
  box12112_21_gram307_run0_eq

private def box12112_21_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram307_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram307_left : Option (Grid 12) := box12112_21_gram307_leftRows.map Grid.ofRows
private theorem box12112_21_gram307_left_eq : splitChild? row12112Orientation.signs box12112_21_gram307_run0 0 0 3 6 (6139022941609) false = box12112_21_gram307_left := by decide +kernel

private def box12112_21_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram307_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram307_right : Option (Grid 12) := box12112_21_gram307_rightRows.map Grid.ofRows
private theorem box12112_21_gram307_right_eq : splitChild? row12112Orientation.signs box12112_21_gram307_run0 0 0 3 6 (6139022941609) true = box12112_21_gram307_right := by decide +kernel

private def box12112_21_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram307_left.bind (run row12112Orientation.signs 14 0x80969086863290718690829692869183867370639362863276326032))).map Grid.toRows)
private def box12112_21_gram308_run0 : Option (Grid 12) := box12112_21_gram308_run0Rows.map Grid.ofRows
private theorem box12112_21_gram308_run0_eq : (box12112_21_gram307_left.bind (run row12112Orientation.signs 14 0x80969086863290718690829692869183867370639362863276326032)) = box12112_21_gram308_run0 := by decide +kernel

private theorem box12112_21_gram308_run : box12112_21_gram307_left.bind (run row12112Orientation.signs 14 0x80969086863290718690829692869183867370639362863276326032) = box12112_21_gram308_run0 :=
  box12112_21_gram308_run0_eq

def box12112_21_gram308 : Tree 12 := .close 14 0x80969086863290718690829692869183867370639362863276326032
private theorem box12112_21_gram308_checked : box12112_21_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram307_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram308_run (by decide +kernel)

private def box12112_21_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram307_right.bind (run row12112Orientation.signs 18 0x631061986098819681638062869090869071869091838673706393629062763261326032))).map Grid.toRows)
private def box12112_21_gram309_run0 : Option (Grid 12) := box12112_21_gram309_run0Rows.map Grid.ofRows
private theorem box12112_21_gram309_run0_eq : (box12112_21_gram307_right.bind (run row12112Orientation.signs 18 0x631061986098819681638062869090869071869091838673706393629062763261326032)) = box12112_21_gram309_run0 := by decide +kernel

private theorem box12112_21_gram309_run : box12112_21_gram307_right.bind (run row12112Orientation.signs 18 0x631061986098819681638062869090869071869091838673706393629062763261326032) = box12112_21_gram309_run0 :=
  box12112_21_gram309_run0_eq

def box12112_21_gram309 : Tree 12 := .close 18 0x631061986098819681638062869090869071869091838673706393629062763261326032
private theorem box12112_21_gram309_checked : box12112_21_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram307_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram309_run (by decide +kernel)

def box12112_21_gram307 : Tree 12 := .split 19 0x9071703292717285752172839183718393629062815280528632813251326032503292712130 3 6 (6139022941609) box12112_21_gram308 box12112_21_gram309
private theorem box12112_21_gram307_checked : box12112_21_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram306_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram307_run box12112_21_gram307_left_eq box12112_21_gram307_right_eq box12112_21_gram308_checked box12112_21_gram309_checked

private def box12112_21_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram306_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram310_run0 : Option (Grid 12) := box12112_21_gram310_run0Rows.map Grid.ofRows
private theorem box12112_21_gram310_run0_eq : (box12112_21_gram306_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram310_run0 := by decide +kernel

private theorem box12112_21_gram310_run : box12112_21_gram306_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram310_run0 :=
  box12112_21_gram310_run0_eq

def box12112_21_gram310 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram310_checked : box12112_21_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram306_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram310_run (by decide +kernel)

def box12112_21_gram306 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram307 box12112_21_gram310
private theorem box12112_21_gram306_checked : box12112_21_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram305_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram306_run box12112_21_gram306_left_eq box12112_21_gram306_right_eq box12112_21_gram307_checked box12112_21_gram310_checked

private theorem box12112_21_gram311_run : box12112_21_gram305_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram305_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram305_right

private def box12112_21_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram305_right 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram311_left : Option (Grid 12) := box12112_21_gram311_leftRows.map Grid.ofRows
private theorem box12112_21_gram311_left_eq : splitChild? row12112Orientation.signs box12112_21_gram305_right 0 0 2 3 (64579533259247) false = box12112_21_gram311_left := by decide +kernel

private def box12112_21_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram305_right 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram311_right : Option (Grid 12) := box12112_21_gram311_rightRows.map Grid.ofRows
private theorem box12112_21_gram311_right_eq : splitChild? row12112Orientation.signs box12112_21_gram305_right 0 0 2 3 (64579533259247) true = box12112_21_gram311_right := by decide +kernel

private def box12112_21_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram311_left.bind (run row12112Orientation.signs 12 0x7285927175217285b1627521728386526532513250322130))).map Grid.toRows)
private def box12112_21_gram312_run0 : Option (Grid 12) := box12112_21_gram312_run0Rows.map Grid.ofRows
private theorem box12112_21_gram312_run0_eq : (box12112_21_gram311_left.bind (run row12112Orientation.signs 12 0x7285927175217285b1627521728386526532513250322130)) = box12112_21_gram312_run0 := by decide +kernel

private theorem box12112_21_gram312_run : box12112_21_gram311_left.bind (run row12112Orientation.signs 12 0x7285927175217285b1627521728386526532513250322130) = box12112_21_gram312_run0 :=
  box12112_21_gram312_run0_eq

private def box12112_21_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram312_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram312_left : Option (Grid 12) := box12112_21_gram312_leftRows.map Grid.ofRows
private theorem box12112_21_gram312_left_eq : splitChild? row12112Orientation.signs box12112_21_gram312_run0 0 0 3 6 (6139022941609) false = box12112_21_gram312_left := by decide +kernel

private def box12112_21_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram312_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram312_right : Option (Grid 12) := box12112_21_gram312_rightRows.map Grid.ofRows
private theorem box12112_21_gram312_right_eq : splitChild? row12112Orientation.signs box12112_21_gram312_run0 0 0 3 6 (6139022941609) true = box12112_21_gram312_right := by decide +kernel

private def box12112_21_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram312_left.bind (run row12112Orientation.signs 4 0xb263936290626032))).map Grid.toRows)
private def box12112_21_gram313_run0 : Option (Grid 12) := box12112_21_gram313_run0Rows.map Grid.ofRows
private theorem box12112_21_gram313_run0_eq : (box12112_21_gram312_left.bind (run row12112Orientation.signs 4 0xb263936290626032)) = box12112_21_gram313_run0 := by decide +kernel

private theorem box12112_21_gram313_run : box12112_21_gram312_left.bind (run row12112Orientation.signs 4 0xb263936290626032) = box12112_21_gram313_run0 :=
  box12112_21_gram313_run0_eq

private def box12112_21_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram313_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram313_left : Option (Grid 12) := box12112_21_gram313_leftRows.map Grid.ofRows
private theorem box12112_21_gram313_left_eq : splitChild? row12112Orientation.signs box12112_21_gram313_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram313_left := by decide +kernel

private def box12112_21_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram313_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram313_right : Option (Grid 12) := box12112_21_gram313_rightRows.map Grid.ofRows
private theorem box12112_21_gram313_right_eq : splitChild? row12112Orientation.signs box12112_21_gram313_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram313_right := by decide +kernel

private def box12112_21_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram313_left.bind (run row12112Orientation.signs 11 0x90717063713272857521768372839183805286328132))).map Grid.toRows)
private def box12112_21_gram314_run0 : Option (Grid 12) := box12112_21_gram314_run0Rows.map Grid.ofRows
private theorem box12112_21_gram314_run0_eq : (box12112_21_gram313_left.bind (run row12112Orientation.signs 11 0x90717063713272857521768372839183805286328132)) = box12112_21_gram314_run0 := by decide +kernel

private theorem box12112_21_gram314_run : box12112_21_gram313_left.bind (run row12112Orientation.signs 11 0x90717063713272857521768372839183805286328132) = box12112_21_gram314_run0 :=
  box12112_21_gram314_run0_eq

private def box12112_21_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram314_run0 0 0 2 3 (57974711414766) false).map Grid.toRows)
private def box12112_21_gram314_left : Option (Grid 12) := box12112_21_gram314_leftRows.map Grid.ofRows
private theorem box12112_21_gram314_left_eq : splitChild? row12112Orientation.signs box12112_21_gram314_run0 0 0 2 3 (57974711414766) false = box12112_21_gram314_left := by decide +kernel

private def box12112_21_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram314_run0 0 0 2 3 (57974711414766) true).map Grid.toRows)
private def box12112_21_gram314_right : Option (Grid 12) := box12112_21_gram314_rightRows.map Grid.ofRows
private theorem box12112_21_gram314_right_eq : splitChild? row12112Orientation.signs box12112_21_gram314_run0 0 0 2 3 (57974711414766) true = box12112_21_gram314_right := by decide +kernel

private def box12112_21_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram314_left.bind (run row12112Orientation.signs 20 0xb372b362b271b1a5b563b263b372653271325132b276a19476837283918353829362863286902130))).map Grid.toRows)
private def box12112_21_gram315_run0 : Option (Grid 12) := box12112_21_gram315_run0Rows.map Grid.ofRows
private theorem box12112_21_gram315_run0_eq : (box12112_21_gram314_left.bind (run row12112Orientation.signs 20 0xb372b362b271b1a5b563b263b372653271325132b276a19476837283918353829362863286902130)) = box12112_21_gram315_run0 := by decide +kernel

private theorem box12112_21_gram315_run : box12112_21_gram314_left.bind (run row12112Orientation.signs 20 0xb372b362b271b1a5b563b263b372653271325132b276a19476837283918353829362863286902130) = box12112_21_gram315_run0 :=
  box12112_21_gram315_run0_eq

def box12112_21_gram315 : Tree 12 := .close 20 0xb372b362b271b1a5b563b263b372653271325132b276a19476837283918353829362863286902130
private theorem box12112_21_gram315_checked : box12112_21_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram314_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram315_run (by decide +kernel)

private def box12112_21_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram314_right.bind (run row12112Orientation.signs 12 0x619881969183816386929271928686328132613286902130))).map Grid.toRows)
private def box12112_21_gram316_run0 : Option (Grid 12) := box12112_21_gram316_run0Rows.map Grid.ofRows
private theorem box12112_21_gram316_run0_eq : (box12112_21_gram314_right.bind (run row12112Orientation.signs 12 0x619881969183816386929271928686328132613286902130)) = box12112_21_gram316_run0 := by decide +kernel

private theorem box12112_21_gram316_run : box12112_21_gram314_right.bind (run row12112Orientation.signs 12 0x619881969183816386929271928686328132613286902130) = box12112_21_gram316_run0 :=
  box12112_21_gram316_run0_eq

def box12112_21_gram316 : Tree 12 := .close 12 0x619881969183816386929271928686328132613286902130
private theorem box12112_21_gram316_checked : box12112_21_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram314_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram316_run (by decide +kernel)

def box12112_21_gram314 : Tree 12 := .split 11 0x90717063713272857521768372839183805286328132 2 3 (57974711414766) box12112_21_gram315 box12112_21_gram316
private theorem box12112_21_gram314_checked : box12112_21_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram313_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram314_run box12112_21_gram314_left_eq box12112_21_gram314_right_eq box12112_21_gram315_checked box12112_21_gram316_checked

private def box12112_21_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram313_right.bind (run row12112Orientation.signs 27 0x825151baa152b132a2b1b1a5b563b372b263b372b172b263b3728132b2638163b3728632653271325132a19472839183538286528132))).map Grid.toRows)
private def box12112_21_gram317_run0 : Option (Grid 12) := box12112_21_gram317_run0Rows.map Grid.ofRows
private theorem box12112_21_gram317_run0_eq : (box12112_21_gram313_right.bind (run row12112Orientation.signs 27 0x825151baa152b132a2b1b1a5b563b372b263b372b172b263b3728132b2638163b3728632653271325132a19472839183538286528132)) = box12112_21_gram317_run0 := by decide +kernel

private theorem box12112_21_gram317_run : box12112_21_gram313_right.bind (run row12112Orientation.signs 27 0x825151baa152b132a2b1b1a5b563b372b263b372b172b263b3728132b2638163b3728632653271325132a19472839183538286528132) = box12112_21_gram317_run0 :=
  box12112_21_gram317_run0_eq

def box12112_21_gram317 : Tree 12 := .close 27 0x825151baa152b132a2b1b1a5b563b372b263b372b172b263b3728132b2638163b3728632653271325132a19472839183538286528132
private theorem box12112_21_gram317_checked : box12112_21_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram317_run (by decide +kernel)

def box12112_21_gram313 : Tree 12 := .split 4 0xb263936290626032 2 8 (-127832457398718) box12112_21_gram314 box12112_21_gram317
private theorem box12112_21_gram313_checked : box12112_21_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram313_run box12112_21_gram313_left_eq box12112_21_gram313_right_eq box12112_21_gram314_checked box12112_21_gram317_checked

private def box12112_21_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram312_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_21_gram318_run0 : Option (Grid 12) := box12112_21_gram318_run0Rows.map Grid.ofRows
private theorem box12112_21_gram318_run0_eq : (box12112_21_gram312_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_21_gram318_run0 := by decide +kernel

private theorem box12112_21_gram318_run : box12112_21_gram312_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_21_gram318_run0 :=
  box12112_21_gram318_run0_eq

private def box12112_21_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram318_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram318_left : Option (Grid 12) := box12112_21_gram318_leftRows.map Grid.ofRows
private theorem box12112_21_gram318_left_eq : splitChild? row12112Orientation.signs box12112_21_gram318_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram318_left := by decide +kernel

private def box12112_21_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram318_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram318_right : Option (Grid 12) := box12112_21_gram318_rightRows.map Grid.ofRows
private theorem box12112_21_gram318_right_eq : splitChild? row12112Orientation.signs box12112_21_gram318_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram318_right := by decide +kernel

private def box12112_21_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram318_left.bind (run row12112Orientation.signs 31 0x7285b263b372713275217285b263b372b263b372713275217285b263b372b263b372713275217285b263b372713275217285753271327285752172857283))).map Grid.toRows)
private def box12112_21_gram319_run0 : Option (Grid 12) := box12112_21_gram319_run0Rows.map Grid.ofRows
private theorem box12112_21_gram319_run0_eq : (box12112_21_gram318_left.bind (run row12112Orientation.signs 31 0x7285b263b372713275217285b263b372b263b372713275217285b263b372b263b372713275217285b263b372713275217285753271327285752172857283)) = box12112_21_gram319_run0 := by decide +kernel

private theorem box12112_21_gram319_run : box12112_21_gram318_left.bind (run row12112Orientation.signs 31 0x7285b263b372713275217285b263b372b263b372713275217285b263b372b263b372713275217285b263b372713275217285753271327285752172857283) = box12112_21_gram319_run0 :=
  box12112_21_gram319_run0_eq

private def box12112_21_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram319_run0 0 0 2 3 (57974711414766) false).map Grid.toRows)
private def box12112_21_gram319_left : Option (Grid 12) := box12112_21_gram319_leftRows.map Grid.ofRows
private theorem box12112_21_gram319_left_eq : splitChild? row12112Orientation.signs box12112_21_gram319_run0 0 0 2 3 (57974711414766) false = box12112_21_gram319_left := by decide +kernel

private def box12112_21_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram319_run0 0 0 2 3 (57974711414766) true).map Grid.toRows)
private def box12112_21_gram319_right : Option (Grid 12) := box12112_21_gram319_rightRows.map Grid.ofRows
private theorem box12112_21_gram319_right_eq : splitChild? row12112Orientation.signs box12112_21_gram319_run0 0 0 2 3 (57974711414766) true = box12112_21_gram319_right := by decide +kernel

private def box12112_21_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram319_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130))).map Grid.toRows)
private def box12112_21_gram320_run0 : Option (Grid 12) := box12112_21_gram320_run0Rows.map Grid.ofRows
private theorem box12112_21_gram320_run0_eq : (box12112_21_gram319_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130)) = box12112_21_gram320_run0 := by decide +kernel

private theorem box12112_21_gram320_run : box12112_21_gram319_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130) = box12112_21_gram320_run0 :=
  box12112_21_gram320_run0_eq

def box12112_21_gram320 : Tree 12 := .close 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130
private theorem box12112_21_gram320_checked : box12112_21_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram319_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram320_run (by decide +kernel)

private def box12112_21_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram319_right.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563a982b372b172a1527132a2b19271a251b321b1a57285a194728391837183b563b263b372936281526532b13281325132927175212130))).map Grid.toRows)
private def box12112_21_gram321_run0 : Option (Grid 12) := box12112_21_gram321_run0Rows.map Grid.ofRows
private theorem box12112_21_gram321_run0_eq : (box12112_21_gram319_right.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563a982b372b172a1527132a2b19271a251b321b1a57285a194728391837183b563b263b372936281526532b13281325132927175212130)) = box12112_21_gram321_run0 := by decide +kernel

private theorem box12112_21_gram321_run : box12112_21_gram319_right.bind (run row12112Orientation.signs 31 0x51bab1a5a194b563a982b372b172a1527132a2b19271a251b321b1a57285a194728391837183b563b263b372936281526532b13281325132927175212130) = box12112_21_gram321_run0 :=
  box12112_21_gram321_run0_eq

def box12112_21_gram321 : Tree 12 := .close 31 0x51bab1a5a194b563a982b372b172a1527132a2b19271a251b321b1a57285a194728391837183b563b263b372936281526532b13281325132927175212130
private theorem box12112_21_gram321_checked : box12112_21_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram321_run (by decide +kernel)

def box12112_21_gram319 : Tree 12 := .split 31 0x7285b263b372713275217285b263b372b263b372713275217285b263b372b263b372713275217285b263b372713275217285753271327285752172857283 2 3 (57974711414766) box12112_21_gram320 box12112_21_gram321
private theorem box12112_21_gram319_checked : box12112_21_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram318_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram319_run box12112_21_gram319_left_eq box12112_21_gram319_right_eq box12112_21_gram320_checked box12112_21_gram321_checked

private def box12112_21_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram318_right.bind (run row12112Orientation.signs 28 0x825151bab1a5a19491839362a152b132a2b19271b1a5a1949183b563b372b1729362b263b3728132b263b372815265327132513272835382))).map Grid.toRows)
private def box12112_21_gram322_run0 : Option (Grid 12) := box12112_21_gram322_run0Rows.map Grid.ofRows
private theorem box12112_21_gram322_run0_eq : (box12112_21_gram318_right.bind (run row12112Orientation.signs 28 0x825151bab1a5a19491839362a152b132a2b19271b1a5a1949183b563b372b1729362b263b3728132b263b372815265327132513272835382)) = box12112_21_gram322_run0 := by decide +kernel

private theorem box12112_21_gram322_run : box12112_21_gram318_right.bind (run row12112Orientation.signs 28 0x825151bab1a5a19491839362a152b132a2b19271b1a5a1949183b563b372b1729362b263b3728132b263b372815265327132513272835382) = box12112_21_gram322_run0 :=
  box12112_21_gram322_run0_eq

def box12112_21_gram322 : Tree 12 := .close 28 0x825151bab1a5a19491839362a152b132a2b19271b1a5a1949183b563b372b1729362b263b3728132b263b372815265327132513272835382
private theorem box12112_21_gram322_checked : box12112_21_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram322_run (by decide +kernel)

def box12112_21_gram318 : Tree 12 := .split 1 0xb263 2 8 (-127832457398718) box12112_21_gram319 box12112_21_gram322
private theorem box12112_21_gram318_checked : box12112_21_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram318_run box12112_21_gram318_left_eq box12112_21_gram318_right_eq box12112_21_gram319_checked box12112_21_gram322_checked

def box12112_21_gram312 : Tree 12 := .split 12 0x7285927175217285b1627521728386526532513250322130 3 6 (6139022941609) box12112_21_gram313 box12112_21_gram318
private theorem box12112_21_gram312_checked : box12112_21_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram312_run box12112_21_gram312_left_eq box12112_21_gram312_right_eq box12112_21_gram313_checked box12112_21_gram318_checked

private def box12112_21_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram311_right.bind (run row12112Orientation.signs 7 0x7285927175217283813251322130))).map Grid.toRows)
private def box12112_21_gram323_run0 : Option (Grid 12) := box12112_21_gram323_run0Rows.map Grid.ofRows
private theorem box12112_21_gram323_run0_eq : (box12112_21_gram311_right.bind (run row12112Orientation.signs 7 0x7285927175217283813251322130)) = box12112_21_gram323_run0 := by decide +kernel

private theorem box12112_21_gram323_run : box12112_21_gram311_right.bind (run row12112Orientation.signs 7 0x7285927175217283813251322130) = box12112_21_gram323_run0 :=
  box12112_21_gram323_run0_eq

private def box12112_21_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram323_run0 0 0 3 6 (6139022941609) false).map Grid.toRows)
private def box12112_21_gram323_left : Option (Grid 12) := box12112_21_gram323_leftRows.map Grid.ofRows
private theorem box12112_21_gram323_left_eq : splitChild? row12112Orientation.signs box12112_21_gram323_run0 0 0 3 6 (6139022941609) false = box12112_21_gram323_left := by decide +kernel

private def box12112_21_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram323_run0 0 0 3 6 (6139022941609) true).map Grid.toRows)
private def box12112_21_gram323_right : Option (Grid 12) := box12112_21_gram323_rightRows.map Grid.ofRows
private theorem box12112_21_gram323_right_eq : splitChild? row12112Orientation.signs box12112_21_gram323_run0 0 0 3 6 (6139022941609) true = box12112_21_gram323_right := by decide +kernel

private def box12112_21_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram323_left.bind (run row12112Orientation.signs 11 0x90717063927176839183867393629062863261326032))).map Grid.toRows)
private def box12112_21_gram324_run0 : Option (Grid 12) := box12112_21_gram324_run0Rows.map Grid.ofRows
private theorem box12112_21_gram324_run0_eq : (box12112_21_gram323_left.bind (run row12112Orientation.signs 11 0x90717063927176839183867393629062863261326032)) = box12112_21_gram324_run0 := by decide +kernel

private theorem box12112_21_gram324_run : box12112_21_gram323_left.bind (run row12112Orientation.signs 11 0x90717063927176839183867393629062863261326032) = box12112_21_gram324_run0 :=
  box12112_21_gram324_run0_eq

private def box12112_21_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram324_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram324_left : Option (Grid 12) := box12112_21_gram324_leftRows.map Grid.ofRows
private theorem box12112_21_gram324_left_eq : splitChild? row12112Orientation.signs box12112_21_gram324_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram324_left := by decide +kernel

private def box12112_21_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram324_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram324_right : Option (Grid 12) := box12112_21_gram324_rightRows.map Grid.ofRows
private theorem box12112_21_gram324_right_eq : splitChild? row12112Orientation.signs box12112_21_gram324_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram324_right := by decide +kernel

private def box12112_21_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram324_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_21_gram325_run0 : Option (Grid 12) := box12112_21_gram325_run0Rows.map Grid.ofRows
private theorem box12112_21_gram325_run0_eq : (box12112_21_gram324_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_21_gram325_run0 := by decide +kernel

private theorem box12112_21_gram325_run : box12112_21_gram324_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_21_gram325_run0 :=
  box12112_21_gram325_run0_eq

def box12112_21_gram325 : Tree 12 := .close 3 0x829692868632
private theorem box12112_21_gram325_checked : box12112_21_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram325_run (by decide +kernel)

private def box12112_21_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram324_right.bind (run row12112Orientation.signs 24 0x916464916481648061989183816380639362849186909286918393629062927186909286718381638063869086528132))).map Grid.toRows)
private def box12112_21_gram326_run0 : Option (Grid 12) := box12112_21_gram326_run0Rows.map Grid.ofRows
private theorem box12112_21_gram326_run0_eq : (box12112_21_gram324_right.bind (run row12112Orientation.signs 24 0x916464916481648061989183816380639362849186909286918393629062927186909286718381638063869086528132)) = box12112_21_gram326_run0 := by decide +kernel

private theorem box12112_21_gram326_run : box12112_21_gram324_right.bind (run row12112Orientation.signs 24 0x916464916481648061989183816380639362849186909286918393629062927186909286718381638063869086528132) = box12112_21_gram326_run0 :=
  box12112_21_gram326_run0_eq

def box12112_21_gram326 : Tree 12 := .close 24 0x916464916481648061989183816380639362849186909286918393629062927186909286718381638063869086528132
private theorem box12112_21_gram326_checked : box12112_21_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram324_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram326_run (by decide +kernel)

def box12112_21_gram324 : Tree 12 := .split 11 0x90717063927176839183867393629062863261326032 2 8 (-127832457398718) box12112_21_gram325 box12112_21_gram326
private theorem box12112_21_gram324_checked : box12112_21_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram324_run box12112_21_gram324_left_eq box12112_21_gram324_right_eq box12112_21_gram325_checked box12112_21_gram326_checked

private def box12112_21_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram323_right.bind (run row12112Orientation.signs 5 0x86739062763261326032))).map Grid.toRows)
private def box12112_21_gram327_run0 : Option (Grid 12) := box12112_21_gram327_run0Rows.map Grid.ofRows
private theorem box12112_21_gram327_run0_eq : (box12112_21_gram323_right.bind (run row12112Orientation.signs 5 0x86739062763261326032)) = box12112_21_gram327_run0 := by decide +kernel

private theorem box12112_21_gram327_run : box12112_21_gram323_right.bind (run row12112Orientation.signs 5 0x86739062763261326032) = box12112_21_gram327_run0 :=
  box12112_21_gram327_run0_eq

private def box12112_21_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram327_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram327_left : Option (Grid 12) := box12112_21_gram327_leftRows.map Grid.ofRows
private theorem box12112_21_gram327_left_eq : splitChild? row12112Orientation.signs box12112_21_gram327_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram327_left := by decide +kernel

private def box12112_21_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram327_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram327_right : Option (Grid 12) := box12112_21_gram327_rightRows.map Grid.ofRows
private theorem box12112_21_gram327_right_eq : splitChild? row12112Orientation.signs box12112_21_gram327_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram327_right := by decide +kernel

private def box12112_21_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram327_left.bind (run row12112Orientation.signs 16 0x8196819391838692936292719286728572839183718393628152863281327521))).map Grid.toRows)
private def box12112_21_gram328_run0 : Option (Grid 12) := box12112_21_gram328_run0Rows.map Grid.ofRows
private theorem box12112_21_gram328_run0_eq : (box12112_21_gram327_left.bind (run row12112Orientation.signs 16 0x8196819391838692936292719286728572839183718393628152863281327521)) = box12112_21_gram328_run0 := by decide +kernel

private theorem box12112_21_gram328_run : box12112_21_gram327_left.bind (run row12112Orientation.signs 16 0x8196819391838692936292719286728572839183718393628152863281327521) = box12112_21_gram328_run0 :=
  box12112_21_gram328_run0_eq

def box12112_21_gram328 : Tree 12 := .close 16 0x8196819391838692936292719286728572839183718393628152863281327521
private theorem box12112_21_gram328_checked : box12112_21_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram327_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram328_run (by decide +kernel)

private def box12112_21_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram327_right.bind (run row12112Orientation.signs 6 0x907191837183706393628152))).map Grid.toRows)
private def box12112_21_gram329_run0 : Option (Grid 12) := box12112_21_gram329_run0Rows.map Grid.ofRows
private theorem box12112_21_gram329_run0_eq : (box12112_21_gram327_right.bind (run row12112Orientation.signs 6 0x907191837183706393628152)) = box12112_21_gram329_run0 := by decide +kernel

private theorem box12112_21_gram329_run : box12112_21_gram327_right.bind (run row12112Orientation.signs 6 0x907191837183706393628152) = box12112_21_gram329_run0 :=
  box12112_21_gram329_run0_eq

private def box12112_21_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram329_run0 0 0 2 3 (71184355103728) false).map Grid.toRows)
private def box12112_21_gram329_left : Option (Grid 12) := box12112_21_gram329_leftRows.map Grid.ofRows
private theorem box12112_21_gram329_left_eq : splitChild? row12112Orientation.signs box12112_21_gram329_run0 0 0 2 3 (71184355103728) false = box12112_21_gram329_left := by decide +kernel

private def box12112_21_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram329_run0 0 0 2 3 (71184355103728) true).map Grid.toRows)
private def box12112_21_gram329_right : Option (Grid 12) := box12112_21_gram329_rightRows.map Grid.ofRows
private theorem box12112_21_gram329_right_eq : splitChild? row12112Orientation.signs box12112_21_gram329_run0 0 0 2 3 (71184355103728) true = box12112_21_gram329_right := by decide +kernel

private def box12112_21_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram329_left.bind (run row12112Orientation.signs 19 0x9164649164816480918393628132849192869183816380639362863281326132927186902130))).map Grid.toRows)
private def box12112_21_gram330_run0 : Option (Grid 12) := box12112_21_gram330_run0Rows.map Grid.ofRows
private theorem box12112_21_gram330_run0_eq : (box12112_21_gram329_left.bind (run row12112Orientation.signs 19 0x9164649164816480918393628132849192869183816380639362863281326132927186902130)) = box12112_21_gram330_run0 := by decide +kernel

private theorem box12112_21_gram330_run : box12112_21_gram329_left.bind (run row12112Orientation.signs 19 0x9164649164816480918393628132849192869183816380639362863281326132927186902130) = box12112_21_gram330_run0 :=
  box12112_21_gram330_run0_eq

def box12112_21_gram330 : Tree 12 := .close 19 0x9164649164816480918393628132849192869183816380639362863281326132927186902130
private theorem box12112_21_gram330_checked : box12112_21_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram330_run (by decide +kernel)

private def box12112_21_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram329_right.bind (run row12112Orientation.signs 15 0x819681938692917293629271928672857283718386328132613286902130))).map Grid.toRows)
private def box12112_21_gram331_run0 : Option (Grid 12) := box12112_21_gram331_run0Rows.map Grid.ofRows
private theorem box12112_21_gram331_run0_eq : (box12112_21_gram329_right.bind (run row12112Orientation.signs 15 0x819681938692917293629271928672857283718386328132613286902130)) = box12112_21_gram331_run0 := by decide +kernel

private theorem box12112_21_gram331_run : box12112_21_gram329_right.bind (run row12112Orientation.signs 15 0x819681938692917293629271928672857283718386328132613286902130) = box12112_21_gram331_run0 :=
  box12112_21_gram331_run0_eq

def box12112_21_gram331 : Tree 12 := .close 15 0x819681938692917293629271928672857283718386328132613286902130
private theorem box12112_21_gram331_checked : box12112_21_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram331_run (by decide +kernel)

def box12112_21_gram329 : Tree 12 := .split 6 0x907191837183706393628152 2 3 (71184355103728) box12112_21_gram330 box12112_21_gram331
private theorem box12112_21_gram329_checked : box12112_21_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram329_run box12112_21_gram329_left_eq box12112_21_gram329_right_eq box12112_21_gram330_checked box12112_21_gram331_checked

def box12112_21_gram327 : Tree 12 := .split 5 0x86739062763261326032 2 8 (-127832457398718) box12112_21_gram328 box12112_21_gram329
private theorem box12112_21_gram327_checked : box12112_21_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram327_run box12112_21_gram327_left_eq box12112_21_gram327_right_eq box12112_21_gram328_checked box12112_21_gram329_checked

def box12112_21_gram323 : Tree 12 := .split 7 0x7285927175217283813251322130 3 6 (6139022941609) box12112_21_gram324 box12112_21_gram327
private theorem box12112_21_gram323_checked : box12112_21_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram323_run box12112_21_gram323_left_eq box12112_21_gram323_right_eq box12112_21_gram324_checked box12112_21_gram327_checked

def box12112_21_gram311 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram312 box12112_21_gram323
private theorem box12112_21_gram311_checked : box12112_21_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram305_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram311_run box12112_21_gram311_left_eq box12112_21_gram311_right_eq box12112_21_gram312_checked box12112_21_gram323_checked

def box12112_21_gram305 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-139263774643869) box12112_21_gram306 box12112_21_gram311
private theorem box12112_21_gram305_checked : box12112_21_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram287_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram305_run box12112_21_gram305_left_eq box12112_21_gram305_right_eq box12112_21_gram306_checked box12112_21_gram311_checked

def box12112_21_gram287 : Tree 12 := .split 2 0x72832130 3 6 (-5726427362695) box12112_21_gram288 box12112_21_gram305
theorem box12112_21_gram287_checked : box12112_21_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram215_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram287_run box12112_21_gram287_left_eq box12112_21_gram287_right_eq box12112_21_gram288_checked box12112_21_gram305_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
