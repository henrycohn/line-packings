module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box07.Bounds

/-! # Gram checks for row 29424 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_7_gram27_run : box29424_7_gram13_right.bind (run row29424Orientation.signs 0 0x0) = box29424_7_gram13_right :=
  run_from_zero row29424Orientation.signs 0 box29424_7_gram13_right

private def box29424_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram13_right 0 0 2 4 (-138689645219684) false).map Grid.toRows)
private def box29424_7_gram27_left : Option (Grid 12) := box29424_7_gram27_leftRows.map Grid.ofRows
private theorem box29424_7_gram27_left_eq : splitChild? row29424Orientation.signs box29424_7_gram13_right 0 0 2 4 (-138689645219684) false = box29424_7_gram27_left := by decide +kernel

private def box29424_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram13_right 0 0 2 4 (-138689645219684) true).map Grid.toRows)
private def box29424_7_gram27_right : Option (Grid 12) := box29424_7_gram27_rightRows.map Grid.ofRows
private theorem box29424_7_gram27_right_eq : splitChild? row29424Orientation.signs box29424_7_gram13_right 0 0 2 4 (-138689645219684) true = box29424_7_gram27_right := by decide +kernel

private def box29424_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram27_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_7_gram28_run0 : Option (Grid 12) := box29424_7_gram28_run0Rows.map Grid.ofRows
private theorem box29424_7_gram28_run0_eq : (box29424_7_gram27_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_7_gram28_run0 := by decide +kernel

private theorem box29424_7_gram28_run : box29424_7_gram27_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_7_gram28_run0 :=
  box29424_7_gram28_run0_eq

def box29424_7_gram28 : Tree 12 := .close 1 0x4120
private theorem box29424_7_gram28_checked : box29424_7_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram28_run (by decide +kernel)

private def box29424_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram27_right.bind (run row29424Orientation.signs 5 0x92616021617421747642))).map Grid.toRows)
private def box29424_7_gram29_run0 : Option (Grid 12) := box29424_7_gram29_run0Rows.map Grid.ofRows
private theorem box29424_7_gram29_run0_eq : (box29424_7_gram27_right.bind (run row29424Orientation.signs 5 0x92616021617421747642)) = box29424_7_gram29_run0 := by decide +kernel

private theorem box29424_7_gram29_run : box29424_7_gram27_right.bind (run row29424Orientation.signs 5 0x92616021617421747642) = box29424_7_gram29_run0 :=
  box29424_7_gram29_run0_eq

private def box29424_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram29_run0 0 0 0 8 (185372466801910) false).map Grid.toRows)
private def box29424_7_gram29_left : Option (Grid 12) := box29424_7_gram29_leftRows.map Grid.ofRows
private theorem box29424_7_gram29_left_eq : splitChild? row29424Orientation.signs box29424_7_gram29_run0 0 0 0 8 (185372466801910) false = box29424_7_gram29_left := by decide +kernel

private def box29424_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram29_run0 0 0 0 8 (185372466801910) true).map Grid.toRows)
private def box29424_7_gram29_right : Option (Grid 12) := box29424_7_gram29_rightRows.map Grid.ofRows
private theorem box29424_7_gram29_right_eq : splitChild? row29424Orientation.signs box29424_7_gram29_run0 0 0 0 8 (185372466801910) true = box29424_7_gram29_right := by decide +kernel

private def box29424_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram29_left.bind (run row29424Orientation.signs 32 0x61747082928187402174708284728740814071407082847287407082847287408130708284728341874081407082847287407082847287408472876084208120))).map Grid.toRows)
private def box29424_7_gram30_run0 : Option (Grid 12) := box29424_7_gram30_run0Rows.map Grid.ofRows
private theorem box29424_7_gram30_run0_eq : (box29424_7_gram29_left.bind (run row29424Orientation.signs 32 0x61747082928187402174708284728740814071407082847287407082847287408130708284728341874081407082847287407082847287408472876084208120)) = box29424_7_gram30_run0 := by decide +kernel

private theorem box29424_7_gram30_run : box29424_7_gram29_left.bind (run row29424Orientation.signs 32 0x61747082928187402174708284728740814071407082847287407082847287408130708284728341874081407082847287407082847287408472876084208120) = box29424_7_gram30_run0 :=
  box29424_7_gram30_run0_eq

private def box29424_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram30_run0 0 0 2 4 (-120452862270702) false).map Grid.toRows)
private def box29424_7_gram30_left : Option (Grid 12) := box29424_7_gram30_leftRows.map Grid.ofRows
private theorem box29424_7_gram30_left_eq : splitChild? row29424Orientation.signs box29424_7_gram30_run0 0 0 2 4 (-120452862270702) false = box29424_7_gram30_left := by decide +kernel

private def box29424_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram30_run0 0 0 2 4 (-120452862270702) true).map Grid.toRows)
private def box29424_7_gram30_right : Option (Grid 12) := box29424_7_gram30_rightRows.map Grid.ofRows
private theorem box29424_7_gram30_right_eq : splitChild? row29424Orientation.signs box29424_7_gram30_run0 0 0 2 4 (-120452862270702) true = box29424_7_gram30_right := by decide +kernel

private def box29424_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram30_left.bind (run row29424Orientation.signs 19 0x217491329281632181407140b1656584617421747082a6728672847271628742764232408420))).map Grid.toRows)
private def box29424_7_gram31_run0 : Option (Grid 12) := box29424_7_gram31_run0Rows.map Grid.ofRows
private theorem box29424_7_gram31_run0_eq : (box29424_7_gram30_left.bind (run row29424Orientation.signs 19 0x217491329281632181407140b1656584617421747082a6728672847271628742764232408420)) = box29424_7_gram31_run0 := by decide +kernel

private theorem box29424_7_gram31_run : box29424_7_gram30_left.bind (run row29424Orientation.signs 19 0x217491329281632181407140b1656584617421747082a6728672847271628742764232408420) = box29424_7_gram31_run0 :=
  box29424_7_gram31_run0_eq

private def box29424_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram31_run0 0 0 0 8 (174687015005877) false).map Grid.toRows)
private def box29424_7_gram31_left : Option (Grid 12) := box29424_7_gram31_leftRows.map Grid.ofRows
private theorem box29424_7_gram31_left_eq : splitChild? row29424Orientation.signs box29424_7_gram31_run0 0 0 0 8 (174687015005877) false = box29424_7_gram31_left := by decide +kernel

private def box29424_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram31_run0 0 0 0 8 (174687015005877) true).map Grid.toRows)
private def box29424_7_gram31_right : Option (Grid 12) := box29424_7_gram31_rightRows.map Grid.ofRows
private theorem box29424_7_gram31_right_eq : splitChild? row29424Orientation.signs box29424_7_gram31_run0 0 0 0 8 (174687015005877) true = box29424_7_gram31_right := by decide +kernel

private def box29424_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram31_left.bind (run row29424Orientation.signs 32 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684617421749043a9829782a682a0729732913265b1968194819281a471734194217140a287b196a186a68497827082867287429132968192813280834081408420))).map Grid.toRows)
private def box29424_7_gram32_run0 : Option (Grid 12) := box29424_7_gram32_run0Rows.map Grid.ofRows
private theorem box29424_7_gram32_run0_eq : (box29424_7_gram31_left.bind (run row29424Orientation.signs 32 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684617421749043a9829782a682a0729732913265b1968194819281a471734194217140a287b196a186a68497827082867287429132968192813280834081408420)) = box29424_7_gram32_run0 := by decide +kernel

private def box29424_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram32_run0.bind (run row29424Orientation.signs 29 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684))).map Grid.toRows)
private def box29424_7_gram32_run32 : Option (Grid 12) := box29424_7_gram32_run32Rows.map Grid.ofRows
private theorem box29424_7_gram32_run32_eq : (box29424_7_gram32_run0.bind (run row29424Orientation.signs 29 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684)) = box29424_7_gram32_run32 := by decide +kernel

private theorem box29424_7_gram32_run : box29424_7_gram31_left.bind (run row29424Orientation.signs 61 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684617421749043a9829782a682a0729732913265b1968194819281a471734194217140a287b196a186a68497827082867287429132968192813280834081408420) = box29424_7_gram32_run32 :=
  run_from_eq row29424Orientation.signs 32 29 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684617421749043a9829782a682a0729732913265b1968194819281a471734194217140a287b196a186a68497827082867287429132968192813280834081408420 box29424_7_gram32_run0_eq (box29424_7_gram32_run32_eq)

def box29424_7_gram32 : Tree 12 := .close 61 0xba81ba61b861ba51a651a670a198b196a1b5b1a5ba84a084617460747162913265b1b89196819281b861a970a470a098b496b196a186b165a684617421749043a9829782a682a0729732913265b1968194819281a471734194217140a287b196a186a68497827082867287429132968192813280834081408420
private theorem box29424_7_gram32_checked : box29424_7_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram32_run (by decide +kernel)

private def box29424_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram31_right.bind (run row29424Orientation.signs 16 0xb396b16565b1a471b196a186a684978291329681928196219132928181408420))).map Grid.toRows)
private def box29424_7_gram33_run0 : Option (Grid 12) := box29424_7_gram33_run0Rows.map Grid.ofRows
private theorem box29424_7_gram33_run0_eq : (box29424_7_gram31_right.bind (run row29424Orientation.signs 16 0xb396b16565b1a471b196a186a684978291329681928196219132928181408420)) = box29424_7_gram33_run0 := by decide +kernel

private theorem box29424_7_gram33_run : box29424_7_gram31_right.bind (run row29424Orientation.signs 16 0xb396b16565b1a471b196a186a684978291329681928196219132928181408420) = box29424_7_gram33_run0 :=
  box29424_7_gram33_run0_eq

private def box29424_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram33_run0 0 0 2 4 (-129571253745193) false).map Grid.toRows)
private def box29424_7_gram33_left : Option (Grid 12) := box29424_7_gram33_leftRows.map Grid.ofRows
private theorem box29424_7_gram33_left_eq : splitChild? row29424Orientation.signs box29424_7_gram33_run0 0 0 2 4 (-129571253745193) false = box29424_7_gram33_left := by decide +kernel

private def box29424_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram33_run0 0 0 2 4 (-129571253745193) true).map Grid.toRows)
private def box29424_7_gram33_right : Option (Grid 12) := box29424_7_gram33_rightRows.map Grid.ofRows
private theorem box29424_7_gram33_right_eq : splitChild? row29424Orientation.signs box29424_7_gram33_run0 0 0 2 4 (-129571253745193) true = box29424_7_gram33_right := by decide +kernel

private def box29424_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram33_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba846174a192a982a4829132b89196819281b8613280834081407140a287b4866174217486728472716270628742764260429132b8919281b861324081408420))).map Grid.toRows)
private def box29424_7_gram34_run0 : Option (Grid 12) := box29424_7_gram34_run0Rows.map Grid.ofRows
private theorem box29424_7_gram34_run0_eq : (box29424_7_gram33_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba846174a192a982a4829132b89196819281b8613280834081407140a287b4866174217486728472716270628742764260429132b8919281b861324081408420)) = box29424_7_gram34_run0 := by decide +kernel

private def box29424_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram34_run0.bind (run row29424Orientation.signs 2 0x91b6b1a5))).map Grid.toRows)
private def box29424_7_gram34_run32 : Option (Grid 12) := box29424_7_gram34_run32Rows.map Grid.ofRows
private theorem box29424_7_gram34_run32_eq : (box29424_7_gram34_run0.bind (run row29424Orientation.signs 2 0x91b6b1a5)) = box29424_7_gram34_run32 := by decide +kernel

private theorem box29424_7_gram34_run : box29424_7_gram33_left.bind (run row29424Orientation.signs 34 0x91b6b1a5ba846174a192a982a4829132b89196819281b8613280834081407140a287b4866174217486728472716270628742764260429132b8919281b861324081408420) = box29424_7_gram34_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0x91b6b1a5ba846174a192a982a4829132b89196819281b8613280834081407140a287b4866174217486728472716270628742764260429132b8919281b861324081408420 box29424_7_gram34_run0_eq (box29424_7_gram34_run32_eq)

def box29424_7_gram34 : Tree 12 := .close 34 0x91b6b1a5ba846174a192a982a4829132b89196819281b8613280834081407140a287b4866174217486728472716270628742764260429132b8919281b861324081408420
private theorem box29424_7_gram34_checked : box29424_7_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram34_run (by decide +kernel)

private def box29424_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram33_right.bind (run row29424Orientation.signs 32 0xa651a670a198a098a08665b3b392a0829132903265b1b2919281a971a671b2616340324071408130a287a186a684a284a674617483929782908271627062874276426042973291329281324186216021814021408420))).map Grid.toRows)
private def box29424_7_gram35_run0 : Option (Grid 12) := box29424_7_gram35_run0Rows.map Grid.ofRows
private theorem box29424_7_gram35_run0_eq : (box29424_7_gram33_right.bind (run row29424Orientation.signs 32 0xa651a670a198a098a08665b3b392a0829132903265b1b2919281a971a671b2616340324071408130a287a186a684a284a674617483929782908271627062874276426042973291329281324186216021814021408420)) = box29424_7_gram35_run0 := by decide +kernel

private def box29424_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram35_run0.bind (run row29424Orientation.signs 11 0xa651a670a198a098a08665b3b392a0829132903265b1))).map Grid.toRows)
private def box29424_7_gram35_run32 : Option (Grid 12) := box29424_7_gram35_run32Rows.map Grid.ofRows
private theorem box29424_7_gram35_run32_eq : (box29424_7_gram35_run0.bind (run row29424Orientation.signs 11 0xa651a670a198a098a08665b3b392a0829132903265b1)) = box29424_7_gram35_run32 := by decide +kernel

private theorem box29424_7_gram35_run : box29424_7_gram33_right.bind (run row29424Orientation.signs 43 0xa651a670a198a098a08665b3b392a0829132903265b1b2919281a971a671b2616340324071408130a287a186a684a284a674617483929782908271627062874276426042973291329281324186216021814021408420) = box29424_7_gram35_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0xa651a670a198a098a08665b3b392a0829132903265b1b2919281a971a671b2616340324071408130a287a186a684a284a674617483929782908271627062874276426042973291329281324186216021814021408420 box29424_7_gram35_run0_eq (box29424_7_gram35_run32_eq)

def box29424_7_gram35 : Tree 12 := .close 43 0xa651a670a198a098a08665b3b392a0829132903265b1b2919281a971a671b2616340324071408130a287a186a684a284a674617483929782908271627062874276426042973291329281324186216021814021408420
private theorem box29424_7_gram35_checked : box29424_7_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram35_run (by decide +kernel)

def box29424_7_gram33 : Tree 12 := .split 16 0xb396b16565b1a471b196a186a684978291329681928196219132928181408420 2 4 (-129571253745193) box29424_7_gram34 box29424_7_gram35
private theorem box29424_7_gram33_checked : box29424_7_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram33_run box29424_7_gram33_left_eq box29424_7_gram33_right_eq box29424_7_gram34_checked box29424_7_gram35_checked

def box29424_7_gram31 : Tree 12 := .split 19 0x217491329281632181407140b1656584617421747082a6728672847271628742764232408420 0 8 (174687015005877) box29424_7_gram32 box29424_7_gram33
private theorem box29424_7_gram31_checked : box29424_7_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram31_run box29424_7_gram31_left_eq box29424_7_gram31_right_eq box29424_7_gram32_checked box29424_7_gram33_checked

private def box29424_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram30_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a0829082a672b76297329132a4719621862194216321602173403240714084308320a284617470627642604292819761324197319621602173408140714021408420))).map Grid.toRows)
private def box29424_7_gram36_run0 : Option (Grid 12) := box29424_7_gram36_run0Rows.map Grid.ofRows
private theorem box29424_7_gram36_run0_eq : (box29424_7_gram30_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a0829082a672b76297329132a4719621862194216321602173403240714084308320a284617470627642604292819761324197319621602173408140714021408420)) = box29424_7_gram36_run0 := by decide +kernel

private def box29424_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram36_run0.bind (run row29424Orientation.signs 26 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a082))).map Grid.toRows)
private def box29424_7_gram36_run32 : Option (Grid 12) := box29424_7_gram36_run32Rows.map Grid.ofRows
private theorem box29424_7_gram36_run32_eq : (box29424_7_gram36_run0.bind (run row29424Orientation.signs 26 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a082)) = box29424_7_gram36_run32 := by decide +kernel

private theorem box29424_7_gram36_run : box29424_7_gram30_right.bind (run row29424Orientation.signs 58 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a0829082a672b76297329132a4719621862194216321602173403240714084308320a284617470627642604292819761324197319621602173408140714021408420) = box29424_7_gram36_run32 :=
  run_from_eq row29424Orientation.signs 32 26 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a0829082a672b76297329132a4719621862194216321602173403240714084308320a284617470627642604292819761324197319621602173408140714021408420 box29424_7_gram36_run0_eq (box29424_7_gram36_run32_eq)

def box29424_7_gram36 : Tree 12 := .close 58 0x91b6b1a5ba73ba63b763b3929281b2619621a670a370a398a198a084a970a4708320a098b396a086b165a684658461749043a0829082a672b76297329132a4719621862194216321602173403240714084308320a284617470627642604292819761324197319621602173408140714021408420
private theorem box29424_7_gram36_checked : box29424_7_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram36_run (by decide +kernel)

def box29424_7_gram30 : Tree 12 := .split 32 0x61747082928187402174708284728740814071407082847287407082847287408130708284728341874081407082847287407082847287408472876084208120 2 4 (-120452862270702) box29424_7_gram31 box29424_7_gram36
private theorem box29424_7_gram30_checked : box29424_7_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram30_run box29424_7_gram30_left_eq box29424_7_gram30_right_eq box29424_7_gram31_checked box29424_7_gram36_checked

private def box29424_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram29_right.bind (run row29424Orientation.signs 7 0x9082928181408472873081308320))).map Grid.toRows)
private def box29424_7_gram37_run0 : Option (Grid 12) := box29424_7_gram37_run0Rows.map Grid.ofRows
private theorem box29424_7_gram37_run0_eq : (box29424_7_gram29_right.bind (run row29424Orientation.signs 7 0x9082928181408472873081308320)) = box29424_7_gram37_run0 := by decide +kernel

private theorem box29424_7_gram37_run : box29424_7_gram29_right.bind (run row29424Orientation.signs 7 0x9082928181408472873081308320) = box29424_7_gram37_run0 :=
  box29424_7_gram37_run0_eq

private def box29424_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram37_run0 0 0 2 4 (-120452862270702) false).map Grid.toRows)
private def box29424_7_gram37_left : Option (Grid 12) := box29424_7_gram37_leftRows.map Grid.ofRows
private theorem box29424_7_gram37_left_eq : splitChild? row29424Orientation.signs box29424_7_gram37_run0 0 0 2 4 (-120452862270702) false = box29424_7_gram37_left := by decide +kernel

private def box29424_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram37_run0 0 0 2 4 (-120452862270702) true).map Grid.toRows)
private def box29424_7_gram37_right : Option (Grid 12) := box29424_7_gram37_rightRows.map Grid.ofRows
private theorem box29424_7_gram37_right_eq : splitChild? row29424Orientation.signs box29424_7_gram37_run0 0 0 2 4 (-120452862270702) true = box29424_7_gram37_right := by decide +kernel

private def box29424_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram37_left.bind (run row29424Orientation.signs 17 0x97618341962181408130976484728372968194218760617421746074716276423240))).map Grid.toRows)
private def box29424_7_gram38_run0 : Option (Grid 12) := box29424_7_gram38_run0Rows.map Grid.ofRows
private theorem box29424_7_gram38_run0_eq : (box29424_7_gram37_left.bind (run row29424Orientation.signs 17 0x97618341962181408130976484728372968194218760617421746074716276423240)) = box29424_7_gram38_run0 := by decide +kernel

private theorem box29424_7_gram38_run : box29424_7_gram37_left.bind (run row29424Orientation.signs 17 0x97618341962181408130976484728372968194218760617421746074716276423240) = box29424_7_gram38_run0 :=
  box29424_7_gram38_run0_eq

private def box29424_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram38_run0 0 0 0 8 (196057918597943) false).map Grid.toRows)
private def box29424_7_gram38_left : Option (Grid 12) := box29424_7_gram38_leftRows.map Grid.ofRows
private theorem box29424_7_gram38_left_eq : splitChild? row29424Orientation.signs box29424_7_gram38_run0 0 0 0 8 (196057918597943) false = box29424_7_gram38_left := by decide +kernel

private def box29424_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram38_run0 0 0 0 8 (196057918597943) true).map Grid.toRows)
private def box29424_7_gram38_right : Option (Grid 12) := box29424_7_gram38_rightRows.map Grid.ofRows
private theorem box29424_7_gram38_right_eq : splitChild? row29424Orientation.signs box29424_7_gram38_run0 0 0 0 8 (196057918597943) true = box29424_7_gram38_right := by decide +kernel

private def box29424_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram38_left.bind (run row29424Orientation.signs 13 0x6174217486729132928187617140813070828672913292818761))).map Grid.toRows)
private def box29424_7_gram39_run0 : Option (Grid 12) := box29424_7_gram39_run0Rows.map Grid.ofRows
private theorem box29424_7_gram39_run0_eq : (box29424_7_gram38_left.bind (run row29424Orientation.signs 13 0x6174217486729132928187617140813070828672913292818761)) = box29424_7_gram39_run0 := by decide +kernel

private theorem box29424_7_gram39_run : box29424_7_gram38_left.bind (run row29424Orientation.signs 13 0x6174217486729132928187617140813070828672913292818761) = box29424_7_gram39_run0 :=
  box29424_7_gram39_run0_eq

private def box29424_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram39_run0 0 0 2 4 (-129571253745193) false).map Grid.toRows)
private def box29424_7_gram39_left : Option (Grid 12) := box29424_7_gram39_leftRows.map Grid.ofRows
private theorem box29424_7_gram39_left_eq : splitChild? row29424Orientation.signs box29424_7_gram39_run0 0 0 2 4 (-129571253745193) false = box29424_7_gram39_left := by decide +kernel

private def box29424_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram39_run0 0 0 2 4 (-129571253745193) true).map Grid.toRows)
private def box29424_7_gram39_right : Option (Grid 12) := box29424_7_gram39_rightRows.map Grid.ofRows
private theorem box29424_7_gram39_right_eq : splitChild? row29424Orientation.signs box29424_7_gram39_run0 0 0 2 4 (-129571253745193) true = box29424_7_gram39_right := by decide +kernel

private def box29424_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram39_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b89196819281a471b861814071408130a287b196a186b165a68465846174217483929082a67286728472716270628742764260429132968192818561324081408420))).map Grid.toRows)
private def box29424_7_gram40_run0 : Option (Grid 12) := box29424_7_gram40_run0Rows.map Grid.ofRows
private theorem box29424_7_gram40_run0_eq : (box29424_7_gram39_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b89196819281a471b861814071408130a287b196a186b165a68465846174217483929082a67286728472716270628742764260429132968192818561324081408420)) = box29424_7_gram40_run0 := by decide +kernel

private def box29424_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram40_run0.bind (run row29424Orientation.signs 17 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b891))).map Grid.toRows)
private def box29424_7_gram40_run32 : Option (Grid 12) := box29424_7_gram40_run32Rows.map Grid.ofRows
private theorem box29424_7_gram40_run32_eq : (box29424_7_gram40_run0.bind (run row29424Orientation.signs 17 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b891)) = box29424_7_gram40_run32 := by decide +kernel

private theorem box29424_7_gram40_run : box29424_7_gram39_left.bind (run row29424Orientation.signs 49 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b89196819281a471b861814071408130a287b196a186b165a68465846174217483929082a67286728472716270628742764260429132968192818561324081408420) = box29424_7_gram40_run32 :=
  run_from_eq row29424Orientation.signs 32 17 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b89196819281a471b861814071408130a287b196a186b165a68465846174217483929082a67286728472716270628742764260429132968192818561324081408420 box29424_7_gram40_run0_eq (box29424_7_gram40_run32_eq)

def box29424_7_gram40 : Tree 12 := .close 49 0xb1a5ba84b891b861ba51a470a198a098b196b486a186b1656174a982913265b1b89196819281a471b861814071408130a287b196a186b165a68465846174217483929082a67286728472716270628742764260429132968192818561324081408420
private theorem box29424_7_gram40_checked : box29424_7_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram39_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram40_run (by decide +kernel)

private def box29424_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram39_right.bind (run row29424Orientation.signs 32 0xa198a16565b3b392a972973265b19281a971a671b2617341632132408140714084308130b196a186b165a6846584a284617483929782a6727162706276427042604291329281324196218621b321814021408420))).map Grid.toRows)
private def box29424_7_gram41_run0 : Option (Grid 12) := box29424_7_gram41_run0Rows.map Grid.ofRows
private theorem box29424_7_gram41_run0_eq : (box29424_7_gram39_right.bind (run row29424Orientation.signs 32 0xa198a16565b3b392a972973265b19281a971a671b2617341632132408140714084308130b196a186b165a6846584a284617483929782a6727162706276427042604291329281324196218621b321814021408420)) = box29424_7_gram41_run0 := by decide +kernel

private def box29424_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram41_run0.bind (run row29424Orientation.signs 10 0xa198a16565b3b392a972973265b19281a971a671))).map Grid.toRows)
private def box29424_7_gram41_run32 : Option (Grid 12) := box29424_7_gram41_run32Rows.map Grid.ofRows
private theorem box29424_7_gram41_run32_eq : (box29424_7_gram41_run0.bind (run row29424Orientation.signs 10 0xa198a16565b3b392a972973265b19281a971a671)) = box29424_7_gram41_run32 := by decide +kernel

private theorem box29424_7_gram41_run : box29424_7_gram39_right.bind (run row29424Orientation.signs 42 0xa198a16565b3b392a972973265b19281a971a671b2617341632132408140714084308130b196a186b165a6846584a284617483929782a6727162706276427042604291329281324196218621b321814021408420) = box29424_7_gram41_run32 :=
  run_from_eq row29424Orientation.signs 32 10 0xa198a16565b3b392a972973265b19281a971a671b2617341632132408140714084308130b196a186b165a6846584a284617483929782a6727162706276427042604291329281324196218621b321814021408420 box29424_7_gram41_run0_eq (box29424_7_gram41_run32_eq)

def box29424_7_gram41 : Tree 12 := .close 42 0xa198a16565b3b392a972973265b19281a971a671b2617341632132408140714084308130b196a186b165a6846584a284617483929782a6727162706276427042604291329281324196218621b321814021408420
private theorem box29424_7_gram41_checked : box29424_7_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram41_run (by decide +kernel)

def box29424_7_gram39 : Tree 12 := .split 13 0x6174217486729132928187617140813070828672913292818761 2 4 (-129571253745193) box29424_7_gram40 box29424_7_gram41
private theorem box29424_7_gram39_checked : box29424_7_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram39_run box29424_7_gram39_left_eq box29424_7_gram39_right_eq box29424_7_gram40_checked box29424_7_gram41_checked

private def box29424_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram38_right.bind (run row29424Orientation.signs 11 0x81308392867287429132928183408140843081308420))).map Grid.toRows)
private def box29424_7_gram42_run0 : Option (Grid 12) := box29424_7_gram42_run0Rows.map Grid.ofRows
private theorem box29424_7_gram42_run0_eq : (box29424_7_gram38_right.bind (run row29424Orientation.signs 11 0x81308392867287429132928183408140843081308420)) = box29424_7_gram42_run0 := by decide +kernel

private theorem box29424_7_gram42_run : box29424_7_gram38_right.bind (run row29424Orientation.signs 11 0x81308392867287429132928183408140843081308420) = box29424_7_gram42_run0 :=
  box29424_7_gram42_run0_eq

private def box29424_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram42_run0 0 0 2 4 (-129571253745193) false).map Grid.toRows)
private def box29424_7_gram42_left : Option (Grid 12) := box29424_7_gram42_leftRows.map Grid.ofRows
private theorem box29424_7_gram42_left_eq : splitChild? row29424Orientation.signs box29424_7_gram42_run0 0 0 2 4 (-129571253745193) false = box29424_7_gram42_left := by decide +kernel

private def box29424_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram42_run0 0 0 2 4 (-129571253745193) true).map Grid.toRows)
private def box29424_7_gram42_right : Option (Grid 12) := box29424_7_gram42_rightRows.map Grid.ofRows
private theorem box29424_7_gram42_right_eq : splitChild? row29424Orientation.signs box29424_7_gram42_run0 0 0 2 4 (-129571253745193) true = box29424_7_gram42_right := by decide +kernel

private def box29424_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram42_left.bind (run row29424Orientation.signs 32 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392a9829782a67286728742973291329681928185615461834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420))).map Grid.toRows)
private def box29424_7_gram43_run0 : Option (Grid 12) := box29424_7_gram43_run0Rows.map Grid.ofRows
private theorem box29424_7_gram43_run0_eq : (box29424_7_gram42_left.bind (run row29424Orientation.signs 32 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392a9829782a67286728742973291329681928185615461834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420)) = box29424_7_gram43_run0 := by decide +kernel

private def box29424_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram43_run0.bind (run row29424Orientation.signs 32 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392))).map Grid.toRows)
private def box29424_7_gram43_run32 : Option (Grid 12) := box29424_7_gram43_run32Rows.map Grid.ofRows
private theorem box29424_7_gram43_run32_eq : (box29424_7_gram43_run0.bind (run row29424Orientation.signs 32 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392)) = box29424_7_gram43_run32 := by decide +kernel

private def box29424_7_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram43_run32.bind (run row29424Orientation.signs 7 0xb186b1a5ba8486728742b891ba51))).map Grid.toRows)
private def box29424_7_gram43_run64 : Option (Grid 12) := box29424_7_gram43_run64Rows.map Grid.ofRows
private theorem box29424_7_gram43_run64_eq : (box29424_7_gram43_run32.bind (run row29424Orientation.signs 7 0xb186b1a5ba8486728742b891ba51)) = box29424_7_gram43_run64 := by decide +kernel

private theorem box29424_7_gram43_run : box29424_7_gram42_left.bind (run row29424Orientation.signs 71 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392a9829782a67286728742973291329681928185615461834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420) = box29424_7_gram43_run64 :=
  run_from_eq row29424Orientation.signs 32 39 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392a9829782a67286728742973291329681928185615461834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420 box29424_7_gram43_run0_eq (run_from_eq row29424Orientation.signs 32 7 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392 box29424_7_gram43_run32_eq (box29424_7_gram43_run64_eq))

def box29424_7_gram43 : Tree 12 := .close 71 0xb186b1a5ba8486728742b891ba51a47084308130a198a098b196b486b16590438392908286728742913265b1b891968194819281a971a471b86184308130b196a186b165a6846584617421748392a9829782a67286728742973291329681928185615461834073408140714084308130a287a2846174217483928672847271627062874276426042913232408420
private theorem box29424_7_gram43_checked : box29424_7_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box29424_7_gram43_run (by decide +kernel)

private def box29424_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram42_right.bind (run row29424Orientation.signs 32 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b3216321974032407140214094308430813021303298b496b196b486b1656584a2846174607487649043839297829082867271628742764270429132968194819281b8613280834081408420))).map Grid.toRows)
private def box29424_7_gram44_run0 : Option (Grid 12) := box29424_7_gram44_run0Rows.map Grid.ofRows
private theorem box29424_7_gram44_run0_eq : (box29424_7_gram42_right.bind (run row29424Orientation.signs 32 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b3216321974032407140214094308430813021303298b496b196b486b1656584a2846174607487649043839297829082867271628742764270429132968194819281b8613280834081408420)) = box29424_7_gram44_run0 := by decide +kernel

private def box29424_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram44_run0.bind (run row29424Orientation.signs 32 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b32163219740324071402140))).map Grid.toRows)
private def box29424_7_gram44_run32 : Option (Grid 12) := box29424_7_gram44_run32Rows.map Grid.ofRows
private theorem box29424_7_gram44_run32_eq : (box29424_7_gram44_run0.bind (run row29424Orientation.signs 32 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b32163219740324071402140)) = box29424_7_gram44_run32 := by decide +kernel

private def box29424_7_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram44_run32.bind (run row29424Orientation.signs 1 0xa651))).map Grid.toRows)
private def box29424_7_gram44_run64 : Option (Grid 12) := box29424_7_gram44_run64Rows.map Grid.ofRows
private theorem box29424_7_gram44_run64_eq : (box29424_7_gram44_run32.bind (run row29424Orientation.signs 1 0xa651)) = box29424_7_gram44_run64 := by decide +kernel

private theorem box29424_7_gram44_run : box29424_7_gram42_right.bind (run row29424Orientation.signs 65 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b3216321974032407140214094308430813021303298b496b196b486b1656584a2846174607487649043839297829082867271628742764270429132968194819281b8613280834081408420) = box29424_7_gram44_run64 :=
  run_from_eq row29424Orientation.signs 32 33 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b3216321974032407140214094308430813021303298b496b196b486b1656584a2846174607487649043839297829082867271628742764270429132968194819281b8613280834081408420 box29424_7_gram44_run0_eq (run_from_eq row29424Orientation.signs 32 1 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b32163219740324071402140 box29424_7_gram44_run32_eq (box29424_7_gram44_run64_eq))

def box29424_7_gram44 : Tree 12 := .close 65 0xa651a67065b8a198a09885a7b8946584876475b38493b763b492b39283929082a972a6728672b762874260429281b261754173419421b3216321974032407140214094308430813021303298b496b196b486b1656584a2846174607487649043839297829082867271628742764270429132968194819281b8613280834081408420
private theorem box29424_7_gram44_checked : box29424_7_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram44_run (by decide +kernel)

def box29424_7_gram42 : Tree 12 := .split 11 0x81308392867287429132928183408140843081308420 2 4 (-129571253745193) box29424_7_gram43 box29424_7_gram44
private theorem box29424_7_gram42_checked : box29424_7_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram42_run box29424_7_gram42_left_eq box29424_7_gram42_right_eq box29424_7_gram43_checked box29424_7_gram44_checked

def box29424_7_gram38 : Tree 12 := .split 17 0x97618341962181408130976484728372968194218760617421746074716276423240 0 8 (196057918597943) box29424_7_gram39 box29424_7_gram42
private theorem box29424_7_gram38_checked : box29424_7_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box29424_7_gram38_run box29424_7_gram38_left_eq box29424_7_gram38_right_eq box29424_7_gram39_checked box29424_7_gram42_checked

private def box29424_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram37_right.bind (run row29424Orientation.signs 32 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086a684914390439782a0829082a6728672a472b76270628742604294819281219087408340943084308130a2846174607490437642948183419041948081408420))).map Grid.toRows)
private def box29424_7_gram45_run0 : Option (Grid 12) := box29424_7_gram45_run0Rows.map Grid.ofRows
private theorem box29424_7_gram45_run0_eq : (box29424_7_gram37_right.bind (run row29424Orientation.signs 32 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086a684914390439782a0829082a6728672a472b76270628742604294819281219087408340943084308130a2846174607490437642948183419041948081408420)) = box29424_7_gram45_run0 := by decide +kernel

private def box29424_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram45_run0.bind (run row29424Orientation.signs 32 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086))).map Grid.toRows)
private def box29424_7_gram45_run32 : Option (Grid 12) := box29424_7_gram45_run32Rows.map Grid.ofRows
private theorem box29424_7_gram45_run32_eq : (box29424_7_gram45_run0.bind (run row29424Orientation.signs 32 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086)) = box29424_7_gram45_run32 := by decide +kernel

private def box29424_7_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_gram45_run32.bind (run row29424Orientation.signs 3 0xb1a5ba7575b3))).map Grid.toRows)
private def box29424_7_gram45_run64 : Option (Grid 12) := box29424_7_gram45_run64Rows.map Grid.ofRows
private theorem box29424_7_gram45_run64_eq : (box29424_7_gram45_run32.bind (run row29424Orientation.signs 3 0xb1a5ba7575b3)) = box29424_7_gram45_run64 := by decide +kernel

private theorem box29424_7_gram45_run : box29424_7_gram37_right.bind (run row29424Orientation.signs 67 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086a684914390439782a0829082a6728672a472b76270628742604294819281219087408340943084308130a2846174607490437642948183419041948081408420) = box29424_7_gram45_run64 :=
  run_from_eq row29424Orientation.signs 32 35 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086a684914390439782a0829082a6728672a472b76270628742604294819281219087408340943084308130a2846174607490437642948183419041948081408420 box29424_7_gram45_run0_eq (run_from_eq row29424Orientation.signs 32 3 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086 box29424_7_gram45_run32_eq (box29424_7_gram45_run64_eq))

def box29424_7_gram45 : Tree 12 := .close 67 0xb1a5ba7575b3b7a375a3ba73b763ba53b392b1929281b261a398a198b396b165a9846584617484939143962194216321a970a4709740734032407140214094303298a098a086a684914390439782a0829082a6728672a472b76270628742604294819281219087408340943084308130a2846174607490437642948183419041948081408420
private theorem box29424_7_gram45_checked : box29424_7_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box29424_7_gram45_run (by decide +kernel)

def box29424_7_gram37 : Tree 12 := .split 7 0x9082928181408472873081308320 2 4 (-120452862270702) box29424_7_gram38 box29424_7_gram45
private theorem box29424_7_gram37_checked : box29424_7_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram37_run box29424_7_gram37_left_eq box29424_7_gram37_right_eq box29424_7_gram38_checked box29424_7_gram45_checked

def box29424_7_gram29 : Tree 12 := .split 5 0x92616021617421747642 0 8 (185372466801910) box29424_7_gram30 box29424_7_gram37
private theorem box29424_7_gram29_checked : box29424_7_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram29_run box29424_7_gram29_left_eq box29424_7_gram29_right_eq box29424_7_gram30_checked box29424_7_gram37_checked

def box29424_7_gram27 : Tree 12 := .split 0 0x0 2 4 (-138689645219684) box29424_7_gram28 box29424_7_gram29
theorem box29424_7_gram27_checked : box29424_7_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box29424_7_gram27_run box29424_7_gram27_left_eq box29424_7_gram27_right_eq box29424_7_gram28_checked box29424_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
