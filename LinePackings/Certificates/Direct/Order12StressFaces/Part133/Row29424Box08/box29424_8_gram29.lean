module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

/-! # Gram checks for row 29424 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_8_gram29_run : box29424_8_gram13_right.bind (run row29424Orientation.signs 0 0x0) = box29424_8_gram13_right :=
  run_from_zero row29424Orientation.signs 0 box29424_8_gram13_right

private def box29424_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram13_right 0 0 2 4 (-138139875990185) false).map Grid.toRows)
private def box29424_8_gram29_left : Option (Grid 12) := box29424_8_gram29_leftRows.map Grid.ofRows
private theorem box29424_8_gram29_left_eq : splitChild? row29424Orientation.signs box29424_8_gram13_right 0 0 2 4 (-138139875990185) false = box29424_8_gram29_left := by decide +kernel

private def box29424_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram13_right 0 0 2 4 (-138139875990185) true).map Grid.toRows)
private def box29424_8_gram29_right : Option (Grid 12) := box29424_8_gram29_rightRows.map Grid.ofRows
private theorem box29424_8_gram29_right_eq : splitChild? row29424Orientation.signs box29424_8_gram13_right 0 0 2 4 (-138139875990185) true = box29424_8_gram29_right := by decide +kernel

private def box29424_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram29_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_8_gram30_run0 : Option (Grid 12) := box29424_8_gram30_run0Rows.map Grid.ofRows
private theorem box29424_8_gram30_run0_eq : (box29424_8_gram29_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_8_gram30_run0 := by decide +kernel

private theorem box29424_8_gram30_run : box29424_8_gram29_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_8_gram30_run0 :=
  box29424_8_gram30_run0_eq

def box29424_8_gram30 : Tree 12 := .close 1 0x4120
private theorem box29424_8_gram30_checked : box29424_8_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram30_run (by decide +kernel)

private def box29424_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram29_right.bind (run row29424Orientation.signs 5 0x87606021617421747642))).map Grid.toRows)
private def box29424_8_gram31_run0 : Option (Grid 12) := box29424_8_gram31_run0Rows.map Grid.ofRows
private theorem box29424_8_gram31_run0_eq : (box29424_8_gram29_right.bind (run row29424Orientation.signs 5 0x87606021617421747642)) = box29424_8_gram31_run0 := by decide +kernel

private theorem box29424_8_gram31_run : box29424_8_gram29_right.bind (run row29424Orientation.signs 5 0x87606021617421747642) = box29424_8_gram31_run0 :=
  box29424_8_gram31_run0_eq

private def box29424_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram31_run0 0 0 0 8 (186051224736189) false).map Grid.toRows)
private def box29424_8_gram31_left : Option (Grid 12) := box29424_8_gram31_leftRows.map Grid.ofRows
private theorem box29424_8_gram31_left_eq : splitChild? row29424Orientation.signs box29424_8_gram31_run0 0 0 0 8 (186051224736189) false = box29424_8_gram31_left := by decide +kernel

private def box29424_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram31_run0 0 0 0 8 (186051224736189) true).map Grid.toRows)
private def box29424_8_gram31_right : Option (Grid 12) := box29424_8_gram31_rightRows.map Grid.ofRows
private theorem box29424_8_gram31_right_eq : splitChild? row29424Orientation.signs box29424_8_gram31_run0 0 0 0 8 (186051224736189) true = box29424_8_gram31_right := by decide +kernel

private def box29424_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram31_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_8_gram32_run0 : Option (Grid 12) := box29424_8_gram32_run0Rows.map Grid.ofRows
private theorem box29424_8_gram32_run0_eq : (box29424_8_gram31_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_8_gram32_run0 := by decide +kernel

private theorem box29424_8_gram32_run : box29424_8_gram31_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_8_gram32_run0 :=
  box29424_8_gram32_run0_eq

private def box29424_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram32_run0 0 0 2 4 (-120240164628718) false).map Grid.toRows)
private def box29424_8_gram32_left : Option (Grid 12) := box29424_8_gram32_leftRows.map Grid.ofRows
private theorem box29424_8_gram32_left_eq : splitChild? row29424Orientation.signs box29424_8_gram32_run0 0 0 2 4 (-120240164628718) false = box29424_8_gram32_left := by decide +kernel

private def box29424_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram32_run0 0 0 2 4 (-120240164628718) true).map Grid.toRows)
private def box29424_8_gram32_right : Option (Grid 12) := box29424_8_gram32_rightRows.map Grid.ofRows
private theorem box29424_8_gram32_right_eq : splitChild? row29424Orientation.signs box29424_8_gram32_run0 0 0 2 4 (-120240164628718) true = box29424_8_gram32_right := by decide +kernel

private def box29424_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram32_left.bind (run row29424Orientation.signs 28 0x7162913292816174217491329281734063408140714070828672847271628742217460748764a67283727642876183416321324081408420))).map Grid.toRows)
private def box29424_8_gram33_run0 : Option (Grid 12) := box29424_8_gram33_run0Rows.map Grid.ofRows
private theorem box29424_8_gram33_run0_eq : (box29424_8_gram32_left.bind (run row29424Orientation.signs 28 0x7162913292816174217491329281734063408140714070828672847271628742217460748764a67283727642876183416321324081408420)) = box29424_8_gram33_run0 := by decide +kernel

private theorem box29424_8_gram33_run : box29424_8_gram32_left.bind (run row29424Orientation.signs 28 0x7162913292816174217491329281734063408140714070828672847271628742217460748764a67283727642876183416321324081408420) = box29424_8_gram33_run0 :=
  box29424_8_gram33_run0_eq

private def box29424_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram33_run0 0 0 0 8 (175520433953830) false).map Grid.toRows)
private def box29424_8_gram33_left : Option (Grid 12) := box29424_8_gram33_leftRows.map Grid.ofRows
private theorem box29424_8_gram33_left_eq : splitChild? row29424Orientation.signs box29424_8_gram33_run0 0 0 0 8 (175520433953830) false = box29424_8_gram33_left := by decide +kernel

private def box29424_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram33_run0 0 0 0 8 (175520433953830) true).map Grid.toRows)
private def box29424_8_gram33_right : Option (Grid 12) := box29424_8_gram33_rightRows.map Grid.ofRows
private theorem box29424_8_gram33_right_eq : splitChild? row29424Orientation.signs box29424_8_gram33_run0 0 0 0 8 (175520433953830) true = box29424_8_gram33_right := by decide +kernel

private def box29424_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram33_left.bind (run row29424Orientation.signs 32 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a9829782a682a07270629732913265b1968194819281a471734194217140a287b196a186b165a6846084978270828672874291329681658192813280834081408420))).map Grid.toRows)
private def box29424_8_gram34_run0 : Option (Grid 12) := box29424_8_gram34_run0Rows.map Grid.ofRows
private theorem box29424_8_gram34_run0_eq : (box29424_8_gram33_left.bind (run row29424Orientation.signs 32 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a9829782a682a07270629732913265b1968194819281a471734194217140a287b196a186b165a6846084978270828672874291329681658192813280834081408420)) = box29424_8_gram34_run0 := by decide +kernel

private def box29424_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram34_run0.bind (run row29424Orientation.signs 32 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a982))).map Grid.toRows)
private def box29424_8_gram34_run32 : Option (Grid 12) := box29424_8_gram34_run32Rows.map Grid.ofRows
private theorem box29424_8_gram34_run32_eq : (box29424_8_gram34_run0.bind (run row29424Orientation.signs 32 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a982)) = box29424_8_gram34_run32 := by decide +kernel

private def box29424_8_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram34_run32.bind (run row29424Orientation.signs 1 0xa6b1))).map Grid.toRows)
private def box29424_8_gram34_run64 : Option (Grid 12) := box29424_8_gram34_run64Rows.map Grid.ofRows
private theorem box29424_8_gram34_run64_eq : (box29424_8_gram34_run32.bind (run row29424Orientation.signs 1 0xa6b1)) = box29424_8_gram34_run64 := by decide +kernel

private theorem box29424_8_gram34_run : box29424_8_gram33_left.bind (run row29424Orientation.signs 65 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a9829782a682a07270629732913265b1968194819281a471734194217140a287b196a186b165a6846084978270828672874291329681658192813280834081408420) = box29424_8_gram34_run64 :=
  run_from_eq row29424Orientation.signs 32 33 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a9829782a682a07270629732913265b1968194819281a471734194217140a287b196a186b165a6846084978270828672874291329681658192813280834081408420 box29424_8_gram34_run0_eq (run_from_eq row29424Orientation.signs 32 1 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a982 box29424_8_gram34_run32_eq (box29424_8_gram34_run64_eq))

def box29424_8_gram34 : Tree 12 := .close 65 0xa6b1a691a6819681ba61ba51a651a921a198b196a1b5b1a5ba84a684913265b1b89196819281a671b861a970a470a098b496b196a186b165a684617421749043a9829782a682a07270629732913265b1968194819281a471734194217140a287b196a186b165a6846084978270828672874291329681658192813280834081408420
private theorem box29424_8_gram34_checked : box29424_8_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram34_run (by decide +kernel)

private def box29424_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram33_right.bind (run row29424Orientation.signs 19 0xb165978265b1b196b16565b19681a287b396b196b16587429132968192813280834081408420))).map Grid.toRows)
private def box29424_8_gram35_run0 : Option (Grid 12) := box29424_8_gram35_run0Rows.map Grid.ofRows
private theorem box29424_8_gram35_run0_eq : (box29424_8_gram33_right.bind (run row29424Orientation.signs 19 0xb165978265b1b196b16565b19681a287b396b196b16587429132968192813280834081408420)) = box29424_8_gram35_run0 := by decide +kernel

private theorem box29424_8_gram35_run : box29424_8_gram33_right.bind (run row29424Orientation.signs 19 0xb165978265b1b196b16565b19681a287b396b196b16587429132968192813280834081408420) = box29424_8_gram35_run0 :=
  box29424_8_gram35_run0_eq

private def box29424_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram35_run0 0 0 2 4 (-129190020309452) false).map Grid.toRows)
private def box29424_8_gram35_left : Option (Grid 12) := box29424_8_gram35_leftRows.map Grid.ofRows
private theorem box29424_8_gram35_left_eq : splitChild? row29424Orientation.signs box29424_8_gram35_run0 0 0 2 4 (-129190020309452) false = box29424_8_gram35_left := by decide +kernel

private def box29424_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram35_run0 0 0 2 4 (-129190020309452) true).map Grid.toRows)
private def box29424_8_gram35_right : Option (Grid 12) := box29424_8_gram35_rightRows.map Grid.ofRows
private theorem box29424_8_gram35_right_eq : splitChild? row29424Orientation.signs box29424_8_gram35_run0 0 0 2 4 (-129190020309452) true = box29424_8_gram35_right := by decide +kernel

private def box29424_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram35_left.bind (run row29424Orientation.signs 32 0xb1a5ba73b763b392a392b192a192a982a382a372b762ba429132b2919281a471b26132808340734063408140a287b486a186a68461742174867284726072716270628742764260429132b8919281b861324081408420))).map Grid.toRows)
private def box29424_8_gram36_run0 : Option (Grid 12) := box29424_8_gram36_run0Rows.map Grid.ofRows
private theorem box29424_8_gram36_run0_eq : (box29424_8_gram35_left.bind (run row29424Orientation.signs 32 0xb1a5ba73b763b392a392b192a192a982a382a372b762ba429132b2919281a471b26132808340734063408140a287b486a186a68461742174867284726072716270628742764260429132b8919281b861324081408420)) = box29424_8_gram36_run0 := by decide +kernel

private def box29424_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram36_run0.bind (run row29424Orientation.signs 11 0xb1a5ba73b763b392a392b192a192a982a382a372b762))).map Grid.toRows)
private def box29424_8_gram36_run32 : Option (Grid 12) := box29424_8_gram36_run32Rows.map Grid.ofRows
private theorem box29424_8_gram36_run32_eq : (box29424_8_gram36_run0.bind (run row29424Orientation.signs 11 0xb1a5ba73b763b392a392b192a192a982a382a372b762)) = box29424_8_gram36_run32 := by decide +kernel

private theorem box29424_8_gram36_run : box29424_8_gram35_left.bind (run row29424Orientation.signs 43 0xb1a5ba73b763b392a392b192a192a982a382a372b762ba429132b2919281a471b26132808340734063408140a287b486a186a68461742174867284726072716270628742764260429132b8919281b861324081408420) = box29424_8_gram36_run32 :=
  run_from_eq row29424Orientation.signs 32 11 0xb1a5ba73b763b392a392b192a192a982a382a372b762ba429132b2919281a471b26132808340734063408140a287b486a186a68461742174867284726072716270628742764260429132b8919281b861324081408420 box29424_8_gram36_run0_eq (box29424_8_gram36_run32_eq)

def box29424_8_gram36 : Tree 12 := .close 43 0xb1a5ba73b763b392a392b192a192a982a382a372b762ba429132b2919281a471b26132808340734063408140a287b486a186a68461742174867284726072716270628742764260429132b8919281b861324081408420
private theorem box29424_8_gram36_checked : box29424_8_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram36_run (by decide +kernel)

private def box29424_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram35_right.bind (run row29424Orientation.signs 32 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971a671b26186216321324071408130a287b196a186a684617483929782a67286727162706287427642604297329132968192813241962186216021814021408420))).map Grid.toRows)
private def box29424_8_gram37_run0 : Option (Grid 12) := box29424_8_gram37_run0Rows.map Grid.ofRows
private theorem box29424_8_gram37_run0_eq : (box29424_8_gram35_right.bind (run row29424Orientation.signs 32 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971a671b26186216321324071408130a287b196a186a684617483929782a67286727162706287427642604297329132968192813241962186216021814021408420)) = box29424_8_gram37_run0 := by decide +kernel

private def box29424_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram37_run0.bind (run row29424Orientation.signs 18 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971))).map Grid.toRows)
private def box29424_8_gram37_run32 : Option (Grid 12) := box29424_8_gram37_run32Rows.map Grid.ofRows
private theorem box29424_8_gram37_run32_eq : (box29424_8_gram37_run0.bind (run row29424Orientation.signs 18 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971)) = box29424_8_gram37_run32 := by decide +kernel

private theorem box29424_8_gram37_run : box29424_8_gram35_right.bind (run row29424Orientation.signs 50 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971a671b26186216321324071408130a287b196a186a684617483929782a67286727162706287427642604297329132968192813241962186216021814021408420) = box29424_8_gram37_run32 :=
  run_from_eq row29424Orientation.signs 32 18 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971a671b26186216321324071408130a287b196a186a684617483929782a67286727162706287427642604297329132968192813241962186216021814021408420 box29424_8_gram37_run0_eq (box29424_8_gram37_run32_eq)

def box29424_8_gram37 : Tree 12 := .close 50 0xa672a261a651a670a198a098a186a086617465b3b392a0729132903265b1b2919281a971a671b26186216321324071408130a287b196a186a684617483929782a67286727162706287427642604297329132968192813241962186216021814021408420
private theorem box29424_8_gram37_checked : box29424_8_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram37_run (by decide +kernel)

def box29424_8_gram35 : Tree 12 := .split 19 0xb165978265b1b196b16565b19681a287b396b196b16587429132968192813280834081408420 2 4 (-129190020309452) box29424_8_gram36 box29424_8_gram37
private theorem box29424_8_gram35_checked : box29424_8_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram35_run box29424_8_gram35_left_eq box29424_8_gram35_right_eq box29424_8_gram36_checked box29424_8_gram37_checked

def box29424_8_gram33 : Tree 12 := .split 28 0x7162913292816174217491329281734063408140714070828672847271628742217460748764a67283727642876183416321324081408420 0 8 (175520433953830) box29424_8_gram34 box29424_8_gram35
private theorem box29424_8_gram33_checked : box29424_8_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram33_run box29424_8_gram33_left_eq box29424_8_gram33_right_eq box29424_8_gram34_checked box29424_8_gram35_checked

private def box29424_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram32_right.bind (run row29424Orientation.signs 32 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281a471976152613241734071402140a186a684217497649043a082a67286727062604296819481714084308130a284617460749083764270428341874081408420))).map Grid.toRows)
private def box29424_8_gram38_run0 : Option (Grid 12) := box29424_8_gram38_run0Rows.map Grid.ofRows
private theorem box29424_8_gram38_run0_eq : (box29424_8_gram32_right.bind (run row29424Orientation.signs 32 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281a471976152613241734071402140a186a684217497649043a082a67286727062604296819481714084308130a284617460749083764270428341874081408420)) = box29424_8_gram38_run0 := by decide +kernel

private def box29424_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram38_run0.bind (run row29424Orientation.signs 32 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281))).map Grid.toRows)
private def box29424_8_gram38_run32 : Option (Grid 12) := box29424_8_gram38_run32Rows.map Grid.ofRows
private theorem box29424_8_gram38_run32_eq : (box29424_8_gram38_run0.bind (run row29424Orientation.signs 32 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281)) = box29424_8_gram38_run32 := by decide +kernel

private def box29424_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram38_run32.bind (run row29424Orientation.signs 15 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621))).map Grid.toRows)
private def box29424_8_gram38_run64 : Option (Grid 12) := box29424_8_gram38_run64Rows.map Grid.ofRows
private theorem box29424_8_gram38_run64_eq : (box29424_8_gram38_run32.bind (run row29424Orientation.signs 15 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621)) = box29424_8_gram38_run64 := by decide +kernel

private theorem box29424_8_gram38_run : box29424_8_gram32_right.bind (run row29424Orientation.signs 79 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281a471976152613241734071402140a186a684217497649043a082a67286727062604296819481714084308130a284617460749083764270428341874081408420) = box29424_8_gram38_run64 :=
  run_from_eq row29424Orientation.signs 32 47 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281a471976152613241734071402140a186a684217497649043a082a67286727062604296819481714084308130a284617460749083764270428341874081408420 box29424_8_gram38_run0_eq (run_from_eq row29424Orientation.signs 32 15 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281 box29424_8_gram38_run32_eq (box29424_8_gram38_run64_eq))

def box29424_8_gram38 : Tree 12 := .close 79 0x908292b1b291b261903191b6b196b1a5ba73ba63b763b3929132b2619621a670a370a398a198b196b165a08492819621a970a470832065b9b396a0849043b7629732913292819621952194216321a4703240a09861749082913292815281a471976152613241734071402140a186a684217497649043a082a67286727062604296819481714084308130a284617460749083764270428341874081408420
private theorem box29424_8_gram38_checked : box29424_8_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram38_run (by decide +kernel)

def box29424_8_gram32 : Tree 12 := .split 3 0x847287608130 2 4 (-120240164628718) box29424_8_gram33 box29424_8_gram38
private theorem box29424_8_gram32_checked : box29424_8_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram32_run box29424_8_gram32_left_eq box29424_8_gram32_right_eq box29424_8_gram33_checked box29424_8_gram38_checked

private def box29424_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram31_right.bind (run row29424Orientation.signs 3 0x873081308320))).map Grid.toRows)
private def box29424_8_gram39_run0 : Option (Grid 12) := box29424_8_gram39_run0Rows.map Grid.ofRows
private theorem box29424_8_gram39_run0_eq : (box29424_8_gram31_right.bind (run row29424Orientation.signs 3 0x873081308320)) = box29424_8_gram39_run0 := by decide +kernel

private theorem box29424_8_gram39_run : box29424_8_gram31_right.bind (run row29424Orientation.signs 3 0x873081308320) = box29424_8_gram39_run0 :=
  box29424_8_gram39_run0_eq

private def box29424_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram39_run0 0 0 2 4 (-120240164628718) false).map Grid.toRows)
private def box29424_8_gram39_left : Option (Grid 12) := box29424_8_gram39_leftRows.map Grid.ofRows
private theorem box29424_8_gram39_left_eq : splitChild? row29424Orientation.signs box29424_8_gram39_run0 0 0 2 4 (-120240164628718) false = box29424_8_gram39_left := by decide +kernel

private def box29424_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram39_run0 0 0 2 4 (-120240164628718) true).map Grid.toRows)
private def box29424_8_gram39_right : Option (Grid 12) := box29424_8_gram39_rightRows.map Grid.ofRows
private theorem box29424_8_gram39_right_eq : splitChild? row29424Orientation.signs box29424_8_gram39_run0 0 0 2 4 (-120240164628718) true = box29424_8_gram39_right := by decide +kernel

private def box29424_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram39_left.bind (run row29424Orientation.signs 19 0x8472976187618130976483729681734196219421876081406174217460748472716276423240))).map Grid.toRows)
private def box29424_8_gram40_run0 : Option (Grid 12) := box29424_8_gram40_run0Rows.map Grid.ofRows
private theorem box29424_8_gram40_run0_eq : (box29424_8_gram39_left.bind (run row29424Orientation.signs 19 0x8472976187618130976483729681734196219421876081406174217460748472716276423240)) = box29424_8_gram40_run0 := by decide +kernel

private theorem box29424_8_gram40_run : box29424_8_gram39_left.bind (run row29424Orientation.signs 19 0x8472976187618130976483729681734196219421876081406174217460748472716276423240) = box29424_8_gram40_run0 :=
  box29424_8_gram40_run0_eq

private def box29424_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram40_run0 0 0 0 8 (196582015518548) false).map Grid.toRows)
private def box29424_8_gram40_left : Option (Grid 12) := box29424_8_gram40_leftRows.map Grid.ofRows
private theorem box29424_8_gram40_left_eq : splitChild? row29424Orientation.signs box29424_8_gram40_run0 0 0 0 8 (196582015518548) false = box29424_8_gram40_left := by decide +kernel

private def box29424_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram40_run0 0 0 0 8 (196582015518548) true).map Grid.toRows)
private def box29424_8_gram40_right : Option (Grid 12) := box29424_8_gram40_rightRows.map Grid.ofRows
private theorem box29424_8_gram40_right_eq : splitChild? row29424Orientation.signs box29424_8_gram40_run0 0 0 0 8 (196582015518548) true = box29424_8_gram40_right := by decide +kernel

private def box29424_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram40_left.bind (run row29424Orientation.signs 15 0x913292816174217491329281734171408130708286728742328083408420))).map Grid.toRows)
private def box29424_8_gram41_run0 : Option (Grid 12) := box29424_8_gram41_run0Rows.map Grid.ofRows
private theorem box29424_8_gram41_run0_eq : (box29424_8_gram40_left.bind (run row29424Orientation.signs 15 0x913292816174217491329281734171408130708286728742328083408420)) = box29424_8_gram41_run0 := by decide +kernel

private theorem box29424_8_gram41_run : box29424_8_gram40_left.bind (run row29424Orientation.signs 15 0x913292816174217491329281734171408130708286728742328083408420) = box29424_8_gram41_run0 :=
  box29424_8_gram41_run0_eq

private def box29424_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram41_run0 0 0 2 4 (-129190020309452) false).map Grid.toRows)
private def box29424_8_gram41_left : Option (Grid 12) := box29424_8_gram41_leftRows.map Grid.ofRows
private theorem box29424_8_gram41_left_eq : splitChild? row29424Orientation.signs box29424_8_gram41_run0 0 0 2 4 (-129190020309452) false = box29424_8_gram41_left := by decide +kernel

private def box29424_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram41_run0 0 0 2 4 (-129190020309452) true).map Grid.toRows)
private def box29424_8_gram41_right : Option (Grid 12) := box29424_8_gram41_rightRows.map Grid.ofRows
private theorem box29424_8_gram41_right_eq : splitChild? row29424Orientation.signs box29424_8_gram41_run0 0 0 2 4 (-129190020309452) true = box29424_8_gram41_right := by decide +kernel

private def box29424_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram41_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861a92132808340814071408130a287b196a186b165a6846174217483929782a6728672847271627062874276426042973291329681658192813240814021408420))).map Grid.toRows)
private def box29424_8_gram42_run0 : Option (Grid 12) := box29424_8_gram42_run0Rows.map Grid.ofRows
private theorem box29424_8_gram42_run0_eq : (box29424_8_gram41_left.bind (run row29424Orientation.signs 32 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861a92132808340814071408130a287b196a186b165a6846174217483929782a6728672847271627062874276426042973291329681658192813240814021408420)) = box29424_8_gram42_run0 := by decide +kernel

private def box29424_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram42_run0.bind (run row29424Orientation.signs 25 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861))).map Grid.toRows)
private def box29424_8_gram42_run32 : Option (Grid 12) := box29424_8_gram42_run32Rows.map Grid.ofRows
private theorem box29424_8_gram42_run32_eq : (box29424_8_gram42_run0.bind (run row29424Orientation.signs 25 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861)) = box29424_8_gram42_run32 := by decide +kernel

private theorem box29424_8_gram42_run : box29424_8_gram41_left.bind (run row29424Orientation.signs 57 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861a92132808340814071408130a287b196a186b165a6846174217483929782a6728672847271627062874276426042973291329681658192813240814021408420) = box29424_8_gram42_run32 :=
  run_from_eq row29424Orientation.signs 32 25 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861a92132808340814071408130a287b196a186b165a6846174217483929782a6728672847271627062874276426042973291329681658192813240814021408420 box29424_8_gram42_run0_eq (box29424_8_gram42_run32_eq)

def box29424_8_gram42 : Tree 12 := .close 57 0xb1a5ba84b891b861ba51a4708130a198a098b196b486b1656174904383929082913265b1b891968194819281a971a471b861a92132808340814071408130a287b196a186b165a6846174217483929782a6728672847271627062874276426042973291329681658192813240814021408420
private theorem box29424_8_gram42_checked : box29424_8_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram42_run (by decide +kernel)

private def box29424_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672913296819281a47132419621862194217140214084308130a287b1966584a2846174217460748764839287427642704260429132968192813280834081408420))).map Grid.toRows)
private def box29424_8_gram43_run0 : Option (Grid 12) := box29424_8_gram43_run0Rows.map Grid.ofRows
private theorem box29424_8_gram43_run0_eq : (box29424_8_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672913296819281a47132419621862194217140214084308130a287b1966584a2846174217460748764839287427642704260429132968192813280834081408420)) = box29424_8_gram43_run0 := by decide +kernel

private def box29424_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram43_run0.bind (run row29424Orientation.signs 23 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672))).map Grid.toRows)
private def box29424_8_gram43_run32 : Option (Grid 12) := box29424_8_gram43_run32Rows.map Grid.ofRows
private theorem box29424_8_gram43_run32_eq : (box29424_8_gram43_run0.bind (run row29424Orientation.signs 23 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672)) = box29424_8_gram43_run32 := by decide +kernel

private theorem box29424_8_gram43_run : box29424_8_gram41_right.bind (run row29424Orientation.signs 55 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672913296819281a47132419621862194217140214084308130a287b1966584a2846174217460748764839287427642704260429132968192813280834081408420) = box29424_8_gram43_run32 :=
  run_from_eq row29424Orientation.signs 32 23 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672913296819281a47132419621862194217140214084308130a287b1966584a2846174217460748764839287427642704260429132968192813280834081408420 box29424_8_gram43_run0_eq (box29424_8_gram43_run32_eq)

def box29424_8_gram43 : Tree 12 := .close 55 0x91b6b1a5ba849132b8919281b861a470324084308130a098b496a186a086b165a684617490438392a0829082a672913296819281a47132419621862194217140214084308130a287b1966584a2846174217460748764839287427642704260429132968192813280834081408420
private theorem box29424_8_gram43_checked : box29424_8_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram43_run (by decide +kernel)

def box29424_8_gram41 : Tree 12 := .split 15 0x913292816174217491329281734171408130708286728742328083408420 2 4 (-129190020309452) box29424_8_gram42 box29424_8_gram43
private theorem box29424_8_gram41_checked : box29424_8_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram41_run box29424_8_gram41_left_eq box29424_8_gram41_right_eq box29424_8_gram42_checked box29424_8_gram43_checked

private def box29424_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram40_right.bind (run row29424Orientation.signs 6 0x843091329281814081308420))).map Grid.toRows)
private def box29424_8_gram44_run0 : Option (Grid 12) := box29424_8_gram44_run0Rows.map Grid.ofRows
private theorem box29424_8_gram44_run0_eq : (box29424_8_gram40_right.bind (run row29424Orientation.signs 6 0x843091329281814081308420)) = box29424_8_gram44_run0 := by decide +kernel

private theorem box29424_8_gram44_run : box29424_8_gram40_right.bind (run row29424Orientation.signs 6 0x843091329281814081308420) = box29424_8_gram44_run0 :=
  box29424_8_gram44_run0_eq

private def box29424_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram44_run0 0 0 2 4 (-129190020309452) false).map Grid.toRows)
private def box29424_8_gram44_left : Option (Grid 12) := box29424_8_gram44_leftRows.map Grid.ofRows
private theorem box29424_8_gram44_left_eq : splitChild? row29424Orientation.signs box29424_8_gram44_run0 0 0 2 4 (-129190020309452) false = box29424_8_gram44_left := by decide +kernel

private def box29424_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram44_run0 0 0 2 4 (-129190020309452) true).map Grid.toRows)
private def box29424_8_gram44_right : Option (Grid 12) := box29424_8_gram44_rightRows.map Grid.ofRows
private theorem box29424_8_gram44_right_eq : splitChild? row29424Orientation.signs box29424_8_gram44_run0 0 0 2 4 (-129190020309452) true = box29424_8_gram44_right := by decide +kernel

private def box29424_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram44_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a68461748392a9829782a6829732913296819281962183407340814071408130a28765846174217483929082867284727162706287427642604291329281324021408420))).map Grid.toRows)
private def box29424_8_gram45_run0 : Option (Grid 12) := box29424_8_gram45_run0Rows.map Grid.ofRows
private theorem box29424_8_gram45_run0_eq : (box29424_8_gram44_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a68461748392a9829782a6829732913296819281962183407340814071408130a28765846174217483929082867284727162706287427642604291329281324021408420)) = box29424_8_gram45_run0 := by decide +kernel

private def box29424_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram45_run0.bind (run row29424Orientation.signs 17 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a6846174))).map Grid.toRows)
private def box29424_8_gram45_run32 : Option (Grid 12) := box29424_8_gram45_run32Rows.map Grid.ofRows
private theorem box29424_8_gram45_run32_eq : (box29424_8_gram45_run0.bind (run row29424Orientation.signs 17 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a6846174)) = box29424_8_gram45_run32 := by decide +kernel

private theorem box29424_8_gram45_run : box29424_8_gram44_left.bind (run row29424Orientation.signs 49 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a68461748392a9829782a6829732913296819281962183407340814071408130a28765846174217483929082867284727162706287427642604291329281324021408420) = box29424_8_gram45_run32 :=
  run_from_eq row29424Orientation.signs 32 17 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a68461748392a9829782a6829732913296819281962183407340814071408130a28765846174217483929082867284727162706287427642604291329281324021408420 box29424_8_gram45_run0_eq (box29424_8_gram45_run32_eq)

def box29424_8_gram45 : Tree 12 := .close 49 0x91b6b1a5ba84a470a198a098b486b891a971a471b8618130b196a186b165a68461748392a9829782a6829732913296819281962183407340814071408130a28765846174217483929082867284727162706287427642604291329281324021408420
private theorem box29424_8_gram45_checked : box29424_8_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram45_run (by decide +kernel)

private def box29424_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram44_right.bind (run row29424Orientation.signs 32 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b3216321974073403240714021409430813021303298a186b165a6846584a28461749043839297829082a67286727162706287427642704260429132948192813280834081408420))).map Grid.toRows)
private def box29424_8_gram46_run0 : Option (Grid 12) := box29424_8_gram46_run0Rows.map Grid.ofRows
private theorem box29424_8_gram46_run0_eq : (box29424_8_gram44_right.bind (run row29424Orientation.signs 32 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b3216321974073403240714021409430813021303298a186b165a6846584a28461749043839297829082a67286727162706287427642704260429132948192813280834081408420)) = box29424_8_gram46_run0 := by decide +kernel

private def box29424_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram46_run0.bind (run row29424Orientation.signs 25 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b321632197407340))).map Grid.toRows)
private def box29424_8_gram46_run32 : Option (Grid 12) := box29424_8_gram46_run32Rows.map Grid.ofRows
private theorem box29424_8_gram46_run32_eq : (box29424_8_gram46_run0.bind (run row29424Orientation.signs 25 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b321632197407340)) = box29424_8_gram46_run32 := by decide +kernel

private theorem box29424_8_gram46_run : box29424_8_gram44_right.bind (run row29424Orientation.signs 57 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b3216321974073403240714021409430813021303298a186b165a6846584a28461749043839297829082a67286727162706287427642704260429132948192813280834081408420) = box29424_8_gram46_run32 :=
  run_from_eq row29424Orientation.signs 32 25 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b3216321974073403240714021409430813021303298a186b165a6846584a28461749043839297829082a67286727162706287427642704260429132948192813280834081408420 box29424_8_gram46_run0_eq (box29424_8_gram46_run32_eq)

def box29424_8_gram46 : Tree 12 := .close 57 0xb7a3ba73b763ba53b392b7629281b2616321a3708130a398a098617473648392b192a9729281a971b261b3216321974073403240714021409430813021303298a186b165a6846584a28461749043839297829082a67286727162706287427642704260429132948192813280834081408420
private theorem box29424_8_gram46_checked : box29424_8_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram46_run (by decide +kernel)

def box29424_8_gram44 : Tree 12 := .split 6 0x843091329281814081308420 2 4 (-129190020309452) box29424_8_gram45 box29424_8_gram46
private theorem box29424_8_gram44_checked : box29424_8_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram44_run box29424_8_gram44_left_eq box29424_8_gram44_right_eq box29424_8_gram45_checked box29424_8_gram46_checked

def box29424_8_gram40 : Tree 12 := .split 19 0x8472976187618130976483729681734196219421876081406174217460748472716276423240 0 8 (196582015518548) box29424_8_gram41 box29424_8_gram44
private theorem box29424_8_gram40_checked : box29424_8_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram40_run box29424_8_gram40_left_eq box29424_8_gram40_right_eq box29424_8_gram41_checked box29424_8_gram44_checked

private def box29424_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram39_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a0829082a672b76287429132968194819281324196218621632160218740834073406340214084308130a28461742174604283418140714084206074847276427042))).map Grid.toRows)
private def box29424_8_gram47_run0 : Option (Grid 12) := box29424_8_gram47_run0Rows.map Grid.ofRows
private theorem box29424_8_gram47_run0_eq : (box29424_8_gram39_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a0829082a672b76287429132968194819281324196218621632160218740834073406340214084308130a28461742174604283418140714084206074847276427042)) = box29424_8_gram47_run0 := by decide +kernel

private def box29424_8_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram47_run0.bind (run row29424Orientation.signs 29 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a082))).map Grid.toRows)
private def box29424_8_gram47_run32 : Option (Grid 12) := box29424_8_gram47_run32Rows.map Grid.ofRows
private theorem box29424_8_gram47_run32_eq : (box29424_8_gram47_run0.bind (run row29424Orientation.signs 29 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a082)) = box29424_8_gram47_run32 := by decide +kernel

private theorem box29424_8_gram47_run : box29424_8_gram39_right.bind (run row29424Orientation.signs 61 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a0829082a672b76287429132968194819281324196218621632160218740834073406340214084308130a28461742174604283418140714084206074847276427042) = box29424_8_gram47_run32 :=
  run_from_eq row29424Orientation.signs 32 29 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a0829082a672b76287429132968194819281324196218621632160218740834073406340214084308130a28461742174604283418140714084206074847276427042 box29424_8_gram47_run0_eq (box29424_8_gram47_run32_eq)

def box29424_8_gram47 : Tree 12 := .close 61 0x91b6b1a5ba73ba63b7639143b3929281b2619621a398a198b19694216321a9709740324094309420a098b396a086b165a684658490439782a0829082a672b76287429132968194819281324196218621632160218740834073406340214084308130a28461742174604283418140714084206074847276427042
private theorem box29424_8_gram47_checked : box29424_8_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram47_run (by decide +kernel)

def box29424_8_gram39 : Tree 12 := .split 3 0x873081308320 2 4 (-120240164628718) box29424_8_gram40 box29424_8_gram47
private theorem box29424_8_gram39_checked : box29424_8_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram39_run box29424_8_gram39_left_eq box29424_8_gram39_right_eq box29424_8_gram40_checked box29424_8_gram47_checked

def box29424_8_gram31 : Tree 12 := .split 5 0x87606021617421747642 0 8 (186051224736189) box29424_8_gram32 box29424_8_gram39
private theorem box29424_8_gram31_checked : box29424_8_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram31_run box29424_8_gram31_left_eq box29424_8_gram31_right_eq box29424_8_gram32_checked box29424_8_gram39_checked

def box29424_8_gram29 : Tree 12 := .split 0 0x0 2 4 (-138139875990185) box29424_8_gram30 box29424_8_gram31
theorem box29424_8_gram29_checked : box29424_8_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram29_run box29424_8_gram29_left_eq box29424_8_gram29_right_eq box29424_8_gram30_checked box29424_8_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
