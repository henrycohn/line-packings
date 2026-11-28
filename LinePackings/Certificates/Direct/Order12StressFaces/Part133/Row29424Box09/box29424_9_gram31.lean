module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds

/-! # Gram checks for row 29424 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_9_gram31_run : box29424_9_gram13_right.bind (run row29424Orientation.signs 0 0x0) = box29424_9_gram13_right :=
  run_from_zero row29424Orientation.signs 0 box29424_9_gram13_right

private def box29424_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram13_right 0 0 2 4 (-137591346855344) false).map Grid.toRows)
private def box29424_9_gram31_left : Option (Grid 12) := box29424_9_gram31_leftRows.map Grid.ofRows
private theorem box29424_9_gram31_left_eq : splitChild? row29424Orientation.signs box29424_9_gram13_right 0 0 2 4 (-137591346855344) false = box29424_9_gram31_left := by decide +kernel

private def box29424_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram13_right 0 0 2 4 (-137591346855344) true).map Grid.toRows)
private def box29424_9_gram31_right : Option (Grid 12) := box29424_9_gram31_rightRows.map Grid.ofRows
private theorem box29424_9_gram31_right_eq : splitChild? row29424Orientation.signs box29424_9_gram13_right 0 0 2 4 (-137591346855344) true = box29424_9_gram31_right := by decide +kernel

private def box29424_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram31_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_9_gram32_run0 : Option (Grid 12) := box29424_9_gram32_run0Rows.map Grid.ofRows
private theorem box29424_9_gram32_run0_eq : (box29424_9_gram31_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_9_gram32_run0 := by decide +kernel

private theorem box29424_9_gram32_run : box29424_9_gram31_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_9_gram32_run0 :=
  box29424_9_gram32_run0_eq

def box29424_9_gram32 : Tree 12 := .close 1 0x4120
private theorem box29424_9_gram32_checked : box29424_9_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram32_run (by decide +kernel)

private def box29424_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram31_right.bind (run row29424Orientation.signs 2 0x76426042))).map Grid.toRows)
private def box29424_9_gram33_run0 : Option (Grid 12) := box29424_9_gram33_run0Rows.map Grid.ofRows
private theorem box29424_9_gram33_run0_eq : (box29424_9_gram31_right.bind (run row29424Orientation.signs 2 0x76426042)) = box29424_9_gram33_run0 := by decide +kernel

private theorem box29424_9_gram33_run : box29424_9_gram31_right.bind (run row29424Orientation.signs 2 0x76426042) = box29424_9_gram33_run0 :=
  box29424_9_gram33_run0_eq

private def box29424_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram33_run0 0 0 0 8 (186714297034764) false).map Grid.toRows)
private def box29424_9_gram33_left : Option (Grid 12) := box29424_9_gram33_leftRows.map Grid.ofRows
private theorem box29424_9_gram33_left_eq : splitChild? row29424Orientation.signs box29424_9_gram33_run0 0 0 0 8 (186714297034764) false = box29424_9_gram33_left := by decide +kernel

private def box29424_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram33_run0 0 0 0 8 (186714297034764) true).map Grid.toRows)
private def box29424_9_gram33_right : Option (Grid 12) := box29424_9_gram33_rightRows.map Grid.ofRows
private theorem box29424_9_gram33_right_eq : splitChild? row29424Orientation.signs box29424_9_gram33_run0 0 0 0 8 (186714297034764) true = box29424_9_gram33_right := by decide +kernel

private def box29424_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram33_left.bind (run row29424Orientation.signs 3 0x847287608130))).map Grid.toRows)
private def box29424_9_gram34_run0 : Option (Grid 12) := box29424_9_gram34_run0Rows.map Grid.ofRows
private theorem box29424_9_gram34_run0_eq : (box29424_9_gram33_left.bind (run row29424Orientation.signs 3 0x847287608130)) = box29424_9_gram34_run0 := by decide +kernel

private theorem box29424_9_gram34_run : box29424_9_gram33_left.bind (run row29424Orientation.signs 3 0x847287608130) = box29424_9_gram34_run0 :=
  box29424_9_gram34_run0_eq

private def box29424_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram34_run0 0 0 2 4 (-120025092682268) false).map Grid.toRows)
private def box29424_9_gram34_left : Option (Grid 12) := box29424_9_gram34_leftRows.map Grid.ofRows
private theorem box29424_9_gram34_left_eq : splitChild? row29424Orientation.signs box29424_9_gram34_run0 0 0 2 4 (-120025092682268) false = box29424_9_gram34_left := by decide +kernel

private def box29424_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram34_run0 0 0 2 4 (-120025092682268) true).map Grid.toRows)
private def box29424_9_gram34_right : Option (Grid 12) := box29424_9_gram34_rightRows.map Grid.ofRows
private theorem box29424_9_gram34_right_eq : splitChild? row29424Orientation.signs box29424_9_gram34_run0 0 0 2 4 (-120025092682268) true = box29424_9_gram34_right := by decide +kernel

private def box29424_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram34_left.bind (run row29424Orientation.signs 19 0x8392928191329281632161742174814071407082847287617162764260423240814021408420))).map Grid.toRows)
private def box29424_9_gram35_run0 : Option (Grid 12) := box29424_9_gram35_run0Rows.map Grid.ofRows
private theorem box29424_9_gram35_run0_eq : (box29424_9_gram34_left.bind (run row29424Orientation.signs 19 0x8392928191329281632161742174814071407082847287617162764260423240814021408420)) = box29424_9_gram35_run0 := by decide +kernel

private theorem box29424_9_gram35_run : box29424_9_gram34_left.bind (run row29424Orientation.signs 19 0x8392928191329281632161742174814071407082847287617162764260423240814021408420) = box29424_9_gram35_run0 :=
  box29424_9_gram35_run0_eq

private def box29424_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram35_run0 0 0 0 8 (176330324448226) false).map Grid.toRows)
private def box29424_9_gram35_left : Option (Grid 12) := box29424_9_gram35_leftRows.map Grid.ofRows
private theorem box29424_9_gram35_left_eq : splitChild? row29424Orientation.signs box29424_9_gram35_run0 0 0 0 8 (176330324448226) false = box29424_9_gram35_left := by decide +kernel

private def box29424_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram35_run0 0 0 0 8 (176330324448226) true).map Grid.toRows)
private def box29424_9_gram35_right : Option (Grid 12) := box29424_9_gram35_rightRows.map Grid.ofRows
private theorem box29424_9_gram35_right_eq : splitChild? row29424Orientation.signs box29424_9_gram35_run0 0 0 0 8 (176330324448226) true = box29424_9_gram35_right := by decide +kernel

private def box29424_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram35_left.bind (run row29424Orientation.signs 32 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670a470a098b496b196a086b165a684617421749043a982a682a07297329681a471942173407140a287978270828672874291326581948192813280834081408420))).map Grid.toRows)
private def box29424_9_gram36_run0 : Option (Grid 12) := box29424_9_gram36_run0Rows.map Grid.ofRows
private theorem box29424_9_gram36_run0_eq : (box29424_9_gram35_left.bind (run row29424Orientation.signs 32 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670a470a098b496b196a086b165a684617421749043a982a682a07297329681a471942173407140a287978270828672874291326581948192813280834081408420)) = box29424_9_gram36_run0 := by decide +kernel

private def box29424_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram36_run0.bind (run row29424Orientation.signs 14 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670))).map Grid.toRows)
private def box29424_9_gram36_run32 : Option (Grid 12) := box29424_9_gram36_run32Rows.map Grid.ofRows
private theorem box29424_9_gram36_run32_eq : (box29424_9_gram36_run0.bind (run row29424Orientation.signs 14 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670)) = box29424_9_gram36_run32 := by decide +kernel

private theorem box29424_9_gram36_run : box29424_9_gram35_left.bind (run row29424Orientation.signs 46 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670a470a098b496b196a086b165a684617421749043a982a682a07297329681a471942173407140a287978270828672874291326581948192813280834081408420) = box29424_9_gram36_run32 :=
  run_from_eq row29424Orientation.signs 32 14 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670a470a098b496b196a086b165a684617421749043a982a682a07297329681a471942173407140a287978270828672874291326581948192813280834081408420 box29424_9_gram36_run0_eq (box29424_9_gram36_run32_eq)

def box29424_9_gram36 : Tree 12 := .close 46 0x61b565a1a681a198b196a1b5ba849132b89196819281b861a970a670a470a098b496b196a086b165a684617421749043a982a682a07297329681a471942173407140a287978270828672874291326581948192813280834081408420
private theorem box29424_9_gram36_checked : box29424_9_gram36.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram36_run (by decide +kernel)

private def box29424_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram35_right.bind (run row29424Orientation.signs 17 0xb496b396b16597829132968194819281a28786728742913265813280834081408420))).map Grid.toRows)
private def box29424_9_gram37_run0 : Option (Grid 12) := box29424_9_gram37_run0Rows.map Grid.ofRows
private theorem box29424_9_gram37_run0_eq : (box29424_9_gram35_right.bind (run row29424Orientation.signs 17 0xb496b396b16597829132968194819281a28786728742913265813280834081408420)) = box29424_9_gram37_run0 := by decide +kernel

private theorem box29424_9_gram37_run : box29424_9_gram35_right.bind (run row29424Orientation.signs 17 0xb496b396b16597829132968194819281a28786728742913265813280834081408420) = box29424_9_gram37_run0 :=
  box29424_9_gram37_run0_eq

private def box29424_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram37_run0 0 0 2 4 (-128808219768806) false).map Grid.toRows)
private def box29424_9_gram37_left : Option (Grid 12) := box29424_9_gram37_leftRows.map Grid.ofRows
private theorem box29424_9_gram37_left_eq : splitChild? row29424Orientation.signs box29424_9_gram37_run0 0 0 2 4 (-128808219768806) false = box29424_9_gram37_left := by decide +kernel

private def box29424_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram37_run0 0 0 2 4 (-128808219768806) true).map Grid.toRows)
private def box29424_9_gram37_right : Option (Grid 12) := box29424_9_gram37_rightRows.map Grid.ofRows
private theorem box29424_9_gram37_right_eq : splitChild? row29424Orientation.signs box29424_9_gram37_run0 0 0 2 4 (-128808219768806) true = box29424_9_gram37_right := by decide +kernel

private def box29424_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram37_left.bind (run row29424Orientation.signs 32 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b76083407340634081407140a287b196a186b086b094b084617421749043a672867284726072b762716270628742764260429132b891968194819281b861b06194213240814021408420))).map Grid.toRows)
private def box29424_9_gram38_run0 : Option (Grid 12) := box29424_9_gram38_run0Rows.map Grid.ofRows
private theorem box29424_9_gram38_run0_eq : (box29424_9_gram37_left.bind (run row29424Orientation.signs 32 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b76083407340634081407140a287b196a186b086b094b084617421749043a672867284726072b762716270628742764260429132b891968194819281b861b06194213240814021408420)) = box29424_9_gram38_run0 := by decide +kernel

private def box29424_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram38_run0.bind (run row29424Orientation.signs 20 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b7608340734063408140))).map Grid.toRows)
private def box29424_9_gram38_run32 : Option (Grid 12) := box29424_9_gram38_run32Rows.map Grid.ofRows
private theorem box29424_9_gram38_run32_eq : (box29424_9_gram38_run0.bind (run row29424Orientation.signs 20 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b7608340734063408140)) = box29424_9_gram38_run32 := by decide +kernel

private theorem box29424_9_gram38_run : box29424_9_gram37_left.bind (run row29424Orientation.signs 52 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b76083407340634081407140a287b196a186b086b094b084617421749043a672867284726072b762716270628742764260429132b891968194819281b861b06194213240814021408420) = box29424_9_gram38_run32 :=
  run_from_eq row29424Orientation.signs 32 20 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b76083407340634081407140a287b196a186b086b094b084617421749043a672867284726072b762716270628742764260429132b891968194819281b861b06194213240814021408420 box29424_9_gram38_run0_eq (box29424_9_gram38_run32_eq)

def box29424_9_gram38 : Tree 12 := .close 52 0xb186b1a56174ba73b763b392a392a192a982a382a372b8919281b2613280b76083407340634081407140a287b196a186b086b094b084617421749043a672867284726072b762716270628742764260429132b891968194819281b861b06194213240814021408420
private theorem box29424_9_gram38_checked : box29424_9_gram38.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram38_run (by decide +kernel)

private def box29424_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram37_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b19281a971a671b261632132407140a287b196a186a6846174a9829782a67286727162706287427642604297329132968192813241962186218340814021408420))).map Grid.toRows)
private def box29424_9_gram39_run0 : Option (Grid 12) := box29424_9_gram39_run0Rows.map Grid.ofRows
private theorem box29424_9_gram39_run0_eq : (box29424_9_gram37_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b19281a971a671b261632132407140a287b196a186a6846174a9829782a67286727162706287427642604297329132968192813241962186218340814021408420)) = box29424_9_gram39_run0 := by decide +kernel

private def box29424_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram39_run0.bind (run row29424Orientation.signs 29 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b1))).map Grid.toRows)
private def box29424_9_gram39_run32 : Option (Grid 12) := box29424_9_gram39_run32Rows.map Grid.ofRows
private theorem box29424_9_gram39_run32_eq : (box29424_9_gram39_run0.bind (run row29424Orientation.signs 29 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b1)) = box29424_9_gram39_run32 := by decide +kernel

private theorem box29424_9_gram39_run : box29424_9_gram37_right.bind (run row29424Orientation.signs 61 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b19281a971a671b261632132407140a287b196a186a6846174a9829782a67286727162706287427642604297329132968192813241962186218340814021408420) = box29424_9_gram39_run32 :=
  run_from_eq row29424Orientation.signs 32 29 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b19281a971a671b261632132407140a287b196a186a6846174a9829782a67286727162706287427642604297329132968192813241962186218340814021408420 box29424_9_gram39_run0_eq (box29424_9_gram39_run32_eq)

def box29424_9_gram39 : Tree 12 := .close 61 0xb1a5ba73b392b192b762b2919281b261ba51a37081308320a398a198a098a386a086b1656174736465b3b3928392b1929082a0729132903265b19281a971a671b261632132407140a287b196a186a6846174a9829782a67286727162706287427642604297329132968192813241962186218340814021408420
private theorem box29424_9_gram39_checked : box29424_9_gram39.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram39_run (by decide +kernel)

def box29424_9_gram37 : Tree 12 := .split 17 0xb496b396b16597829132968194819281a28786728742913265813280834081408420 2 4 (-128808219768806) box29424_9_gram38 box29424_9_gram39
private theorem box29424_9_gram37_checked : box29424_9_gram37.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram37_run box29424_9_gram37_left_eq box29424_9_gram37_right_eq box29424_9_gram38_checked box29424_9_gram39_checked

def box29424_9_gram35 : Tree 12 := .split 19 0x8392928191329281632161742174814071407082847287617162764260423240814021408420 0 8 (176330324448226) box29424_9_gram36 box29424_9_gram37
private theorem box29424_9_gram35_checked : box29424_9_gram35.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram35_run box29424_9_gram35_left_eq box29424_9_gram35_right_eq box29424_9_gram36_checked box29424_9_gram37_checked

private def box29424_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram34_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240a18661749132928197615261754132418621734071402140a68421749764a082a6727062604296819481714084308130a2846174607476427042834181408420))).map Grid.toRows)
private def box29424_9_gram40_run0 : Option (Grid 12) := box29424_9_gram40_run0Rows.map Grid.ofRows
private theorem box29424_9_gram40_run0_eq : (box29424_9_gram34_right.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240a18661749132928197615261754132418621734071402140a68421749764a082a6727062604296819481714084308130a2846174607476427042834181408420)) = box29424_9_gram40_run0 := by decide +kernel

private def box29424_9_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram40_run0.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240))).map Grid.toRows)
private def box29424_9_gram40_run32 : Option (Grid 12) := box29424_9_gram40_run32Rows.map Grid.ofRows
private theorem box29424_9_gram40_run32_eq : (box29424_9_gram40_run0.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240)) = box29424_9_gram40_run32 := by decide +kernel

private def box29424_9_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram40_run32.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a370))).map Grid.toRows)
private def box29424_9_gram40_run64 : Option (Grid 12) := box29424_9_gram40_run64Rows.map Grid.ofRows
private theorem box29424_9_gram40_run64_eq : (box29424_9_gram40_run32.bind (run row29424Orientation.signs 32 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a370)) = box29424_9_gram40_run64 := by decide +kernel

private def box29424_9_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram40_run64.bind (run row29424Orientation.signs 14 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73))).map Grid.toRows)
private def box29424_9_gram40_run96 : Option (Grid 12) := box29424_9_gram40_run96Rows.map Grid.ofRows
private theorem box29424_9_gram40_run96_eq : (box29424_9_gram40_run64.bind (run row29424Orientation.signs 14 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73)) = box29424_9_gram40_run96 := by decide +kernel

private theorem box29424_9_gram40_run : box29424_9_gram34_right.bind (run row29424Orientation.signs 110 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240a18661749132928197615261754132418621734071402140a68421749764a082a6727062604296819481714084308130a2846174607476427042834181408420) = box29424_9_gram40_run96 :=
  run_from_eq row29424Orientation.signs 32 78 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240a18661749132928197615261754132418621734071402140a68421749764a082a6727062604296819481714084308130a2846174607476427042834181408420 box29424_9_gram40_run0_eq (run_from_eq row29424Orientation.signs 32 46 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240 box29424_9_gram40_run32_eq (run_from_eq row29424Orientation.signs 32 14 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a370 box29424_9_gram40_run64_eq (box29424_9_gram40_run96_eq)))

def box29424_9_gram40 : Tree 12 := .close 110 0xb1a5ba73b753b392b192b762b291a361b261ba51a1b5b1a575b3ba73b763b392b192a361b261a65165b9a398a198a1b5b1a5ba73a673ba63b763b392b2619521a970a370a398a198a098b196b165a6739043526196219421a970a37065b9a398a084904391329281962195219421a970a470a09890439082973291329281a4719421a9708320a098b396b76297329132903292815231962163213240a18661749132928197615261754132418621734071402140a68421749764a082a6727062604296819481714084308130a2846174607476427042834181408420
private theorem box29424_9_gram40_checked : box29424_9_gram40.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram40_run (by decide +kernel)

def box29424_9_gram34 : Tree 12 := .split 3 0x847287608130 2 4 (-120025092682268) box29424_9_gram35 box29424_9_gram40
private theorem box29424_9_gram34_checked : box29424_9_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram34_run box29424_9_gram34_left_eq box29424_9_gram34_right_eq box29424_9_gram35_checked box29424_9_gram40_checked

private def box29424_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram33_right.bind (run row29424Orientation.signs 3 0x873081308320))).map Grid.toRows)
private def box29424_9_gram41_run0 : Option (Grid 12) := box29424_9_gram41_run0Rows.map Grid.ofRows
private theorem box29424_9_gram41_run0_eq : (box29424_9_gram33_right.bind (run row29424Orientation.signs 3 0x873081308320)) = box29424_9_gram41_run0 := by decide +kernel

private theorem box29424_9_gram41_run : box29424_9_gram33_right.bind (run row29424Orientation.signs 3 0x873081308320) = box29424_9_gram41_run0 :=
  box29424_9_gram41_run0_eq

private def box29424_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram41_run0 0 0 2 4 (-120025092682268) false).map Grid.toRows)
private def box29424_9_gram41_left : Option (Grid 12) := box29424_9_gram41_leftRows.map Grid.ofRows
private theorem box29424_9_gram41_left_eq : splitChild? row29424Orientation.signs box29424_9_gram41_run0 0 0 2 4 (-120025092682268) false = box29424_9_gram41_left := by decide +kernel

private def box29424_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram41_run0 0 0 2 4 (-120025092682268) true).map Grid.toRows)
private def box29424_9_gram41_right : Option (Grid 12) := box29424_9_gram41_rightRows.map Grid.ofRows
private theorem box29424_9_gram41_right_eq : splitChild? row29424Orientation.signs box29424_9_gram41_run0 0 0 2 4 (-120025092682268) true = box29424_9_gram41_right := by decide +kernel

private def box29424_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram41_left.bind (run row29424Orientation.signs 12 0x834181408130847283725261876021746072764260423240))).map Grid.toRows)
private def box29424_9_gram42_run0 : Option (Grid 12) := box29424_9_gram42_run0Rows.map Grid.ofRows
private theorem box29424_9_gram42_run0_eq : (box29424_9_gram41_left.bind (run row29424Orientation.signs 12 0x834181408130847283725261876021746072764260423240)) = box29424_9_gram42_run0 := by decide +kernel

private theorem box29424_9_gram42_run : box29424_9_gram41_left.bind (run row29424Orientation.signs 12 0x834181408130847283725261876021746072764260423240) = box29424_9_gram42_run0 :=
  box29424_9_gram42_run0_eq

private def box29424_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram42_run0 0 0 0 8 (197098269621302) false).map Grid.toRows)
private def box29424_9_gram42_left : Option (Grid 12) := box29424_9_gram42_leftRows.map Grid.ofRows
private theorem box29424_9_gram42_left_eq : splitChild? row29424Orientation.signs box29424_9_gram42_run0 0 0 0 8 (197098269621302) false = box29424_9_gram42_left := by decide +kernel

private def box29424_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram42_run0 0 0 0 8 (197098269621302) true).map Grid.toRows)
private def box29424_9_gram42_right : Option (Grid 12) := box29424_9_gram42_rightRows.map Grid.ofRows
private theorem box29424_9_gram42_right_eq : splitChild? row29424Orientation.signs box29424_9_gram42_run0 0 0 0 8 (197098269621302) true = box29424_9_gram42_right := by decide +kernel

private def box29424_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram42_left.bind (run row29424Orientation.signs 22 0x8130839291329281526181306174217483929132928154717140708286728742913292813280834081408420))).map Grid.toRows)
private def box29424_9_gram43_run0 : Option (Grid 12) := box29424_9_gram43_run0Rows.map Grid.ofRows
private theorem box29424_9_gram43_run0_eq : (box29424_9_gram42_left.bind (run row29424Orientation.signs 22 0x8130839291329281526181306174217483929132928154717140708286728742913292813280834081408420)) = box29424_9_gram43_run0 := by decide +kernel

private theorem box29424_9_gram43_run : box29424_9_gram42_left.bind (run row29424Orientation.signs 22 0x8130839291329281526181306174217483929132928154717140708286728742913292813280834081408420) = box29424_9_gram43_run0 :=
  box29424_9_gram43_run0_eq

private def box29424_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram43_run0 0 0 2 4 (-128808219768806) false).map Grid.toRows)
private def box29424_9_gram43_left : Option (Grid 12) := box29424_9_gram43_leftRows.map Grid.ofRows
private theorem box29424_9_gram43_left_eq : splitChild? row29424Orientation.signs box29424_9_gram43_run0 0 0 2 4 (-128808219768806) false = box29424_9_gram43_left := by decide +kernel

private def box29424_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram43_run0 0 0 2 4 (-128808219768806) true).map Grid.toRows)
private def box29424_9_gram43_right : Option (Grid 12) := box29424_9_gram43_rightRows.map Grid.ofRows
private theorem box29424_9_gram43_right_eq : splitChild? row29424Orientation.signs box29424_9_gram43_run0 0 0 2 4 (-128808219768806) true = box29424_9_gram43_right := by decide +kernel

private def box29424_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram43_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba8491329621a470a198a098b48661742174a982a482b89196819281b861a287b496b196b165874276427042913290329681658192813240814021408420))).map Grid.toRows)
private def box29424_9_gram44_run0 : Option (Grid 12) := box29424_9_gram44_run0Rows.map Grid.ofRows
private theorem box29424_9_gram44_run0_eq : (box29424_9_gram43_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba8491329621a470a198a098b48661742174a982a482b89196819281b861a287b496b196b165874276427042913290329681658192813240814021408420)) = box29424_9_gram44_run0 := by decide +kernel

private def box29424_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram44_run0.bind (run row29424Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box29424_9_gram44_run32 : Option (Grid 12) := box29424_9_gram44_run32Rows.map Grid.ofRows
private theorem box29424_9_gram44_run32_eq : (box29424_9_gram44_run0.bind (run row29424Orientation.signs 1 0x91b6)) = box29424_9_gram44_run32 := by decide +kernel

private theorem box29424_9_gram44_run : box29424_9_gram43_left.bind (run row29424Orientation.signs 33 0x91b6b1a5ba8491329621a470a198a098b48661742174a982a482b89196819281b861a287b496b196b165874276427042913290329681658192813240814021408420) = box29424_9_gram44_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0x91b6b1a5ba8491329621a470a198a098b48661742174a982a482b89196819281b861a287b496b196b165874276427042913290329681658192813240814021408420 box29424_9_gram44_run0_eq (box29424_9_gram44_run32_eq)

def box29424_9_gram44 : Tree 12 := .close 33 0x91b6b1a5ba8491329621a470a198a098b48661742174a982a482b89196819281b861a287b496b196b165874276427042913290329681658192813240814021408420
private theorem box29424_9_gram44_checked : box29424_9_gram44.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram44_run (by decide +kernel)

private def box29424_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram43_right.bind (run row29424Orientation.signs 32 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281a47154719521714094308130a287a186a28452846174217460748764904383929782908286727162706287427642704260429132948192813280834081408420))).map Grid.toRows)
private def box29424_9_gram45_run0 : Option (Grid 12) := box29424_9_gram45_run0Rows.map Grid.ofRows
private theorem box29424_9_gram45_run0_eq : (box29424_9_gram43_right.bind (run row29424Orientation.signs 32 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281a47154719521714094308130a287a186a28452846174217460748764904383929782908286727162706287427642704260429132948192813280834081408420)) = box29424_9_gram45_run0 := by decide +kernel

private def box29424_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram45_run0.bind (run row29424Orientation.signs 32 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281))).map Grid.toRows)
private def box29424_9_gram45_run32 : Option (Grid 12) := box29424_9_gram45_run32Rows.map Grid.ofRows
private theorem box29424_9_gram45_run32_eq : (box29424_9_gram45_run0.bind (run row29424Orientation.signs 32 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281)) = box29424_9_gram45_run32 := by decide +kernel

private def box29424_9_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram45_run32.bind (run row29424Orientation.signs 18 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b891))).map Grid.toRows)
private def box29424_9_gram45_run64 : Option (Grid 12) := box29424_9_gram45_run64Rows.map Grid.ofRows
private theorem box29424_9_gram45_run64_eq : (box29424_9_gram45_run32.bind (run row29424Orientation.signs 18 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b891)) = box29424_9_gram45_run64 := by decide +kernel

private theorem box29424_9_gram45_run : box29424_9_gram43_right.bind (run row29424Orientation.signs 82 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281a47154719521714094308130a287a186a28452846174217460748764904383929782908286727162706287427642704260429132948192813280834081408420) = box29424_9_gram45_run64 :=
  run_from_eq row29424Orientation.signs 32 50 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281a47154719521714094308130a287a186a28452846174217460748764904383929782908286727162706287427642704260429132948192813280834081408420 box29424_9_gram45_run0_eq (run_from_eq row29424Orientation.signs 32 18 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281 box29424_9_gram45_run32_eq (box29424_9_gram45_run64_eq))

def box29424_9_gram45 : Tree 12 := .close 82 0xa6b1a681ba61ba51a6518621a670813065b9a198a1b5b165ba84a0848392b1929132b8919281b861b261324196219521a970a4702140813065b9a098b496b196a086b165a68465846174217490438392a0829082a6728672604297329132968194819281a47154719521714094308130a287a186a28452846174217460748764904383929782908286727162706287427642704260429132948192813280834081408420
private theorem box29424_9_gram45_checked : box29424_9_gram45.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram45_run (by decide +kernel)

def box29424_9_gram43 : Tree 12 := .split 22 0x8130839291329281526181306174217483929132928154717140708286728742913292813280834081408420 2 4 (-128808219768806) box29424_9_gram44 box29424_9_gram45
private theorem box29424_9_gram43_checked : box29424_9_gram43.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram43_run box29424_9_gram43_left_eq box29424_9_gram43_right_eq box29424_9_gram44_checked box29424_9_gram45_checked

private def box29424_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram42_right.bind (run row29424Orientation.signs 10 0x8430813083929281913292818340814081308420))).map Grid.toRows)
private def box29424_9_gram46_run0 : Option (Grid 12) := box29424_9_gram46_run0Rows.map Grid.ofRows
private theorem box29424_9_gram46_run0_eq : (box29424_9_gram42_right.bind (run row29424Orientation.signs 10 0x8430813083929281913292818340814081308420)) = box29424_9_gram46_run0 := by decide +kernel

private theorem box29424_9_gram46_run : box29424_9_gram42_right.bind (run row29424Orientation.signs 10 0x8430813083929281913292818340814081308420) = box29424_9_gram46_run0 :=
  box29424_9_gram46_run0_eq

private def box29424_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram46_run0 0 0 2 4 (-128808219768806) false).map Grid.toRows)
private def box29424_9_gram46_left : Option (Grid 12) := box29424_9_gram46_leftRows.map Grid.ofRows
private theorem box29424_9_gram46_left_eq : splitChild? row29424Orientation.signs box29424_9_gram46_run0 0 0 2 4 (-128808219768806) false = box29424_9_gram46_left := by decide +kernel

private def box29424_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram46_run0 0 0 2 4 (-128808219768806) true).map Grid.toRows)
private def box29424_9_gram46_right : Option (Grid 12) := box29424_9_gram46_rightRows.map Grid.ofRows
private theorem box29424_9_gram46_right_eq : splitChild? row29424Orientation.signs box29424_9_gram46_run0 0 0 2 4 (-128808219768806) true = box29424_9_gram46_right := by decide +kernel

private def box29424_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram46_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130a098a086a684617490438392a9829782a6829082a0729732913294819281834073406340a2879782867284726372607270628742764260429132324021408420))).map Grid.toRows)
private def box29424_9_gram47_run0 : Option (Grid 12) := box29424_9_gram47_run0Rows.map Grid.ofRows
private theorem box29424_9_gram47_run0_eq : (box29424_9_gram46_left.bind (run row29424Orientation.signs 32 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130a098a086a684617490438392a9829782a6829082a0729732913294819281834073406340a2879782867284726372607270628742764260429132324021408420)) = box29424_9_gram47_run0 := by decide +kernel

private def box29424_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram47_run0.bind (run row29424Orientation.signs 12 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130))).map Grid.toRows)
private def box29424_9_gram47_run32 : Option (Grid 12) := box29424_9_gram47_run32Rows.map Grid.ofRows
private theorem box29424_9_gram47_run32_eq : (box29424_9_gram47_run0.bind (run row29424Orientation.signs 12 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130)) = box29424_9_gram47_run32 := by decide +kernel

private theorem box29424_9_gram47_run : box29424_9_gram46_left.bind (run row29424Orientation.signs 44 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130a098a086a684617490438392a9829782a6829082a0729732913294819281834073406340a2879782867284726372607270628742764260429132324021408420) = box29424_9_gram47_run32 :=
  run_from_eq row29424Orientation.signs 32 12 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130a098a086a684617490438392a9829782a6829082a0729732913294819281834073406340a2879782867284726372607270628742764260429132324021408420 box29424_9_gram47_run0_eq (box29424_9_gram47_run32_eq)

def box29424_9_gram47 : Tree 12 := .close 44 0x91b6b1a5ba63a670a370a398a198a098b3969681a9708130a098a086a684617490438392a9829782a6829082a0729732913294819281834073406340a2879782867284726372607270628742764260429132324021408420
private theorem box29424_9_gram47_checked : box29424_9_gram47.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram47_run (by decide +kernel)

private def box29424_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram46_right.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b32197407340324071402140943021303298a186b165a6846584a28452846174904397829082a67286727162706287427642704260429132948192813280834081408420))).map Grid.toRows)
private def box29424_9_gram48_run0 : Option (Grid 12) := box29424_9_gram48_run0Rows.map Grid.ofRows
private theorem box29424_9_gram48_run0_eq : (box29424_9_gram46_right.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b32197407340324071402140943021303298a186b165a6846584a28452846174904397829082a67286727162706287427642704260429132948192813280834081408420)) = box29424_9_gram48_run0 := by decide +kernel

private def box29424_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram48_run0.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b3219740))).map Grid.toRows)
private def box29424_9_gram48_run32 : Option (Grid 12) := box29424_9_gram48_run32Rows.map Grid.ofRows
private theorem box29424_9_gram48_run32_eq : (box29424_9_gram48_run0.bind (run row29424Orientation.signs 32 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b3219740)) = box29424_9_gram48_run32 := by decide +kernel

private def box29424_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram48_run32.bind (run row29424Orientation.signs 2 0x716575b3))).map Grid.toRows)
private def box29424_9_gram48_run64 : Option (Grid 12) := box29424_9_gram48_run64Rows.map Grid.ofRows
private theorem box29424_9_gram48_run64_eq : (box29424_9_gram48_run32.bind (run row29424Orientation.signs 2 0x716575b3)) = box29424_9_gram48_run64 := by decide +kernel

private theorem box29424_9_gram48_run : box29424_9_gram46_right.bind (run row29424Orientation.signs 66 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b32197407340324071402140943021303298a186b165a6846584a28452846174904397829082a67286727162706287427642704260429132948192813280834081408420) = box29424_9_gram48_run64 :=
  run_from_eq row29424Orientation.signs 32 34 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b32197407340324071402140943021303298a186b165a6846584a28452846174904397829082a67286727162706287427642704260429132948192813280834081408420 box29424_9_gram48_run0_eq (run_from_eq row29424Orientation.signs 32 2 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b3219740 box29424_9_gram48_run32_eq (box29424_9_gram48_run64_eq))

def box29424_9_gram48 : Tree 12 := .close 66 0x716575b365b3b7a375a365a3ba73a673b763ba53b392b791b2919281a671b261a6516321a370813065b9a398a198a09861748392a972913296819281a9719521b32197407340324071402140943021303298a186b165a6846584a28452846174904397829082a67286727162706287427642704260429132948192813280834081408420
private theorem box29424_9_gram48_checked : box29424_9_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram48_run (by decide +kernel)

def box29424_9_gram46 : Tree 12 := .split 10 0x8430813083929281913292818340814081308420 2 4 (-128808219768806) box29424_9_gram47 box29424_9_gram48
private theorem box29424_9_gram46_checked : box29424_9_gram46.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram46_run box29424_9_gram46_left_eq box29424_9_gram46_right_eq box29424_9_gram47_checked box29424_9_gram48_checked

def box29424_9_gram42 : Tree 12 := .split 12 0x834181408130847283725261876021746072764260423240 0 8 (197098269621302) box29424_9_gram43 box29424_9_gram46
private theorem box29424_9_gram42_checked : box29424_9_gram42.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram42_run box29424_9_gram42_left_eq box29424_9_gram42_right_eq box29424_9_gram43_checked box29424_9_gram46_checked

private def box29424_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086a68490439782a0829082a672a47294819281324186216021874083407340214084308130a28461742174b7627062604283418140714084206074847276427042))).map Grid.toRows)
private def box29424_9_gram49_run0 : Option (Grid 12) := box29424_9_gram49_run0Rows.map Grid.ofRows
private theorem box29424_9_gram49_run0_eq : (box29424_9_gram41_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086a68490439782a0829082a672a47294819281324186216021874083407340214084308130a28461742174b7627062604283418140714084206074847276427042)) = box29424_9_gram49_run0 := by decide +kernel

private def box29424_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram49_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086))).map Grid.toRows)
private def box29424_9_gram49_run32 : Option (Grid 12) := box29424_9_gram49_run32Rows.map Grid.ofRows
private theorem box29424_9_gram49_run32_eq : (box29424_9_gram49_run0.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086)) = box29424_9_gram49_run32 := by decide +kernel

private theorem box29424_9_gram49_run : box29424_9_gram41_right.bind (run row29424Orientation.signs 64 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086a68490439782a0829082a672a47294819281324186216021874083407340214084308130a28461742174b7627062604283418140714084206074847276427042) = box29424_9_gram49_run32 :=
  run_from_eq row29424Orientation.signs 32 32 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086a68490439782a0829082a672a47294819281324186216021874083407340214084308130a28461742174b7627062604283418140714084206074847276427042 box29424_9_gram49_run0_eq (box29424_9_gram49_run32_eq)

def box29424_9_gram49 : Tree 12 := .close 64 0x91b6b1a5ba73ba63b7639143b3929281b26196219421a370a398a198b396b196b165a9846584a08484939143962194216321a970a470974032409430a098a086a68490439782a0829082a672a47294819281324186216021874083407340214084308130a28461742174b7627062604283418140714084206074847276427042
private theorem box29424_9_gram49_checked : box29424_9_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram49_run (by decide +kernel)

def box29424_9_gram41 : Tree 12 := .split 3 0x873081308320 2 4 (-120025092682268) box29424_9_gram42 box29424_9_gram49
private theorem box29424_9_gram41_checked : box29424_9_gram41.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram41_run box29424_9_gram41_left_eq box29424_9_gram41_right_eq box29424_9_gram42_checked box29424_9_gram49_checked

def box29424_9_gram33 : Tree 12 := .split 2 0x76426042 0 8 (186714297034764) box29424_9_gram34 box29424_9_gram41
private theorem box29424_9_gram33_checked : box29424_9_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram33_run box29424_9_gram33_left_eq box29424_9_gram33_right_eq box29424_9_gram34_checked box29424_9_gram41_checked

def box29424_9_gram31 : Tree 12 := .split 0 0x0 2 4 (-137591346855344) box29424_9_gram32 box29424_9_gram33
theorem box29424_9_gram31_checked : box29424_9_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram31_run box29424_9_gram31_left_eq box29424_9_gram31_right_eq box29424_9_gram32_checked box29424_9_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
