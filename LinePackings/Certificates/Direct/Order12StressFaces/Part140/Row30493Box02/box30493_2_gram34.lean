module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box02.Bounds

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram33_left.bind (run row30493Orientation.signs 6 0x703232707032327087207032))).map Grid.toRows)
private def box30493_2_gram34_run0 : Option (Grid 12) := box30493_2_gram34_run0Rows.map Grid.ofRows
private theorem box30493_2_gram34_run0_eq : (box30493_2_gram33_left.bind (run row30493Orientation.signs 6 0x703232707032327087207032)) = box30493_2_gram34_run0 := by decide +kernel

private theorem box30493_2_gram34_run : box30493_2_gram33_left.bind (run row30493Orientation.signs 6 0x703232707032327087207032) = box30493_2_gram34_run0 :=
  box30493_2_gram34_run0_eq

private def box30493_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram34_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
private def box30493_2_gram34_left : Option (Grid 12) := box30493_2_gram34_leftRows.map Grid.ofRows
private theorem box30493_2_gram34_left_eq : splitChild? row30493Orientation.signs box30493_2_gram34_run0 0 0 3 5 (-63039195157743) false = box30493_2_gram34_left := by decide +kernel

private def box30493_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram34_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
private def box30493_2_gram34_right : Option (Grid 12) := box30493_2_gram34_rightRows.map Grid.ofRows
private theorem box30493_2_gram34_right_eq : splitChild? row30493Orientation.signs box30493_2_gram34_run0 0 0 3 5 (-63039195157743) true = box30493_2_gram34_right := by decide +kernel

private def box30493_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram34_left.bind (run row30493Orientation.signs 18 0x327087327032327070323270716076327032327070323270956363527032327070323270))).map Grid.toRows)
private def box30493_2_gram35_run0 : Option (Grid 12) := box30493_2_gram35_run0Rows.map Grid.ofRows
private theorem box30493_2_gram35_run0_eq : (box30493_2_gram34_left.bind (run row30493Orientation.signs 18 0x327087327032327070323270716076327032327070323270956363527032327070323270)) = box30493_2_gram35_run0 := by decide +kernel

private theorem box30493_2_gram35_run : box30493_2_gram34_left.bind (run row30493Orientation.signs 18 0x327087327032327070323270716076327032327070323270956363527032327070323270) = box30493_2_gram35_run0 :=
  box30493_2_gram35_run0_eq

private def box30493_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram35_run0 0 0 3 5 (-86682027774671) false).map Grid.toRows)
private def box30493_2_gram35_left : Option (Grid 12) := box30493_2_gram35_leftRows.map Grid.ofRows
private theorem box30493_2_gram35_left_eq : splitChild? row30493Orientation.signs box30493_2_gram35_run0 0 0 3 5 (-86682027774671) false = box30493_2_gram35_left := by decide +kernel

private def box30493_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram35_run0 0 0 3 5 (-86682027774671) true).map Grid.toRows)
private def box30493_2_gram35_right : Option (Grid 12) := box30493_2_gram35_rightRows.map Grid.ofRows
private theorem box30493_2_gram35_right_eq : splitChild? row30493Orientation.signs box30493_2_gram35_run0 0 0 3 5 (-86682027774671) true = box30493_2_gram35_right := by decide +kernel

private def box30493_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram35_left.bind (run row30493Orientation.signs 8 0x7120983287322150b375825375325032))).map Grid.toRows)
private def box30493_2_gram36_run0 : Option (Grid 12) := box30493_2_gram36_run0Rows.map Grid.ofRows
private theorem box30493_2_gram36_run0_eq : (box30493_2_gram35_left.bind (run row30493Orientation.signs 8 0x7120983287322150b375825375325032)) = box30493_2_gram36_run0 := by decide +kernel

private theorem box30493_2_gram36_run : box30493_2_gram35_left.bind (run row30493Orientation.signs 8 0x7120983287322150b375825375325032) = box30493_2_gram36_run0 :=
  box30493_2_gram36_run0_eq

private def box30493_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram36_run0 0 0 3 5 (-98503444083135) false).map Grid.toRows)
private def box30493_2_gram36_left : Option (Grid 12) := box30493_2_gram36_leftRows.map Grid.ofRows
private theorem box30493_2_gram36_left_eq : splitChild? row30493Orientation.signs box30493_2_gram36_run0 0 0 3 5 (-98503444083135) false = box30493_2_gram36_left := by decide +kernel

private def box30493_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram36_run0 0 0 3 5 (-98503444083135) true).map Grid.toRows)
private def box30493_2_gram36_right : Option (Grid 12) := box30493_2_gram36_rightRows.map Grid.ofRows
private theorem box30493_2_gram36_right_eq : splitChild? row30493Orientation.signs box30493_2_gram36_run0 0 0 3 5 (-98503444083135) true = box30493_2_gram36_right := by decide +kernel

private def box30493_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram36_left.bind (run row30493Orientation.signs 19 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b853865363527532))).map Grid.toRows)
private def box30493_2_gram37_run0 : Option (Grid 12) := box30493_2_gram37_run0Rows.map Grid.ofRows
private theorem box30493_2_gram37_run0_eq : (box30493_2_gram36_left.bind (run row30493Orientation.signs 19 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b853865363527532)) = box30493_2_gram37_run0 := by decide +kernel

private theorem box30493_2_gram37_run : box30493_2_gram36_left.bind (run row30493Orientation.signs 19 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b853865363527532) = box30493_2_gram37_run0 :=
  box30493_2_gram37_run0_eq

def box30493_2_gram37 : Tree 12 := .close 19 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b853865363527532
private theorem box30493_2_gram37_checked : box30493_2_gram37.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box30493_2_gram37_run (by decide +kernel)

private def box30493_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram36_right.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a194a5b3b853b86081607160a3b8b896b975b37591756175b075768380739563b853875386536352605275325032))).map Grid.toRows)
private def box30493_2_gram38_run0 : Option (Grid 12) := box30493_2_gram38_run0Rows.map Grid.ofRows
private theorem box30493_2_gram38_run0_eq : (box30493_2_gram36_right.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a194a5b3b853b86081607160a3b8b896b975b37591756175b075768380739563b853875386536352605275325032)) = box30493_2_gram38_run0 := by decide +kernel

private theorem box30493_2_gram38_run : box30493_2_gram36_right.bind (run row30493Orientation.signs 27 0x81bab1a8a185b175a194a5b3b853b86081607160a3b8b896b975b37591756175b075768380739563b853875386536352605275325032) = box30493_2_gram38_run0 :=
  box30493_2_gram38_run0_eq

def box30493_2_gram38 : Tree 12 := .close 27 0x81bab1a8a185b175a194a5b3b853b86081607160a3b8b896b975b37591756175b075768380739563b853875386536352605275325032
private theorem box30493_2_gram38_checked : box30493_2_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram38_run (by decide +kernel)

def box30493_2_gram36 : Tree 12 := .split 8 0x7120983287322150b375825375325032 3 5 (-98503444083135) box30493_2_gram37 box30493_2_gram38
private theorem box30493_2_gram36_checked : box30493_2_gram36.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram36_run box30493_2_gram36_left_eq box30493_2_gram36_right_eq box30493_2_gram37_checked box30493_2_gram38_checked

private def box30493_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram35_right.bind (run row30493Orientation.signs 32 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b3756175a7b38073b953b072b832873276329532b860b560b16071602160215092b6b975b3756175b07576838073b263b06387538653825363526052953275325032))).map Grid.toRows)
private def box30493_2_gram39_run0 : Option (Grid 12) := box30493_2_gram39_run0Rows.map Grid.ofRows
private theorem box30493_2_gram39_run0_eq : (box30493_2_gram35_right.bind (run row30493Orientation.signs 32 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b3756175a7b38073b953b072b832873276329532b860b560b16071602160215092b6b975b3756175b07576838073b263b06387538653825363526052953275325032)) = box30493_2_gram39_run0 := by decide +kernel

private def box30493_2_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram39_run0.bind (run row30493Orientation.signs 32 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b375))).map Grid.toRows)
private def box30493_2_gram39_run32 : Option (Grid 12) := box30493_2_gram39_run32Rows.map Grid.ofRows
private theorem box30493_2_gram39_run32_eq : (box30493_2_gram39_run0.bind (run row30493Orientation.signs 32 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b375)) = box30493_2_gram39_run32 := by decide +kernel

private def box30493_2_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram39_run32.bind (run row30493Orientation.signs 4 0x81a2a1828132a281))).map Grid.toRows)
private def box30493_2_gram39_run64 : Option (Grid 12) := box30493_2_gram39_run64Rows.map Grid.ofRows
private theorem box30493_2_gram39_run64_eq : (box30493_2_gram39_run32.bind (run row30493Orientation.signs 4 0x81a2a1828132a281)) = box30493_2_gram39_run64 := by decide +kernel

private theorem box30493_2_gram39_run : box30493_2_gram35_right.bind (run row30493Orientation.signs 68 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b3756175a7b38073b953b072b832873276329532b860b560b16071602160215092b6b975b3756175b07576838073b263b06387538653825363526052953275325032) = box30493_2_gram39_run64 :=
  run_from_eq row30493Orientation.signs 32 36 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b3756175a7b38073b953b072b832873276329532b860b560b16071602160215092b6b975b3756175b07576838073b263b06387538653825363526052953275325032 box30493_2_gram39_run0_eq (run_from_eq row30493Orientation.signs 32 4 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b375 box30493_2_gram39_run32_eq (box30493_2_gram39_run64_eq))

def box30493_2_gram39 : Tree 12 := .close 68 0x81a2a1828132a281213081ba31bab1a8b175a194a2b3a1b3a982a38298328160716092b6b375b17591756175a2b3b9539532b860b560716081203120a3b8a2b792b6b27676b5b3756175a7b38073b953b072b832873276329532b860b560b16071602160215092b6b975b3756175b07576838073b263b06387538653825363526052953275325032
private theorem box30493_2_gram39_checked : box30493_2_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram39_run (by decide +kernel)

def box30493_2_gram35 : Tree 12 := .split 18 0x327087327032327070323270716076327032327070323270956363527032327070323270 3 5 (-86682027774671) box30493_2_gram36 box30493_2_gram39
private theorem box30493_2_gram35_checked : box30493_2_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram35_run box30493_2_gram35_left_eq box30493_2_gram35_right_eq box30493_2_gram36_checked box30493_2_gram39_checked

private def box30493_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram34_right.bind (run row30493Orientation.signs 8 0x53b66352b53253b6b365b253b3626352))).map Grid.toRows)
private def box30493_2_gram40_run0 : Option (Grid 12) := box30493_2_gram40_run0Rows.map Grid.ofRows
private theorem box30493_2_gram40_run0_eq : (box30493_2_gram34_right.bind (run row30493Orientation.signs 8 0x53b66352b53253b6b365b253b3626352)) = box30493_2_gram40_run0 := by decide +kernel

private theorem box30493_2_gram40_run : box30493_2_gram34_right.bind (run row30493Orientation.signs 8 0x53b66352b53253b6b365b253b3626352) = box30493_2_gram40_run0 :=
  box30493_2_gram40_run0_eq

def box30493_2_gram40 : Tree 12 := .close 8 0x53b66352b53253b6b365b253b3626352
private theorem box30493_2_gram40_checked : box30493_2_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram34_right = true :=
  Tree.checkToFrom_close_eq box30493_2_gram40_run (by decide +kernel)

def box30493_2_gram34 : Tree 12 := .split 6 0x703232707032327087207032 3 5 (-63039195157743) box30493_2_gram35 box30493_2_gram40
theorem box30493_2_gram34_checked : box30493_2_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box30493_2_gram34_run box30493_2_gram34_left_eq box30493_2_gram34_right_eq box30493_2_gram35_checked box30493_2_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
