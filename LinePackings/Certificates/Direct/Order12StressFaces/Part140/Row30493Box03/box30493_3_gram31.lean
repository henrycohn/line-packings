module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box03.Bounds

/-! # Gram checks for row 30493 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram30_left.bind (run row30493Orientation.signs 12 0x703232707032327070323270703232708720958398327032))).map Grid.toRows)
private def box30493_3_gram31_run0 : Option (Grid 12) := box30493_3_gram31_run0Rows.map Grid.ofRows
private theorem box30493_3_gram31_run0_eq : (box30493_3_gram30_left.bind (run row30493Orientation.signs 12 0x703232707032327070323270703232708720958398327032)) = box30493_3_gram31_run0 := by decide +kernel

private theorem box30493_3_gram31_run : box30493_3_gram30_left.bind (run row30493Orientation.signs 12 0x703232707032327070323270703232708720958398327032) = box30493_3_gram31_run0 :=
  box30493_3_gram31_run0_eq

private def box30493_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram31_run0 0 0 3 5 (-87492275760244) false).map Grid.toRows)
private def box30493_3_gram31_left : Option (Grid 12) := box30493_3_gram31_leftRows.map Grid.ofRows
private theorem box30493_3_gram31_left_eq : splitChild? row30493Orientation.signs box30493_3_gram31_run0 0 0 3 5 (-87492275760244) false = box30493_3_gram31_left := by decide +kernel

private def box30493_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram31_run0 0 0 3 5 (-87492275760244) true).map Grid.toRows)
private def box30493_3_gram31_right : Option (Grid 12) := box30493_3_gram31_rightRows.map Grid.ofRows
private theorem box30493_3_gram31_right_eq : splitChild? row30493Orientation.signs box30493_3_gram31_run0 0 0 3 5 (-87492275760244) true = box30493_3_gram31_right := by decide +kernel

private def box30493_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram31_left.bind (run row30493Orientation.signs 13 0x9832873232707120703232702150b37582537532703250323270))).map Grid.toRows)
private def box30493_3_gram32_run0 : Option (Grid 12) := box30493_3_gram32_run0Rows.map Grid.ofRows
private theorem box30493_3_gram32_run0_eq : (box30493_3_gram31_left.bind (run row30493Orientation.signs 13 0x9832873232707120703232702150b37582537532703250323270)) = box30493_3_gram32_run0 := by decide +kernel

private theorem box30493_3_gram32_run : box30493_3_gram31_left.bind (run row30493Orientation.signs 13 0x9832873232707120703232702150b37582537532703250323270) = box30493_3_gram32_run0 :=
  box30493_3_gram32_run0_eq

private def box30493_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram32_run0 0 0 3 5 (-99269610860844) false).map Grid.toRows)
private def box30493_3_gram32_left : Option (Grid 12) := box30493_3_gram32_leftRows.map Grid.ofRows
private theorem box30493_3_gram32_left_eq : splitChild? row30493Orientation.signs box30493_3_gram32_run0 0 0 3 5 (-99269610860844) false = box30493_3_gram32_left := by decide +kernel

private def box30493_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_3_gram32_run0 0 0 3 5 (-99269610860844) true).map Grid.toRows)
private def box30493_3_gram32_right : Option (Grid 12) := box30493_3_gram32_rightRows.map Grid.ofRows
private theorem box30493_3_gram32_right_eq : splitChild? row30493Orientation.signs box30493_3_gram32_run0 0 0 3 5 (-99269610860844) true = box30493_3_gram32_right := by decide +kernel

private def box30493_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram32_left.bind (run row30493Orientation.signs 20 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b8538653825363527532))).map Grid.toRows)
private def box30493_3_gram33_run0 : Option (Grid 12) := box30493_3_gram33_run0Rows.map Grid.ofRows
private theorem box30493_3_gram33_run0_eq : (box30493_3_gram32_left.bind (run row30493Orientation.signs 20 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b8538653825363527532)) = box30493_3_gram33_run0 := by decide +kernel

private theorem box30493_3_gram33_run : box30493_3_gram32_left.bind (run row30493Orientation.signs 20 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b8538653825363527532) = box30493_3_gram33_run0 :=
  box30493_3_gram33_run0_eq

def box30493_3_gram33 : Tree 12 := .close 20 0xa194a1b3a982a3823120a2b3a283a3b8b896b975b375b17591759563b263b8538653825363527532
private theorem box30493_3_gram33_checked : box30493_3_gram33.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box30493_3_gram33_run (by decide +kernel)

private def box30493_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram32_right.bind (run row30493Orientation.signs 32 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560b160816071603160215076303120a3b8b896b975b37591756175b075768380739563b263b85387538653825363526052953275325032))).map Grid.toRows)
private def box30493_3_gram34_run0 : Option (Grid 12) := box30493_3_gram34_run0Rows.map Grid.ofRows
private theorem box30493_3_gram34_run0_eq : (box30493_3_gram32_right.bind (run row30493Orientation.signs 32 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560b160816071603160215076303120a3b8b896b975b37591756175b075768380739563b263b85387538653825363526052953275325032)) = box30493_3_gram34_run0 := by decide +kernel

private def box30493_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram34_run0.bind (run row30493Orientation.signs 23 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073))).map Grid.toRows)
private def box30493_3_gram34_run32 : Option (Grid 12) := box30493_3_gram34_run32Rows.map Grid.ofRows
private theorem box30493_3_gram34_run32_eq : (box30493_3_gram34_run0.bind (run row30493Orientation.signs 23 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073)) = box30493_3_gram34_run32 := by decide +kernel

private theorem box30493_3_gram34_run : box30493_3_gram32_right.bind (run row30493Orientation.signs 55 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560b160816071603160215076303120a3b8b896b975b37591756175b075768380739563b263b85387538653825363526052953275325032) = box30493_3_gram34_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560b160816071603160215076303120a3b8b896b975b37591756175b075768380739563b263b85387538653825363526052953275325032 box30493_3_gram34_run0_eq (box30493_3_gram34_run32_eq)

def box30493_3_gram34 : Tree 12 := .close 55 0xa14343a2a3924392a982a382a281a94142313180218081203120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560b160816071603160215076303120a3b8b896b975b37591756175b075768380739563b263b85387538653825363526052953275325032
private theorem box30493_3_gram34_checked : box30493_3_gram34.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram34_run (by decide +kernel)

def box30493_3_gram32 : Tree 12 := .split 13 0x9832873232707120703232702150b37582537532703250323270 3 5 (-99269610860844) box30493_3_gram33 box30493_3_gram34
private theorem box30493_3_gram32_checked : box30493_3_gram32.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram31_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram32_run box30493_3_gram32_left_eq box30493_3_gram32_right_eq box30493_3_gram33_checked box30493_3_gram34_checked

private def box30493_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram31_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052b832763295327532703250323270b860b5607160a3b892b6b975b375b07576838073b263b063b853875386538253b36263526052873295327532703250323270))).map Grid.toRows)
private def box30493_3_gram35_run0 : Option (Grid 12) := box30493_3_gram35_run0Rows.map Grid.ofRows
private theorem box30493_3_gram35_run0_eq : (box30493_3_gram31_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052b832763295327532703250323270b860b5607160a3b892b6b975b375b07576838073b263b063b853875386538253b36263526052873295327532703250323270)) = box30493_3_gram35_run0 := by decide +kernel

private def box30493_3_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram35_run0.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052))).map Grid.toRows)
private def box30493_3_gram35_run32 : Option (Grid 12) := box30493_3_gram35_run32Rows.map Grid.ofRows
private theorem box30493_3_gram35_run32_eq : (box30493_3_gram35_run0.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052)) = box30493_3_gram35_run32 := by decide +kernel

private def box30493_3_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_3_gram35_run32.bind (run row30493Orientation.signs 17 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532))).map Grid.toRows)
private def box30493_3_gram35_run64 : Option (Grid 12) := box30493_3_gram35_run64Rows.map Grid.ofRows
private theorem box30493_3_gram35_run64_eq : (box30493_3_gram35_run32.bind (run row30493Orientation.signs 17 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532)) = box30493_3_gram35_run64 := by decide +kernel

private theorem box30493_3_gram35_run : box30493_3_gram31_right.bind (run row30493Orientation.signs 81 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052b832763295327532703250323270b860b5607160a3b892b6b975b375b07576838073b263b063b853875386538253b36263526052873295327532703250323270) = box30493_3_gram35_run64 :=
  run_from_eq row30493Orientation.signs 32 49 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052b832763295327532703250323270b860b5607160a3b892b6b975b375b07576838073b263b063b853875386538253b36263526052873295327532703250323270 box30493_3_gram35_run0_eq (run_from_eq row30493Orientation.signs 32 17 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052 box30493_3_gram35_run32_eq (box30493_3_gram35_run64_eq))

def box30493_3_gram35 : Tree 12 := .close 81 0xa194a1b3a982a3829832b160312092b6b375b1759175a2b3b9538253a38295327532327071602160215092b6b27676b5b3756175b075a2b3b9538253763295327532703250323270b5607160a3b8a2b792b6b3756175a7b3b063b953b07263526052b832763295327532703250323270b860b5607160a3b892b6b975b375b07576838073b263b063b853875386538253b36263526052873295327532703250323270
private theorem box30493_3_gram35_checked : box30493_3_gram35.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box30493_3_gram35_run (by decide +kernel)

def box30493_3_gram31 : Tree 12 := .split 12 0x703232707032327070323270703232708720958398327032 3 5 (-87492275760244) box30493_3_gram32 box30493_3_gram35
theorem box30493_3_gram31_checked : box30493_3_gram31.checkToFrom row30493Orientation.signs (fun _ => false) box30493_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box30493_3_gram31_run box30493_3_gram31_left_eq box30493_3_gram31_right_eq box30493_3_gram32_checked box30493_3_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
