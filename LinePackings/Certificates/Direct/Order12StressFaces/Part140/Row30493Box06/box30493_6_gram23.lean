module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram22_left.bind (run row30493Orientation.signs 7 0x7032327070323270879298327032))).map Grid.toRows)
private def box30493_6_gram23_run0 : Option (Grid 12) := box30493_6_gram23_run0Rows.map Grid.ofRows
private theorem box30493_6_gram23_run0_eq : (box30493_6_gram22_left.bind (run row30493Orientation.signs 7 0x7032327070323270879298327032)) = box30493_6_gram23_run0 := by decide +kernel

private theorem box30493_6_gram23_run : box30493_6_gram22_left.bind (run row30493Orientation.signs 7 0x7032327070323270879298327032) = box30493_6_gram23_run0 :=
  box30493_6_gram23_run0_eq

private def box30493_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram23_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
private def box30493_6_gram23_left : Option (Grid 12) := box30493_6_gram23_leftRows.map Grid.ofRows
private theorem box30493_6_gram23_left_eq : splitChild? row30493Orientation.signs box30493_6_gram23_run0 0 0 3 5 (-89930292986378) false = box30493_6_gram23_left := by decide +kernel

private def box30493_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram23_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
private def box30493_6_gram23_right : Option (Grid 12) := box30493_6_gram23_rightRows.map Grid.ofRows
private theorem box30493_6_gram23_right_eq : splitChild? row30493Orientation.signs box30493_6_gram23_run0 0 0 3 5 (-89930292986378) true = box30493_6_gram23_right := by decide +kernel

private def box30493_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram23_left.bind (run row30493Orientation.signs 32 0x973287323270b860865021507120b07580738253605298328732703250323270703232702150753270325032327082537032327070323270703232707032327070323270))).map Grid.toRows)
private def box30493_6_gram24_run0 : Option (Grid 12) := box30493_6_gram24_run0Rows.map Grid.ofRows
private theorem box30493_6_gram24_run0_eq : (box30493_6_gram23_left.bind (run row30493Orientation.signs 32 0x973287323270b860865021507120b07580738253605298328732703250323270703232702150753270325032327082537032327070323270703232707032327070323270)) = box30493_6_gram24_run0 := by decide +kernel

private def box30493_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram24_run0.bind (run row30493Orientation.signs 2 0x97328732))).map Grid.toRows)
private def box30493_6_gram24_run32 : Option (Grid 12) := box30493_6_gram24_run32Rows.map Grid.ofRows
private theorem box30493_6_gram24_run32_eq : (box30493_6_gram24_run0.bind (run row30493Orientation.signs 2 0x97328732)) = box30493_6_gram24_run32 := by decide +kernel

private theorem box30493_6_gram24_run : box30493_6_gram23_left.bind (run row30493Orientation.signs 34 0x973287323270b860865021507120b07580738253605298328732703250323270703232702150753270325032327082537032327070323270703232707032327070323270) = box30493_6_gram24_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x973287323270b860865021507120b07580738253605298328732703250323270703232702150753270325032327082537032327070323270703232707032327070323270 box30493_6_gram24_run0_eq (box30493_6_gram24_run32_eq)

private def box30493_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram24_run32 0 0 3 5 (-101574657136445) false).map Grid.toRows)
private def box30493_6_gram24_left : Option (Grid 12) := box30493_6_gram24_leftRows.map Grid.ofRows
private theorem box30493_6_gram24_left_eq : splitChild? row30493Orientation.signs box30493_6_gram24_run32 0 0 3 5 (-101574657136445) false = box30493_6_gram24_left := by decide +kernel

private def box30493_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram24_run32 0 0 3 5 (-101574657136445) true).map Grid.toRows)
private def box30493_6_gram24_right : Option (Grid 12) := box30493_6_gram24_rightRows.map Grid.ofRows
private theorem box30493_6_gram24_right_eq : splitChild? row30493Orientation.signs box30493_6_gram24_run32 0 0 3 5 (-101574657136445) true = box30493_6_gram24_right := by decide +kernel

private def box30493_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram24_left.bind (run row30493Orientation.signs 32 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_6_gram25_run0 : Option (Grid 12) := box30493_6_gram25_run0Rows.map Grid.ofRows
private theorem box30493_6_gram25_run0_eq : (box30493_6_gram24_left.bind (run row30493Orientation.signs 32 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032)) = box30493_6_gram25_run0 := by decide +kernel

private def box30493_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram25_run0.bind (run row30493Orientation.signs 32 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286))).map Grid.toRows)
private def box30493_6_gram25_run32 : Option (Grid 12) := box30493_6_gram25_run32Rows.map Grid.ofRows
private theorem box30493_6_gram25_run32_eq : (box30493_6_gram25_run0.bind (run row30493Orientation.signs 32 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286)) = box30493_6_gram25_run32 := by decide +kernel

private def box30493_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram25_run32.bind (run row30493Orientation.signs 5 0xa143a3924392a982a382))).map Grid.toRows)
private def box30493_6_gram25_run64 : Option (Grid 12) := box30493_6_gram25_run64Rows.map Grid.ofRows
private theorem box30493_6_gram25_run64_eq : (box30493_6_gram25_run32.bind (run row30493Orientation.signs 5 0xa143a3924392a982a382)) = box30493_6_gram25_run64 := by decide +kernel

private theorem box30493_6_gram25_run : box30493_6_gram24_left.bind (run row30493Orientation.signs 69 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032) = box30493_6_gram25_run64 :=
  run_from_eq row30493Orientation.signs 32 37 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032 box30493_6_gram25_run0_eq (run_from_eq row30493Orientation.signs 32 5 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286 box30493_6_gram25_run32_eq (box30493_6_gram25_run64_eq))

def box30493_6_gram25 : Tree 12 := .close 69 0xa143a3924392a982a3824382a942a2814281a23142313180218084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032
private theorem box30493_6_gram25_checked : box30493_6_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram25_run (by decide +kernel)

private def box30493_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram24_right.bind (run row30493Orientation.signs 23 0xa194a1b3a982a382a2b3a28398533120a3b892b6b896b975b375b175917598639563b26386538253635295327532))).map Grid.toRows)
private def box30493_6_gram26_run0 : Option (Grid 12) := box30493_6_gram26_run0Rows.map Grid.ofRows
private theorem box30493_6_gram26_run0_eq : (box30493_6_gram24_right.bind (run row30493Orientation.signs 23 0xa194a1b3a982a382a2b3a28398533120a3b892b6b896b975b375b175917598639563b26386538253635295327532)) = box30493_6_gram26_run0 := by decide +kernel

private theorem box30493_6_gram26_run : box30493_6_gram24_right.bind (run row30493Orientation.signs 23 0xa194a1b3a982a382a2b3a28398533120a3b892b6b896b975b375b175917598639563b26386538253635295327532) = box30493_6_gram26_run0 :=
  box30493_6_gram26_run0_eq

def box30493_6_gram26 : Tree 12 := .close 23 0xa194a1b3a982a382a2b3a28398533120a3b892b6b896b975b375b175917598639563b26386538253635295327532
private theorem box30493_6_gram26_checked : box30493_6_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram26_run (by decide +kernel)

def box30493_6_gram24 : Tree 12 := .split 34 0x973287323270b860865021507120b07580738253605298328732703250323270703232702150753270325032327082537032327070323270703232707032327070323270 3 5 (-101574657136445) box30493_6_gram25 box30493_6_gram26
private theorem box30493_6_gram24_checked : box30493_6_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram24_run box30493_6_gram24_left_eq box30493_6_gram24_right_eq box30493_6_gram25_checked box30493_6_gram26_checked

private def box30493_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram23_right.bind (run row30493Orientation.signs 32 0x8732953270323270b5607160312092b676b5b975b3756175b075825360529832763295327532703250323270b5602150b0726352605270325032327071207032327021509563b263b0636352703250323270))).map Grid.toRows)
private def box30493_6_gram27_run0 : Option (Grid 12) := box30493_6_gram27_run0Rows.map Grid.ofRows
private theorem box30493_6_gram27_run0_eq : (box30493_6_gram23_right.bind (run row30493Orientation.signs 32 0x8732953270323270b5607160312092b676b5b975b3756175b075825360529832763295327532703250323270b5602150b0726352605270325032327071207032327021509563b263b0636352703250323270)) = box30493_6_gram27_run0 := by decide +kernel

private def box30493_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram27_run0.bind (run row30493Orientation.signs 9 0x8732953270323270b5607160312092b676b5))).map Grid.toRows)
private def box30493_6_gram27_run32 : Option (Grid 12) := box30493_6_gram27_run32Rows.map Grid.ofRows
private theorem box30493_6_gram27_run32_eq : (box30493_6_gram27_run0.bind (run row30493Orientation.signs 9 0x8732953270323270b5607160312092b676b5)) = box30493_6_gram27_run32 := by decide +kernel

private theorem box30493_6_gram27_run : box30493_6_gram23_right.bind (run row30493Orientation.signs 41 0x8732953270323270b5607160312092b676b5b975b3756175b075825360529832763295327532703250323270b5602150b0726352605270325032327071207032327021509563b263b0636352703250323270) = box30493_6_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x8732953270323270b5607160312092b676b5b975b3756175b075825360529832763295327532703250323270b5602150b0726352605270325032327071207032327021509563b263b0636352703250323270 box30493_6_gram27_run0_eq (box30493_6_gram27_run32_eq)

private def box30493_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram27_run32 0 0 3 5 (-78285928836312) false).map Grid.toRows)
private def box30493_6_gram27_left : Option (Grid 12) := box30493_6_gram27_leftRows.map Grid.ofRows
private theorem box30493_6_gram27_left_eq : splitChild? row30493Orientation.signs box30493_6_gram27_run32 0 0 3 5 (-78285928836312) false = box30493_6_gram27_left := by decide +kernel

private def box30493_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram27_run32 0 0 3 5 (-78285928836312) true).map Grid.toRows)
private def box30493_6_gram27_right : Option (Grid 12) := box30493_6_gram27_rightRows.map Grid.ofRows
private theorem box30493_6_gram27_right_eq : splitChild? row30493Orientation.signs box30493_6_gram27_run32 0 0 3 5 (-78285928836312) true = box30493_6_gram27_right := by decide +kernel

private def box30493_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram27_left.bind (run row30493Orientation.signs 32 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560816071602150a3b8b89676b5b975b375917561753175b07576838073b5639563b263b953b85397538753865382536352605275325032))).map Grid.toRows)
private def box30493_6_gram28_run0 : Option (Grid 12) := box30493_6_gram28_run0Rows.map Grid.ofRows
private theorem box30493_6_gram28_run0_eq : (box30493_6_gram27_left.bind (run row30493Orientation.signs 32 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560816071602150a3b8b89676b5b975b375917561753175b07576838073b5639563b263b953b85397538753865382536352605275325032)) = box30493_6_gram28_run0 := by decide +kernel

private def box30493_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram28_run0.bind (run row30493Orientation.signs 18 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073))).map Grid.toRows)
private def box30493_6_gram28_run32 : Option (Grid 12) := box30493_6_gram28_run32Rows.map Grid.ofRows
private theorem box30493_6_gram28_run32_eq : (box30493_6_gram28_run0.bind (run row30493Orientation.signs 18 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073)) = box30493_6_gram28_run32 := by decide +kernel

private theorem box30493_6_gram28_run : box30493_6_gram27_left.bind (run row30493Orientation.signs 50 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560816071602150a3b8b89676b5b975b375917561753175b07576838073b5639563b263b953b85397538753865382536352605275325032) = box30493_6_gram28_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560816071602150a3b8b89676b5b975b375917561753175b07576838073b5639563b263b953b85397538753865382536352605275325032 box30493_6_gram28_run0_eq (box30493_6_gram28_run32_eq)

def box30493_6_gram28 : Tree 12 := .close 50 0x84a284929832a2814231318021803120421081ba92b6a185b175a194a5b3a2b3a2838073b953b85387324391b560816071602150a3b8b89676b5b975b375917561753175b07576838073b5639563b263b953b85397538753865382536352605275325032
private theorem box30493_6_gram28_checked : box30493_6_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram28_run (by decide +kernel)

private def box30493_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram27_right.bind (run row30493Orientation.signs 31 0x821081bab1a8a185b175a194a5b3b832816071602150a3b8b896b3759175617576838073b5639563b953b853975387538653825363526052953275325032))).map Grid.toRows)
private def box30493_6_gram29_run0 : Option (Grid 12) := box30493_6_gram29_run0Rows.map Grid.ofRows
private theorem box30493_6_gram29_run0_eq : (box30493_6_gram27_right.bind (run row30493Orientation.signs 31 0x821081bab1a8a185b175a194a5b3b832816071602150a3b8b896b3759175617576838073b5639563b953b853975387538653825363526052953275325032)) = box30493_6_gram29_run0 := by decide +kernel

private theorem box30493_6_gram29_run : box30493_6_gram27_right.bind (run row30493Orientation.signs 31 0x821081bab1a8a185b175a194a5b3b832816071602150a3b8b896b3759175617576838073b5639563b953b853975387538653825363526052953275325032) = box30493_6_gram29_run0 :=
  box30493_6_gram29_run0_eq

def box30493_6_gram29 : Tree 12 := .close 31 0x821081bab1a8a185b175a194a5b3b832816071602150a3b8b896b3759175617576838073b5639563b953b853975387538653825363526052953275325032
private theorem box30493_6_gram29_checked : box30493_6_gram29.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram29_run (by decide +kernel)

def box30493_6_gram27 : Tree 12 := .split 41 0x8732953270323270b5607160312092b676b5b975b3756175b075825360529832763295327532703250323270b5602150b0726352605270325032327071207032327021509563b263b0636352703250323270 3 5 (-78285928836312) box30493_6_gram28 box30493_6_gram29
private theorem box30493_6_gram27_checked : box30493_6_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram27_run box30493_6_gram27_left_eq box30493_6_gram27_right_eq box30493_6_gram28_checked box30493_6_gram29_checked

def box30493_6_gram23 : Tree 12 := .split 7 0x7032327070323270879298327032 3 5 (-89930292986378) box30493_6_gram24 box30493_6_gram27
theorem box30493_6_gram23_checked : box30493_6_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram23_run box30493_6_gram23_left_eq box30493_6_gram23_right_eq box30493_6_gram24_checked box30493_6_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
