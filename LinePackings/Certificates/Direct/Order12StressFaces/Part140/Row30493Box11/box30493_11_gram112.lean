module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram96_right.bind (run row30493Orientation.signs 2 0x87208253))).map Grid.toRows)
private def box30493_11_gram112_run0 : Option (Grid 12) := box30493_11_gram112_run0Rows.map Grid.ofRows
private theorem box30493_11_gram112_run0_eq : (box30493_11_gram96_right.bind (run row30493Orientation.signs 2 0x87208253)) = box30493_11_gram112_run0 := by decide +kernel

private theorem box30493_11_gram112_run : box30493_11_gram96_right.bind (run row30493Orientation.signs 2 0x87208253) = box30493_11_gram112_run0 :=
  box30493_11_gram112_run0_eq

private def box30493_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram112_run0 0 0 2 3 (92910059407307) false).map Grid.toRows)
private def box30493_11_gram112_left : Option (Grid 12) := box30493_11_gram112_leftRows.map Grid.ofRows
private theorem box30493_11_gram112_left_eq : splitChild? row30493Orientation.signs box30493_11_gram112_run0 0 0 2 3 (92910059407307) false = box30493_11_gram112_left := by decide +kernel

private def box30493_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram112_run0 0 0 2 3 (92910059407307) true).map Grid.toRows)
private def box30493_11_gram112_right : Option (Grid 12) := box30493_11_gram112_rightRows.map Grid.ofRows
private theorem box30493_11_gram112_right_eq : splitChild? row30493Orientation.signs box30493_11_gram112_run0 0 0 2 3 (92910059407307) true = box30493_11_gram112_right := by decide +kernel

private def box30493_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram112_left.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_11_gram113_run0 : Option (Grid 12) := box30493_11_gram113_run0Rows.map Grid.ofRows
private theorem box30493_11_gram113_run0_eq : (box30493_11_gram112_left.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_11_gram113_run0 := by decide +kernel

private theorem box30493_11_gram113_run : box30493_11_gram112_left.bind (run row30493Orientation.signs 2 0x98327032) = box30493_11_gram113_run0 :=
  box30493_11_gram113_run0_eq

private def box30493_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram113_run0 0 0 3 5 (-76887417047270) false).map Grid.toRows)
private def box30493_11_gram113_left : Option (Grid 12) := box30493_11_gram113_leftRows.map Grid.ofRows
private theorem box30493_11_gram113_left_eq : splitChild? row30493Orientation.signs box30493_11_gram113_run0 0 0 3 5 (-76887417047270) false = box30493_11_gram113_left := by decide +kernel

private def box30493_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram113_run0 0 0 3 5 (-76887417047270) true).map Grid.toRows)
private def box30493_11_gram113_right : Option (Grid 12) := box30493_11_gram113_rightRows.map Grid.ofRows
private theorem box30493_11_gram113_right_eq : splitChild? row30493Orientation.signs box30493_11_gram113_run0 0 0 3 5 (-76887417047270) true = box30493_11_gram113_right := by decide +kernel

private def box30493_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram113_left.bind (run row30493Orientation.signs 10 0x7120a3b8b8532150b37554932153953275325032))).map Grid.toRows)
private def box30493_11_gram114_run0 : Option (Grid 12) := box30493_11_gram114_run0Rows.map Grid.ofRows
private theorem box30493_11_gram114_run0_eq : (box30493_11_gram113_left.bind (run row30493Orientation.signs 10 0x7120a3b8b8532150b37554932153953275325032)) = box30493_11_gram114_run0 := by decide +kernel

private theorem box30493_11_gram114_run : box30493_11_gram113_left.bind (run row30493Orientation.signs 10 0x7120a3b8b8532150b37554932153953275325032) = box30493_11_gram114_run0 :=
  box30493_11_gram114_run0_eq

private def box30493_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram114_run0 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram114_left : Option (Grid 12) := box30493_11_gram114_leftRows.map Grid.ofRows
private theorem box30493_11_gram114_left_eq : splitChild? row30493Orientation.signs box30493_11_gram114_run0 0 0 2 3 (88094767335720) false = box30493_11_gram114_left := by decide +kernel

private def box30493_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram114_run0 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram114_right : Option (Grid 12) := box30493_11_gram114_rightRows.map Grid.ofRows
private theorem box30493_11_gram114_right_eq : splitChild? row30493Orientation.signs box30493_11_gram114_run0 0 0 2 3 (88094767335720) true = box30493_11_gram114_right := by decide +kernel

private def box30493_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram114_left.bind (run row30493Orientation.signs 32 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b4314231712031204210a7b8a3b89286b1759175b194b95398534391b860215071203120b3759175b07597838073986395638753865382532153635260527532703250323120))).map Grid.toRows)
private def box30493_11_gram115_run0 : Option (Grid 12) := box30493_11_gram115_run0Rows.map Grid.ofRows
private theorem box30493_11_gram115_run0_eq : (box30493_11_gram114_left.bind (run row30493Orientation.signs 32 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b4314231712031204210a7b8a3b89286b1759175b194b95398534391b860215071203120b3759175b07597838073986395638753865382532153635260527532703250323120)) = box30493_11_gram115_run0 := by decide +kernel

private def box30493_11_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram115_run0.bind (run row30493Orientation.signs 29 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b43142317120))).map Grid.toRows)
private def box30493_11_gram115_run32 : Option (Grid 12) := box30493_11_gram115_run32Rows.map Grid.ofRows
private theorem box30493_11_gram115_run32_eq : (box30493_11_gram115_run0.bind (run row30493Orientation.signs 29 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b43142317120)) = box30493_11_gram115_run32 := by decide +kernel

private theorem box30493_11_gram115_run : box30493_11_gram114_left.bind (run row30493Orientation.signs 61 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b4314231712031204210a7b8a3b89286b1759175b194b95398534391b860215071203120b3759175b07597838073986395638753865382532153635260527532703250323120) = box30493_11_gram115_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b4314231712031204210a7b8a3b89286b1759175b194b95398534391b860215071203120b3759175b07597838073986395638753865382532153635260527532703250323120 box30493_11_gram115_run0_eq (box30493_11_gram115_run32_eq)

def box30493_11_gram115 : Tree 12 := .close 61 0x92844293425384924392984243b154717431423184ba43bab4a874b5b19484924392b4315431423184ba74bab1759175b1944392b4314231712031204210a7b8a3b89286b1759175b194b95398534391b860215071203120b3759175b07597838073986395638753865382532153635260527532703250323120
private theorem box30493_11_gram115_checked : box30493_11_gram115.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram115_run (by decide +kernel)

private def box30493_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram114_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b892866175b075a6b3a2b3a1b397839853a680b860b560b16021507120a3b8b375b0757683a08380739563b26387538653825321536352605298327532703250323120))).map Grid.toRows)
private def box30493_11_gram116_run0 : Option (Grid 12) := box30493_11_gram116_run0Rows.map Grid.ofRows
private theorem box30493_11_gram116_run0_eq : (box30493_11_gram114_right.bind (run row30493Orientation.signs 32 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b892866175b075a6b3a2b3a1b397839853a680b860b560b16021507120a3b8b375b0757683a08380739563b26387538653825321536352605298327532703250323120)) = box30493_11_gram116_run0 := by decide +kernel

private def box30493_11_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram116_run0.bind (run row30493Orientation.signs 29 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b89286))).map Grid.toRows)
private def box30493_11_gram116_run32 : Option (Grid 12) := box30493_11_gram116_run32Rows.map Grid.ofRows
private theorem box30493_11_gram116_run32_eq : (box30493_11_gram116_run0.bind (run row30493Orientation.signs 29 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b89286)) = box30493_11_gram116_run32 := by decide +kernel

private theorem box30493_11_gram116_run : box30493_11_gram114_right.bind (run row30493Orientation.signs 61 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b892866175b075a6b3a2b3a1b397839853a680b860b560b16021507120a3b8b375b0757683a08380739563b26387538653825321536352605298327532703250323120) = box30493_11_gram116_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b892866175b075a6b3a2b3a1b397839853a680b860b560b16021507120a3b8b375b0757683a08380739563b26387538653825321536352605298327532703250323120 box30493_11_gram116_run0_eq (box30493_11_gram116_run32_eq)

def box30493_11_gram116 : Tree 12 := .close 61 0x81bab175b194a194a982a280b860b560a160a0b8b0a8a061a6b0b8608160a0b891756175b075a083b953a061a0414031b56071203120a3b892866175b075a6b3a2b3a1b397839853a680b860b560b16021507120a3b8b375b0757683a08380739563b26387538653825321536352605298327532703250323120
private theorem box30493_11_gram116_checked : box30493_11_gram116.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram116_run (by decide +kernel)

def box30493_11_gram114 : Tree 12 := .split 10 0x7120a3b8b8532150b37554932153953275325032 2 3 (88094767335720) box30493_11_gram115 box30493_11_gram116
private theorem box30493_11_gram114_checked : box30493_11_gram114.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram114_run box30493_11_gram114_left_eq box30493_11_gram114_right_eq box30493_11_gram115_checked box30493_11_gram116_checked

private def box30493_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram113_right.bind (run row30493Orientation.signs 23 0x54818492421040318160712031209853215371602150807395638753865376537453825342536352605275325032))).map Grid.toRows)
private def box30493_11_gram117_run0 : Option (Grid 12) := box30493_11_gram117_run0Rows.map Grid.ofRows
private theorem box30493_11_gram117_run0_eq : (box30493_11_gram113_right.bind (run row30493Orientation.signs 23 0x54818492421040318160712031209853215371602150807395638753865376537453825342536352605275325032)) = box30493_11_gram117_run0 := by decide +kernel

private theorem box30493_11_gram117_run : box30493_11_gram113_right.bind (run row30493Orientation.signs 23 0x54818492421040318160712031209853215371602150807395638753865376537453825342536352605275325032) = box30493_11_gram117_run0 :=
  box30493_11_gram117_run0_eq

private def box30493_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram117_run0 0 0 2 3 (88094767335720) false).map Grid.toRows)
private def box30493_11_gram117_left : Option (Grid 12) := box30493_11_gram117_leftRows.map Grid.ofRows
private theorem box30493_11_gram117_left_eq : splitChild? row30493Orientation.signs box30493_11_gram117_run0 0 0 2 3 (88094767335720) false = box30493_11_gram117_left := by decide +kernel

private def box30493_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram117_run0 0 0 2 3 (88094767335720) true).map Grid.toRows)
private def box30493_11_gram117_right : Option (Grid 12) := box30493_11_gram117_rightRows.map Grid.ofRows
private theorem box30493_11_gram117_right_eq : splitChild? row30493Orientation.signs box30493_11_gram117_run0 0 0 2 3 (88094767335720) true = box30493_11_gram117_right := by decide +kernel

private def box30493_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram117_left.bind (run row30493Orientation.signs 32 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b953745343927482439142815471405181607160215081207120749892b6b975b37591756175978380739563b26387538653765382532153635260527532703250323120))).map Grid.toRows)
private def box30493_11_gram118_run0 : Option (Grid 12) := box30493_11_gram118_run0Rows.map Grid.ofRows
private theorem box30493_11_gram118_run0_eq : (box30493_11_gram117_left.bind (run row30493Orientation.signs 32 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b953745343927482439142815471405181607160215081207120749892b6b975b37591756175978380739563b26387538653765382532153635260527532703250323120)) = box30493_11_gram118_run0 := by decide +kernel

private def box30493_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram118_run0.bind (run row30493Orientation.signs 28 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b9537453))).map Grid.toRows)
private def box30493_11_gram118_run32 : Option (Grid 12) := box30493_11_gram118_run32Rows.map Grid.ofRows
private theorem box30493_11_gram118_run32_eq : (box30493_11_gram118_run0.bind (run row30493Orientation.signs 28 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b9537453)) = box30493_11_gram118_run32 := by decide +kernel

private theorem box30493_11_gram118_run : box30493_11_gram117_left.bind (run row30493Orientation.signs 60 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b953745343927482439142815471405181607160215081207120749892b6b975b37591756175978380739563b26387538653765382532153635260527532703250323120) = box30493_11_gram118_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b953745343927482439142815471405181607160215081207120749892b6b975b37591756175978380739563b26387538653765382532153635260527532703250323120 box30493_11_gram118_run0_eq (box30493_11_gram118_run32_eq)

def box30493_11_gram118 : Tree 12 := .close 60 0x731071b531b5b375b194b954b953b4534392b5715471423174b5b375b194b563b453439274915431423174507120312092b69175b953745343927482439142815471405181607160215081207120749892b6b975b37591756175978380739563b26387538653765382532153635260527532703250323120
private theorem box30493_11_gram118_checked : box30493_11_gram118.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram118_run (by decide +kernel)

private def box30493_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram117_right.bind (run row30493Orientation.signs 32 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120928691757493b9539853439154714051b860215071203120b3759175b07574939783807395638753865382532153438263526052983295327532703250323120))).map Grid.toRows)
private def box30493_11_gram119_run0 : Option (Grid 12) := box30493_11_gram119_run0Rows.map Grid.ofRows
private theorem box30493_11_gram119_run0_eq : (box30493_11_gram117_right.bind (run row30493Orientation.signs 32 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120928691757493b9539853439154714051b860215071203120b3759175b07574939783807395638753865382532153438263526052983295327532703250323120)) = box30493_11_gram119_run0 := by decide +kernel

private def box30493_11_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram119_run0.bind (run row30493Orientation.signs 25 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120))).map Grid.toRows)
private def box30493_11_gram119_run32 : Option (Grid 12) := box30493_11_gram119_run32Rows.map Grid.ofRows
private theorem box30493_11_gram119_run32_eq : (box30493_11_gram119_run0.bind (run row30493Orientation.signs 25 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120)) = box30493_11_gram119_run32 := by decide +kernel

private theorem box30493_11_gram119_run : box30493_11_gram117_right.bind (run row30493Orientation.signs 57 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120928691757493b9539853439154714051b860215071203120b3759175b07574939783807395638753865382532153438263526052983295327532703250323120) = box30493_11_gram119_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120928691757493b9539853439154714051b860215071203120b3759175b07574939783807395638753865382532153438263526052983295327532703250323120 box30493_11_gram119_run0_eq (box30493_11_gram119_run32_eq)

def box30493_11_gram119 : Tree 12 := .close 57 0x97549783984254717451425184ba5497429774b571b5b194b45343925471423174b5b4534392749154314231745071203120928691757493b9539853439154714051b860215071203120b3759175b07574939783807395638753865382532153438263526052983295327532703250323120
private theorem box30493_11_gram119_checked : box30493_11_gram119.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram119_run (by decide +kernel)

def box30493_11_gram117 : Tree 12 := .split 23 0x54818492421040318160712031209853215371602150807395638753865376537453825342536352605275325032 2 3 (88094767335720) box30493_11_gram118 box30493_11_gram119
private theorem box30493_11_gram117_checked : box30493_11_gram117.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram117_run box30493_11_gram117_left_eq box30493_11_gram117_right_eq box30493_11_gram118_checked box30493_11_gram119_checked

def box30493_11_gram113 : Tree 12 := .split 2 0x98327032 3 5 (-76887417047270) box30493_11_gram114 box30493_11_gram117
private theorem box30493_11_gram113_checked : box30493_11_gram113.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram112_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram113_run box30493_11_gram113_left_eq box30493_11_gram113_right_eq box30493_11_gram114_checked box30493_11_gram117_checked

private def box30493_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram112_right.bind (run row30493Orientation.signs 4 0x2153983295327032))).map Grid.toRows)
private def box30493_11_gram120_run0 : Option (Grid 12) := box30493_11_gram120_run0Rows.map Grid.ofRows
private theorem box30493_11_gram120_run0_eq : (box30493_11_gram112_right.bind (run row30493Orientation.signs 4 0x2153983295327032)) = box30493_11_gram120_run0 := by decide +kernel

private theorem box30493_11_gram120_run : box30493_11_gram112_right.bind (run row30493Orientation.signs 4 0x2153983295327032) = box30493_11_gram120_run0 :=
  box30493_11_gram120_run0_eq

private def box30493_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram120_run0 0 0 3 5 (-76887417047270) false).map Grid.toRows)
private def box30493_11_gram120_left : Option (Grid 12) := box30493_11_gram120_leftRows.map Grid.ofRows
private theorem box30493_11_gram120_left_eq : splitChild? row30493Orientation.signs box30493_11_gram120_run0 0 0 3 5 (-76887417047270) false = box30493_11_gram120_left := by decide +kernel

private def box30493_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram120_run0 0 0 3 5 (-76887417047270) true).map Grid.toRows)
private def box30493_11_gram120_right : Option (Grid 12) := box30493_11_gram120_rightRows.map Grid.ofRows
private theorem box30493_11_gram120_right_eq : splitChild? row30493Orientation.signs box30493_11_gram120_run0 0 0 3 5 (-76887417047270) true = box30493_11_gram120_right := by decide +kernel

private def box30493_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram120_left.bind (run row30493Orientation.signs 11 0x21534031312042105497745382532153753240313120))).map Grid.toRows)
private def box30493_11_gram121_run0 : Option (Grid 12) := box30493_11_gram121_run0Rows.map Grid.ofRows
private theorem box30493_11_gram121_run0_eq : (box30493_11_gram120_left.bind (run row30493Orientation.signs 11 0x21534031312042105497745382532153753240313120)) = box30493_11_gram121_run0 := by decide +kernel

private theorem box30493_11_gram121_run : box30493_11_gram120_left.bind (run row30493Orientation.signs 11 0x21534031312042105497745382532153753240313120) = box30493_11_gram121_run0 :=
  box30493_11_gram121_run0_eq

private def box30493_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram121_run0 0 0 2 3 (97725351478893) false).map Grid.toRows)
private def box30493_11_gram121_left : Option (Grid 12) := box30493_11_gram121_leftRows.map Grid.ofRows
private theorem box30493_11_gram121_left_eq : splitChild? row30493Orientation.signs box30493_11_gram121_run0 0 0 2 3 (97725351478893) false = box30493_11_gram121_left := by decide +kernel

private def box30493_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram121_run0 0 0 2 3 (97725351478893) true).map Grid.toRows)
private def box30493_11_gram121_right : Option (Grid 12) := box30493_11_gram121_rightRows.map Grid.ofRows
private theorem box30493_11_gram121_right_eq : splitChild? row30493Orientation.signs box30493_11_gram121_run0 0 0 2 3 (97725351478893) true = box30493_11_gram121_right := by decide +kernel

private def box30493_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram121_left.bind (run row30493Orientation.signs 32 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075985374825471405142314031a680b860b56021507120312064104210b07574939783768380739863956387538653825361532153438263526052753270325032))).map Grid.toRows)
private def box30493_11_gram122_run0 : Option (Grid 12) := box30493_11_gram122_run0Rows.map Grid.ofRows
private theorem box30493_11_gram122_run0_eq : (box30493_11_gram121_left.bind (run row30493Orientation.signs 32 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075985374825471405142314031a680b860b56021507120312064104210b07574939783768380739863956387538653825361532153438263526052753270325032)) = box30493_11_gram122_run0 := by decide +kernel

private def box30493_11_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram122_run0.bind (run row30493Orientation.signs 32 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075))).map Grid.toRows)
private def box30493_11_gram122_run32 : Option (Grid 12) := box30493_11_gram122_run32Rows.map Grid.ofRows
private theorem box30493_11_gram122_run32_eq : (box30493_11_gram122_run0.bind (run row30493Orientation.signs 32 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075)) = box30493_11_gram122_run32 := by decide +kernel

private def box30493_11_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram122_run32.bind (run row30493Orientation.signs 32 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b560))).map Grid.toRows)
private def box30493_11_gram122_run64 : Option (Grid 12) := box30493_11_gram122_run64Rows.map Grid.ofRows
private theorem box30493_11_gram122_run64_eq : (box30493_11_gram122_run32.bind (run row30493Orientation.signs 32 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b560)) = box30493_11_gram122_run64 := by decide +kernel

private def box30493_11_gram122_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram122_run64.bind (run row30493Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30493_11_gram122_run96 : Option (Grid 12) := box30493_11_gram122_run96Rows.map Grid.ofRows
private theorem box30493_11_gram122_run96_eq : (box30493_11_gram122_run64.bind (run row30493Orientation.signs 1 0xb1a4)) = box30493_11_gram122_run96 := by decide +kernel

private theorem box30493_11_gram122_run : box30493_11_gram121_left.bind (run row30493Orientation.signs 97 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075985374825471405142314031a680b860b56021507120312064104210b07574939783768380739863956387538653825361532153438263526052753270325032) = box30493_11_gram122_run96 :=
  run_from_eq row30493Orientation.signs 32 65 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075985374825471405142314031a680b860b56021507120312064104210b07574939783768380739863956387538653825361532153438263526052753270325032 box30493_11_gram122_run0_eq (run_from_eq row30493Orientation.signs 32 33 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075 box30493_11_gram122_run32_eq (run_from_eq row30493Orientation.signs 32 1 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b560 box30493_11_gram122_run64_eq (box30493_11_gram122_run96_eq)))

def box30493_11_gram122 : Tree 12 := .close 97 0xb1a4a184b4538492439242815471b1802180b860b5608160861084ba81bab0a8429792b674b5b975b375b1756175b075b1a4a1b3a061a041b4315431b280b860b56081207120312043bab496b975b375b1756175b075b1a4a6b3a1b3b253215343924391b56074507120312064104210a3b8b4969286b975b375b17591756175b075985374825471405142314031a680b860b56021507120312064104210b07574939783768380739863956387538653825361532153438263526052753270325032
private theorem box30493_11_gram122_checked : box30493_11_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram122_run (by decide +kernel)

private def box30493_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram121_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38153b860b560b160b450812071203120a3b8b375b075215354714031b860b56071203120b075749397838073875386538253215343826352605298327532703250323120))).map Grid.toRows)
private def box30493_11_gram123_run0 : Option (Grid 12) := box30493_11_gram123_run0Rows.map Grid.ofRows
private theorem box30493_11_gram123_run0_eq : (box30493_11_gram121_right.bind (run row30493Orientation.signs 32 0x81baa185b175b1a4a5b3a1b38153b860b560b160b450812071203120a3b8b375b075215354714031b860b56071203120b075749397838073875386538253215343826352605298327532703250323120)) = box30493_11_gram123_run0 := by decide +kernel

private def box30493_11_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram123_run0.bind (run row30493Orientation.signs 8 0x81baa185b175b1a4a5b3a1b38153b860))).map Grid.toRows)
private def box30493_11_gram123_run32 : Option (Grid 12) := box30493_11_gram123_run32Rows.map Grid.ofRows
private theorem box30493_11_gram123_run32_eq : (box30493_11_gram123_run0.bind (run row30493Orientation.signs 8 0x81baa185b175b1a4a5b3a1b38153b860)) = box30493_11_gram123_run32 := by decide +kernel

private theorem box30493_11_gram123_run : box30493_11_gram121_right.bind (run row30493Orientation.signs 40 0x81baa185b175b1a4a5b3a1b38153b860b560b160b450812071203120a3b8b375b075215354714031b860b56071203120b075749397838073875386538253215343826352605298327532703250323120) = box30493_11_gram123_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81baa185b175b1a4a5b3a1b38153b860b560b160b450812071203120a3b8b375b075215354714031b860b56071203120b075749397838073875386538253215343826352605298327532703250323120 box30493_11_gram123_run0_eq (box30493_11_gram123_run32_eq)

def box30493_11_gram123 : Tree 12 := .close 40 0x81baa185b175b1a4a5b3a1b38153b860b560b160b450812071203120a3b8b375b075215354714031b860b56071203120b075749397838073875386538253215343826352605298327532703250323120
private theorem box30493_11_gram123_checked : box30493_11_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram123_run (by decide +kernel)

def box30493_11_gram121 : Tree 12 := .split 11 0x21534031312042105497745382532153753240313120 2 3 (97725351478893) box30493_11_gram122 box30493_11_gram123
private theorem box30493_11_gram121_checked : box30493_11_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box30493_11_gram121_run box30493_11_gram121_left_eq box30493_11_gram121_right_eq box30493_11_gram122_checked box30493_11_gram123_checked

private def box30493_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram120_right.bind (run row30493Orientation.signs 32 0xa1b374934382548181204210a3b8b175b8539853815321538492405140318120712031204210b3759783807395638753745382534253b1537153215363527532503240313120))).map Grid.toRows)
private def box30493_11_gram124_run0 : Option (Grid 12) := box30493_11_gram124_run0Rows.map Grid.ofRows
private theorem box30493_11_gram124_run0_eq : (box30493_11_gram120_right.bind (run row30493Orientation.signs 32 0xa1b374934382548181204210a3b8b175b8539853815321538492405140318120712031204210b3759783807395638753745382534253b1537153215363527532503240313120)) = box30493_11_gram124_run0 := by decide +kernel

private def box30493_11_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram124_run0.bind (run row30493Orientation.signs 3 0xa1b374934382))).map Grid.toRows)
private def box30493_11_gram124_run32 : Option (Grid 12) := box30493_11_gram124_run32Rows.map Grid.ofRows
private theorem box30493_11_gram124_run32_eq : (box30493_11_gram124_run0.bind (run row30493Orientation.signs 3 0xa1b374934382)) = box30493_11_gram124_run32 := by decide +kernel

private theorem box30493_11_gram124_run : box30493_11_gram120_right.bind (run row30493Orientation.signs 35 0xa1b374934382548181204210a3b8b175b8539853815321538492405140318120712031204210b3759783807395638753745382534253b1537153215363527532503240313120) = box30493_11_gram124_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0xa1b374934382548181204210a3b8b175b8539853815321538492405140318120712031204210b3759783807395638753745382534253b1537153215363527532503240313120 box30493_11_gram124_run0_eq (box30493_11_gram124_run32_eq)

private def box30493_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram124_run32 0 0 2 3 (97725351478893) false).map Grid.toRows)
private def box30493_11_gram124_left : Option (Grid 12) := box30493_11_gram124_leftRows.map Grid.ofRows
private theorem box30493_11_gram124_left_eq : splitChild? row30493Orientation.signs box30493_11_gram124_run32 0 0 2 3 (97725351478893) false = box30493_11_gram124_left := by decide +kernel

private def box30493_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram124_run32 0 0 2 3 (97725351478893) true).map Grid.toRows)
private def box30493_11_gram124_right : Option (Grid 12) := box30493_11_gram124_rightRows.map Grid.ofRows
private theorem box30493_11_gram124_right_eq : splitChild? row30493Orientation.signs box30493_11_gram124_run32 0 0 2 3 (97725351478893) true = box30493_11_gram124_right := by decide +kernel

private def box30493_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram124_left.bind (run row30493Orientation.signs 32 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475b17591759853215374914051b8607450215071203120b975b3759175b07597837683807398639563875386537153215363526052753270325032543140313120))).map Grid.toRows)
private def box30493_11_gram125_run0 : Option (Grid 12) := box30493_11_gram125_run0Rows.map Grid.ofRows
private theorem box30493_11_gram125_run0_eq : (box30493_11_gram124_left.bind (run row30493Orientation.signs 32 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475b17591759853215374914051b8607450215071203120b975b3759175b07597837683807398639563875386537153215363526052753270325032543140313120)) = box30493_11_gram125_run0 := by decide +kernel

private def box30493_11_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram125_run0.bind (run row30493Orientation.signs 32 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475))).map Grid.toRows)
private def box30493_11_gram125_run32 : Option (Grid 12) := box30493_11_gram125_run32Rows.map Grid.ofRows
private theorem box30493_11_gram125_run32_eq : (box30493_11_gram125_run0.bind (run row30493Orientation.signs 32 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475)) = box30493_11_gram125_run32 := by decide +kernel

private def box30493_11_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram125_run32.bind (run row30493Orientation.signs 1 0x9074))).map Grid.toRows)
private def box30493_11_gram125_run64 : Option (Grid 12) := box30493_11_gram125_run64Rows.map Grid.ofRows
private theorem box30493_11_gram125_run64_eq : (box30493_11_gram125_run32.bind (run row30493Orientation.signs 1 0x9074)) = box30493_11_gram125_run64 := by decide +kernel

private theorem box30493_11_gram125_run : box30493_11_gram124_left.bind (run row30493Orientation.signs 65 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475b17591759853215374914051b8607450215071203120b975b3759175b07597837683807398639563875386537153215363526052753270325032543140313120) = box30493_11_gram125_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475b17591759853215374914051b8607450215071203120b975b3759175b07597837683807398639563875386537153215363526052753270325032543140313120 box30493_11_gram125_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475 box30493_11_gram125_run32_eq (box30493_11_gram125_run64_eq))

def box30493_11_gram125 : Tree 12 := .close 65 0x9074978340529842547174514251405184ba5497429790b674b55471b061b43174b5b1756175b1a4a1b3b453215343927491547171203120421074baa7b89286b475b17591759853215374914051b8607450215071203120b975b3759175b07597837683807398639563875386537153215363526052753270325032543140313120
private theorem box30493_11_gram125_checked : box30493_11_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram125_run (by decide +kernel)

private def box30493_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram124_right.bind (run row30493Orientation.signs 32 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0a680b280b860b560b4507450712031206410b07597837683a083807395638753865376538253615321536352605298329532753270325032a041543140313120))).map Grid.toRows)
private def box30493_11_gram126_run0 : Option (Grid 12) := box30493_11_gram126_run0Rows.map Grid.ofRows
private theorem box30493_11_gram126_run0_eq : (box30493_11_gram124_right.bind (run row30493Orientation.signs 32 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0a680b280b860b560b4507450712031206410b07597837683a083807395638753865376538253615321536352605298329532753270325032a041543140313120)) = box30493_11_gram126_run0 := by decide +kernel

private def box30493_11_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram126_run0.bind (run row30493Orientation.signs 32 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0))).map Grid.toRows)
private def box30493_11_gram126_run32 : Option (Grid 12) := box30493_11_gram126_run32Rows.map Grid.ofRows
private theorem box30493_11_gram126_run32_eq : (box30493_11_gram126_run0.bind (run row30493Orientation.signs 32 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0)) = box30493_11_gram126_run32 := by decide +kernel

private def box30493_11_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram126_run32.bind (run row30493Orientation.signs 32 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0))).map Grid.toRows)
private def box30493_11_gram126_run64 : Option (Grid 12) := box30493_11_gram126_run64Rows.map Grid.ofRows
private theorem box30493_11_gram126_run64_eq : (box30493_11_gram126_run32.bind (run row30493Orientation.signs 32 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0)) = box30493_11_gram126_run64 := by decide +kernel

private def box30493_11_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram126_run64.bind (run row30493Orientation.signs 7 0x71b5b1a4a184b583b45384924392))).map Grid.toRows)
private def box30493_11_gram126_run96 : Option (Grid 12) := box30493_11_gram126_run96Rows.map Grid.ofRows
private theorem box30493_11_gram126_run96_eq : (box30493_11_gram126_run64.bind (run row30493Orientation.signs 7 0x71b5b1a4a184b583b45384924392)) = box30493_11_gram126_run96 := by decide +kernel

private theorem box30493_11_gram126_run : box30493_11_gram124_right.bind (run row30493Orientation.signs 103 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0a680b280b860b560b4507450712031206410b07597837683a083807395638753865376538253615321536352605298329532753270325032a041543140313120) = box30493_11_gram126_run96 :=
  run_from_eq row30493Orientation.signs 32 71 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0a680b280b860b560b4507450712031206410b07597837683a083807395638753865376538253615321536352605298329532753270325032a041543140313120 box30493_11_gram126_run0_eq (run_from_eq row30493Orientation.signs 32 39 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0 box30493_11_gram126_run32_eq (run_from_eq row30493Orientation.signs 32 7 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0 box30493_11_gram126_run64_eq (box30493_11_gram126_run96_eq)))

def box30493_11_gram126 : Tree 12 := .close 103 0x71b5b1a4a184b583b453849243929842713284b142815471b8a0b1802180b860b56071203120b81081bab0a8429792b674b5b975b375b175b075b1a4a1b3b45381532153439274915471a061a6b0b280b860b5607450812071203120421074baa3b8a0b8a08792b6b496a076b975b375b1759175b075b1a49853b253615321535471a761a0614051a0414031a6b0a680b280b860b560b4507450712031206410b07597837683a083807395638753865376538253615321536352605298329532753270325032a041543140313120
private theorem box30493_11_gram126_checked : box30493_11_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram126_run (by decide +kernel)

def box30493_11_gram124 : Tree 12 := .split 35 0xa1b374934382548181204210a3b8b175b8539853815321538492405140318120712031204210b3759783807395638753745382534253b1537153215363527532503240313120 2 3 (97725351478893) box30493_11_gram125 box30493_11_gram126
private theorem box30493_11_gram124_checked : box30493_11_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram124_run box30493_11_gram124_left_eq box30493_11_gram124_right_eq box30493_11_gram125_checked box30493_11_gram126_checked

def box30493_11_gram120 : Tree 12 := .split 4 0x2153983295327032 3 5 (-76887417047270) box30493_11_gram121 box30493_11_gram124
private theorem box30493_11_gram120_checked : box30493_11_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram112_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram120_run box30493_11_gram120_left_eq box30493_11_gram120_right_eq box30493_11_gram121_checked box30493_11_gram124_checked

def box30493_11_gram112 : Tree 12 := .split 2 0x87208253 2 3 (92910059407307) box30493_11_gram113 box30493_11_gram120
theorem box30493_11_gram112_checked : box30493_11_gram112.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram112_run box30493_11_gram112_left_eq box30493_11_gram112_right_eq box30493_11_gram113_checked box30493_11_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
