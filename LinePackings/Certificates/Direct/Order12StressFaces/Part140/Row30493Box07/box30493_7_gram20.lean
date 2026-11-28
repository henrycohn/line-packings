module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram19_left.bind (run row30493Orientation.signs 19 0x7032327070323270703232707032327070323270703232707032327070323270879298327032))).map Grid.toRows)
private def box30493_7_gram20_run0 : Option (Grid 12) := box30493_7_gram20_run0Rows.map Grid.ofRows
private theorem box30493_7_gram20_run0_eq : (box30493_7_gram19_left.bind (run row30493Orientation.signs 19 0x7032327070323270703232707032327070323270703232707032327070323270879298327032)) = box30493_7_gram20_run0 := by decide +kernel

private theorem box30493_7_gram20_run : box30493_7_gram19_left.bind (run row30493Orientation.signs 19 0x7032327070323270703232707032327070323270703232707032327070323270879298327032) = box30493_7_gram20_run0 :=
  box30493_7_gram20_run0_eq

private def box30493_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram20_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box30493_7_gram20_left : Option (Grid 12) := box30493_7_gram20_leftRows.map Grid.ofRows
private theorem box30493_7_gram20_left_eq : splitChild? row30493Orientation.signs box30493_7_gram20_run0 0 0 3 5 (-67545793703079) false = box30493_7_gram20_left := by decide +kernel

private def box30493_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram20_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box30493_7_gram20_right : Option (Grid 12) := box30493_7_gram20_rightRows.map Grid.ofRows
private theorem box30493_7_gram20_right_eq : splitChild? row30493Orientation.signs box30493_7_gram20_run0 0 0 3 5 (-67545793703079) true = box30493_7_gram20_right := by decide +kernel

private def box30493_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram20_left.bind (run row30493Orientation.signs 4 0x9732327070323270))).map Grid.toRows)
private def box30493_7_gram21_run0 : Option (Grid 12) := box30493_7_gram21_run0Rows.map Grid.ofRows
private theorem box30493_7_gram21_run0_eq : (box30493_7_gram20_left.bind (run row30493Orientation.signs 4 0x9732327070323270)) = box30493_7_gram21_run0 := by decide +kernel

private theorem box30493_7_gram21_run : box30493_7_gram20_left.bind (run row30493Orientation.signs 4 0x9732327070323270) = box30493_7_gram21_run0 :=
  box30493_7_gram21_run0_eq

private def box30493_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram21_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
private def box30493_7_gram21_left : Option (Grid 12) := box30493_7_gram21_leftRows.map Grid.ofRows
private theorem box30493_7_gram21_left_eq : splitChild? row30493Orientation.signs box30493_7_gram21_run0 0 0 3 5 (-90745389818229) false = box30493_7_gram21_left := by decide +kernel

private def box30493_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram21_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
private def box30493_7_gram21_right : Option (Grid 12) := box30493_7_gram21_rightRows.map Grid.ofRows
private theorem box30493_7_gram21_right_eq : splitChild? row30493Orientation.signs box30493_7_gram21_run0 0 0 3 5 (-90745389818229) true = box30493_7_gram21_right := by decide +kernel

private def box30493_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram21_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032))).map Grid.toRows)
private def box30493_7_gram22_run0 : Option (Grid 12) := box30493_7_gram22_run0Rows.map Grid.ofRows
private theorem box30493_7_gram22_run0_eq : (box30493_7_gram21_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032)) = box30493_7_gram22_run0 := by decide +kernel

private theorem box30493_7_gram22_run : box30493_7_gram21_left.bind (run row30493Orientation.signs 12 0xb860865071208073983287322150b0758253605275325032) = box30493_7_gram22_run0 :=
  box30493_7_gram22_run0_eq

private def box30493_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram22_run0 0 0 3 5 (-102345187875804) false).map Grid.toRows)
private def box30493_7_gram22_left : Option (Grid 12) := box30493_7_gram22_leftRows.map Grid.ofRows
private theorem box30493_7_gram22_left_eq : splitChild? row30493Orientation.signs box30493_7_gram22_run0 0 0 3 5 (-102345187875804) false = box30493_7_gram22_left := by decide +kernel

private def box30493_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram22_run0 0 0 3 5 (-102345187875804) true).map Grid.toRows)
private def box30493_7_gram22_right : Option (Grid 12) := box30493_7_gram22_rightRows.map Grid.ofRows
private theorem box30493_7_gram22_right_eq : splitChild? row30493Orientation.signs box30493_7_gram22_run0 0 0 3 5 (-102345187875804) true = box30493_7_gram22_right := by decide +kernel

private def box30493_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram22_left.bind (run row30493Orientation.signs 32 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_7_gram23_run0 : Option (Grid 12) := box30493_7_gram23_run0Rows.map Grid.ofRows
private theorem box30493_7_gram23_run0_eq : (box30493_7_gram22_left.bind (run row30493Orientation.signs 32 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032)) = box30493_7_gram23_run0 := by decide +kernel

private def box30493_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram23_run0.bind (run row30493Orientation.signs 32 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286))).map Grid.toRows)
private def box30493_7_gram23_run32 : Option (Grid 12) := box30493_7_gram23_run32Rows.map Grid.ofRows
private theorem box30493_7_gram23_run32_eq : (box30493_7_gram23_run0.bind (run row30493Orientation.signs 32 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286)) = box30493_7_gram23_run32 := by decide +kernel

private def box30493_7_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram23_run32.bind (run row30493Orientation.signs 8 0xa1848173a14384a28492a3924392a982))).map Grid.toRows)
private def box30493_7_gram23_run64 : Option (Grid 12) := box30493_7_gram23_run64Rows.map Grid.ofRows
private theorem box30493_7_gram23_run64_eq : (box30493_7_gram23_run32.bind (run row30493Orientation.signs 8 0xa1848173a14384a28492a3924392a982)) = box30493_7_gram23_run64 := by decide +kernel

private theorem box30493_7_gram23_run : box30493_7_gram22_left.bind (run row30493Orientation.signs 72 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032) = box30493_7_gram23_run64 :=
  run_from_eq row30493Orientation.signs 32 40 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032 box30493_7_gram23_run0_eq (run_from_eq row30493Orientation.signs 32 8 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286 box30493_7_gram23_run32_eq (box30493_7_gram23_run64_eq))

def box30493_7_gram23 : Tree 12 := .close 72 0xa1848173a14384a28492a3924392a982a3824382a9429832a281a2314231318084ba81ba9286a185b175a5b3a2b3a283817343929832b4314231b860b560b16081608650b230712031204210a3b89286b276b3756175b075807398328732763243914031b860b5608650765021507120928691753175b075807398639563875386538253215363526052953275325032
private theorem box30493_7_gram23_checked : box30493_7_gram23.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram23_run (by decide +kernel)

private def box30493_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram22_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382b16031209286b37591756175b075a2b3a283985397327632b560765071502150a3b8b8969286b975b375b07598639563b2638653825363526052953275325032))).map Grid.toRows)
private def box30493_7_gram24_run0 : Option (Grid 12) := box30493_7_gram24_run0Rows.map Grid.ofRows
private theorem box30493_7_gram24_run0_eq : (box30493_7_gram22_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382b16031209286b37591756175b075a2b3a283985397327632b560765071502150a3b8b8969286b975b375b07598639563b2638653825363526052953275325032)) = box30493_7_gram24_run0 := by decide +kernel

private def box30493_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram24_run0.bind (run row30493Orientation.signs 4 0xa194a1b3a982a382))).map Grid.toRows)
private def box30493_7_gram24_run32 : Option (Grid 12) := box30493_7_gram24_run32Rows.map Grid.ofRows
private theorem box30493_7_gram24_run32_eq : (box30493_7_gram24_run0.bind (run row30493Orientation.signs 4 0xa194a1b3a982a382)) = box30493_7_gram24_run32 := by decide +kernel

private theorem box30493_7_gram24_run : box30493_7_gram22_right.bind (run row30493Orientation.signs 36 0xa194a1b3a982a382b16031209286b37591756175b075a2b3a283985397327632b560765071502150a3b8b8969286b975b375b07598639563b2638653825363526052953275325032) = box30493_7_gram24_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xa194a1b3a982a382b16031209286b37591756175b075a2b3a283985397327632b560765071502150a3b8b8969286b975b375b07598639563b2638653825363526052953275325032 box30493_7_gram24_run0_eq (box30493_7_gram24_run32_eq)

def box30493_7_gram24 : Tree 12 := .close 36 0xa194a1b3a982a382b16031209286b37591756175b075a2b3a283985397327632b560765071502150a3b8b8969286b975b375b07598639563b2638653825363526052953275325032
private theorem box30493_7_gram24_checked : box30493_7_gram24.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram24_run (by decide +kernel)

def box30493_7_gram22 : Tree 12 := .split 12 0xb860865071208073983287322150b0758253605275325032 3 5 (-102345187875804) box30493_7_gram23 box30493_7_gram24
private theorem box30493_7_gram22_checked : box30493_7_gram22.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram22_run box30493_7_gram22_left_eq box30493_7_gram22_right_eq box30493_7_gram23_checked box30493_7_gram24_checked

private def box30493_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram21_right.bind (run row30493Orientation.signs 13 0x71607120b3759832873221507630956382536352605275325032))).map Grid.toRows)
private def box30493_7_gram25_run0 : Option (Grid 12) := box30493_7_gram25_run0Rows.map Grid.ofRows
private theorem box30493_7_gram25_run0_eq : (box30493_7_gram21_right.bind (run row30493Orientation.signs 13 0x71607120b3759832873221507630956382536352605275325032)) = box30493_7_gram25_run0 := by decide +kernel

private theorem box30493_7_gram25_run : box30493_7_gram21_right.bind (run row30493Orientation.signs 13 0x71607120b3759832873221507630956382536352605275325032) = box30493_7_gram25_run0 :=
  box30493_7_gram25_run0_eq

private def box30493_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram25_run0 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box30493_7_gram25_left : Option (Grid 12) := box30493_7_gram25_leftRows.map Grid.ofRows
private theorem box30493_7_gram25_left_eq : splitChild? row30493Orientation.signs box30493_7_gram25_run0 0 0 3 5 (-79145591760654) false = box30493_7_gram25_left := by decide +kernel

private def box30493_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram25_run0 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box30493_7_gram25_right : Option (Grid 12) := box30493_7_gram25_rightRows.map Grid.ofRows
private theorem box30493_7_gram25_right_eq : splitChild? row30493Orientation.signs box30493_7_gram25_run0 0 0 3 5 (-79145591760654) true = box30493_7_gram25_right := by decide +kernel

private def box30493_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram25_left.bind (run row30493Orientation.signs 19 0xa194a1b3a982a38291753175a2b3a2839853a3b8b896b1759563b263b953b853865382536352))).map Grid.toRows)
private def box30493_7_gram26_run0 : Option (Grid 12) := box30493_7_gram26_run0Rows.map Grid.ofRows
private theorem box30493_7_gram26_run0_eq : (box30493_7_gram25_left.bind (run row30493Orientation.signs 19 0xa194a1b3a982a38291753175a2b3a2839853a3b8b896b1759563b263b953b853865382536352)) = box30493_7_gram26_run0 := by decide +kernel

private theorem box30493_7_gram26_run : box30493_7_gram25_left.bind (run row30493Orientation.signs 19 0xa194a1b3a982a38291753175a2b3a2839853a3b8b896b1759563b263b953b853865382536352) = box30493_7_gram26_run0 :=
  box30493_7_gram26_run0_eq

def box30493_7_gram26 : Tree 12 := .close 19 0xa194a1b3a982a38291753175a2b3a2839853a3b8b896b1759563b263b953b853865382536352
private theorem box30493_7_gram26_checked : box30493_7_gram26.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram26_run (by decide +kernel)

private def box30493_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram25_right.bind (run row30493Orientation.signs 32 0x8031312081bab175a194a1b3b832b1608160716031602150a3b8b896b375b17591756175317576838073b5639563b063b953b853975387538653b253825363526052953275325032))).map Grid.toRows)
private def box30493_7_gram27_run0 : Option (Grid 12) := box30493_7_gram27_run0Rows.map Grid.ofRows
private theorem box30493_7_gram27_run0_eq : (box30493_7_gram25_right.bind (run row30493Orientation.signs 32 0x8031312081bab175a194a1b3b832b1608160716031602150a3b8b896b375b17591756175317576838073b5639563b063b953b853975387538653b253825363526052953275325032)) = box30493_7_gram27_run0 := by decide +kernel

private def box30493_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram27_run0.bind (run row30493Orientation.signs 4 0x8031312081bab175))).map Grid.toRows)
private def box30493_7_gram27_run32 : Option (Grid 12) := box30493_7_gram27_run32Rows.map Grid.ofRows
private theorem box30493_7_gram27_run32_eq : (box30493_7_gram27_run0.bind (run row30493Orientation.signs 4 0x8031312081bab175)) = box30493_7_gram27_run32 := by decide +kernel

private theorem box30493_7_gram27_run : box30493_7_gram25_right.bind (run row30493Orientation.signs 36 0x8031312081bab175a194a1b3b832b1608160716031602150a3b8b896b375b17591756175317576838073b5639563b063b953b853975387538653b253825363526052953275325032) = box30493_7_gram27_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x8031312081bab175a194a1b3b832b1608160716031602150a3b8b896b375b17591756175317576838073b5639563b063b953b853975387538653b253825363526052953275325032 box30493_7_gram27_run0_eq (box30493_7_gram27_run32_eq)

def box30493_7_gram27 : Tree 12 := .close 36 0x8031312081bab175a194a1b3b832b1608160716031602150a3b8b896b375b17591756175317576838073b5639563b063b953b853975387538653b253825363526052953275325032
private theorem box30493_7_gram27_checked : box30493_7_gram27.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram27_run (by decide +kernel)

def box30493_7_gram25 : Tree 12 := .split 13 0x71607120b3759832873221507630956382536352605275325032 3 5 (-79145591760654) box30493_7_gram26 box30493_7_gram27
private theorem box30493_7_gram25_checked : box30493_7_gram25.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram25_run box30493_7_gram25_left_eq box30493_7_gram25_right_eq box30493_7_gram26_checked box30493_7_gram27_checked

def box30493_7_gram21 : Tree 12 := .split 4 0x9732327070323270 3 5 (-90745389818229) box30493_7_gram22 box30493_7_gram25
private theorem box30493_7_gram21_checked : box30493_7_gram21.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram21_run box30493_7_gram21_left_eq box30493_7_gram21_right_eq box30493_7_gram22_checked box30493_7_gram25_checked

private def box30493_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram20_right.bind (run row30493Orientation.signs 32 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b8539753865363526052953275327032503271602150762053b692b676b563b5b9756175b365b563635260527632b5329532753250323270716053b6b365768395835073b563b263b3626352873270323270))).map Grid.toRows)
private def box30493_7_gram28_run0 : Option (Grid 12) := box30493_7_gram28_run0Rows.map Grid.ofRows
private theorem box30493_7_gram28_run0_eq : (box30493_7_gram20_right.bind (run row30493Orientation.signs 32 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b8539753865363526052953275327032503271602150762053b692b676b563b5b9756175b365b563635260527632b5329532753250323270716053b6b365768395835073b563b263b3626352873270323270)) = box30493_7_gram28_run0 := by decide +kernel

private def box30493_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram28_run0.bind (run row30493Orientation.signs 32 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b85397538653635260529532753270325032))).map Grid.toRows)
private def box30493_7_gram28_run32 : Option (Grid 12) := box30493_7_gram28_run32Rows.map Grid.ofRows
private theorem box30493_7_gram28_run32_eq : (box30493_7_gram28_run0.bind (run row30493Orientation.signs 32 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b85397538653635260529532753270325032)) = box30493_7_gram28_run32 := by decide +kernel

private def box30493_7_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram28_run32.bind (run row30493Orientation.signs 8 0x861081baa1b786b5b175a194a7b38173))).map Grid.toRows)
private def box30493_7_gram28_run64 : Option (Grid 12) := box30493_7_gram28_run64Rows.map Grid.ofRows
private theorem box30493_7_gram28_run64_eq : (box30493_7_gram28_run32.bind (run row30493Orientation.signs 8 0x861081baa1b786b5b175a194a7b38173)) = box30493_7_gram28_run64 := by decide +kernel

private theorem box30493_7_gram28_run : box30493_7_gram20_right.bind (run row30493Orientation.signs 72 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b8539753865363526052953275327032503271602150762053b692b676b563b5b9756175b365b563635260527632b5329532753250323270716053b6b365768395835073b563b263b3626352873270323270) = box30493_7_gram28_run64 :=
  run_from_eq row30493Orientation.signs 32 40 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b8539753865363526052953275327032503271602150762053b692b676b563b5b9756175b365b563635260527632b5329532753250323270716053b6b365768395835073b563b263b3626352873270323270 box30493_7_gram28_run0_eq (run_from_eq row30493Orientation.signs 32 8 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b85397538653635260529532753270325032 box30493_7_gram28_run32_eq (box30493_7_gram28_run64_eq))

def box30493_7_gram28 : Tree 12 := .close 72 0x861081baa1b786b5b175a194a7b381738073b563b853875363526052b5327532503232707160316076203120a3b853b676b563b591756175b865b365b563b8539753865363526052953275327032503271602150762053b692b676b563b5b9756175b365b563635260527632b5329532753250323270716053b6b365768395835073b563b263b3626352873270323270
private theorem box30493_7_gram28_checked : box30493_7_gram28.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram28_run (by decide +kernel)

def box30493_7_gram20 : Tree 12 := .split 19 0x7032327070323270703232707032327070323270703232707032327070323270879298327032 3 5 (-67545793703079) box30493_7_gram21 box30493_7_gram28
theorem box30493_7_gram20_checked : box30493_7_gram20.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram20_run box30493_7_gram20_left_eq box30493_7_gram20_right_eq box30493_7_gram21_checked box30493_7_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
