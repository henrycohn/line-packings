module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box11.Bounds

/-! # Gram checks for row 11986 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11986_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram52_right.bind (run row11986Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box11986_11_gram62_run0 : Option (Grid 12) := box11986_11_gram62_run0Rows.map Grid.ofRows
private theorem box11986_11_gram62_run0_eq : (box11986_11_gram52_right.bind (run row11986Orientation.signs 1 0xb0a8)) = box11986_11_gram62_run0 := by decide +kernel

private theorem box11986_11_gram62_run : box11986_11_gram52_right.bind (run row11986Orientation.signs 1 0xb0a8) = box11986_11_gram62_run0 :=
  box11986_11_gram62_run0_eq

private def box11986_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram62_run0 0 0 0 5 (136948164337796) false).map Grid.toRows)
private def box11986_11_gram62_left : Option (Grid 12) := box11986_11_gram62_leftRows.map Grid.ofRows
private theorem box11986_11_gram62_left_eq : splitChild? row11986Orientation.signs box11986_11_gram62_run0 0 0 0 5 (136948164337796) false = box11986_11_gram62_left := by decide +kernel

private def box11986_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram62_run0 0 0 0 5 (136948164337796) true).map Grid.toRows)
private def box11986_11_gram62_right : Option (Grid 12) := box11986_11_gram62_rightRows.map Grid.ofRows
private theorem box11986_11_gram62_right_eq : splitChild? row11986Orientation.signs box11986_11_gram62_run0 0 0 0 5 (136948164337796) true = box11986_11_gram62_right := by decide +kernel

private def box11986_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram62_left.bind (run row11986Orientation.signs 32 0x54ba40a54031b480431054ba84534031b480431040a584534031431054ba40a54031b480431054ba40a584534031b480431054ba40a54031b480431054ba84534031b480431084534031431040314310403143104031431040a54031))).map Grid.toRows)
private def box11986_11_gram63_run0 : Option (Grid 12) := box11986_11_gram63_run0Rows.map Grid.ofRows
private theorem box11986_11_gram63_run0_eq : (box11986_11_gram62_left.bind (run row11986Orientation.signs 32 0x54ba40a54031b480431054ba84534031b480431040a584534031431054ba40a54031b480431054ba40a584534031b480431054ba40a54031b480431054ba84534031b480431084534031431040314310403143104031431040a54031)) = box11986_11_gram63_run0 := by decide +kernel

private def box11986_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram63_run0.bind (run row11986Orientation.signs 14 0x54ba40a54031b480431054ba84534031b480431040a5845340314310))).map Grid.toRows)
private def box11986_11_gram63_run32 : Option (Grid 12) := box11986_11_gram63_run32Rows.map Grid.ofRows
private theorem box11986_11_gram63_run32_eq : (box11986_11_gram63_run0.bind (run row11986Orientation.signs 14 0x54ba40a54031b480431054ba84534031b480431040a5845340314310)) = box11986_11_gram63_run32 := by decide +kernel

private theorem box11986_11_gram63_run : box11986_11_gram62_left.bind (run row11986Orientation.signs 46 0x54ba40a54031b480431054ba84534031b480431040a584534031431054ba40a54031b480431054ba40a584534031b480431054ba40a54031b480431054ba84534031b480431084534031431040314310403143104031431040a54031) = box11986_11_gram63_run32 :=
  run_from_eq row11986Orientation.signs 32 14 0x54ba40a54031b480431054ba84534031b480431040a584534031431054ba40a54031b480431054ba40a584534031b480431054ba40a54031b480431054ba84534031b480431084534031431040314310403143104031431040a54031 box11986_11_gram63_run0_eq (box11986_11_gram63_run32_eq)

private def box11986_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram63_run32 0 0 0 10 (190173842058640) false).map Grid.toRows)
private def box11986_11_gram63_left : Option (Grid 12) := box11986_11_gram63_leftRows.map Grid.ofRows
private theorem box11986_11_gram63_left_eq : splitChild? row11986Orientation.signs box11986_11_gram63_run32 0 0 0 10 (190173842058640) false = box11986_11_gram63_left := by decide +kernel

private def box11986_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_11_gram63_run32 0 0 0 10 (190173842058640) true).map Grid.toRows)
private def box11986_11_gram63_right : Option (Grid 12) := box11986_11_gram63_rightRows.map Grid.ofRows
private theorem box11986_11_gram63_right_eq : splitChild? row11986Orientation.signs box11986_11_gram63_run32 0 0 0 10 (190173842058640) true = box11986_11_gram63_right := by decide +kernel

private def box11986_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram63_left.bind (run row11986Orientation.signs 32 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043403151a0b480a1408140a310431084ba40a5a15454a38453403151a0b480a310431040a5a15454a3748384534031a3104310b0a840a5403154a051a0a1504310))).map Grid.toRows)
private def box11986_11_gram64_run0 : Option (Grid 12) := box11986_11_gram64_run0Rows.map Grid.ofRows
private theorem box11986_11_gram64_run0_eq : (box11986_11_gram63_left.bind (run row11986Orientation.signs 32 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043403151a0b480a1408140a310431084ba40a5a15454a38453403151a0b480a310431040a5a15454a3748384534031a3104310b0a840a5403154a051a0a1504310)) = box11986_11_gram64_run0 := by decide +kernel

private def box11986_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram64_run0.bind (run row11986Orientation.signs 32 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043))).map Grid.toRows)
private def box11986_11_gram64_run32 : Option (Grid 12) := box11986_11_gram64_run32Rows.map Grid.ofRows
private theorem box11986_11_gram64_run32_eq : (box11986_11_gram64_run0.bind (run row11986Orientation.signs 32 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043)) = box11986_11_gram64_run32 := by decide +kernel

private def box11986_11_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram64_run32.bind (run row11986Orientation.signs 3 0x74b07410b0a8))).map Grid.toRows)
private def box11986_11_gram64_run64 : Option (Grid 12) := box11986_11_gram64_run64Rows.map Grid.ofRows
private theorem box11986_11_gram64_run64_eq : (box11986_11_gram64_run32.bind (run row11986Orientation.signs 3 0x74b07410b0a8)) = box11986_11_gram64_run64 := by decide +kernel

private theorem box11986_11_gram64_run : box11986_11_gram63_left.bind (run row11986Orientation.signs 67 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043403151a0b480a1408140a310431084ba40a5a15454a38453403151a0b480a310431040a5a15454a3748384534031a3104310b0a840a5403154a051a0a1504310) = box11986_11_gram64_run64 :=
  run_from_eq row11986Orientation.signs 32 35 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043403151a0b480a1408140a310431084ba40a5a15454a38453403151a0b480a310431040a5a15454a3748384534031a3104310b0a840a5403154a051a0a1504310 box11986_11_gram64_run0_eq (run_from_eq row11986Orientation.signs 32 3 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043 box11986_11_gram64_run32_eq (box11986_11_gram64_run64_eq))

def box11986_11_gram64 : Tree 12 := .close 67 0x74b07410b0a840a550a4b074b05454a371837083745381538043b5714031b52121a0a250a340a1405140b120431074bab0a840a5b1a450a4a15454a3a7837183518381538043403151a0b480a1408140a310431084ba40a5a15454a38453403151a0b480a310431040a5a15454a3748384534031a3104310b0a840a5403154a051a0a1504310
private theorem box11986_11_gram64_checked : box11986_11_gram64.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box11986_11_gram64_run (by decide +kernel)

private def box11986_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram63_right.bind (run row11986Orientation.signs 25 0x40a550a454834031431084ba40a554a354834031b480431084ba40a58453403154a0b480a3104310b0a840a54031a1504310))).map Grid.toRows)
private def box11986_11_gram65_run0 : Option (Grid 12) := box11986_11_gram65_run0Rows.map Grid.ofRows
private theorem box11986_11_gram65_run0_eq : (box11986_11_gram63_right.bind (run row11986Orientation.signs 25 0x40a550a454834031431084ba40a554a354834031b480431084ba40a58453403154a0b480a3104310b0a840a54031a1504310)) = box11986_11_gram65_run0 := by decide +kernel

private theorem box11986_11_gram65_run : box11986_11_gram63_right.bind (run row11986Orientation.signs 25 0x40a550a454834031431084ba40a554a354834031b480431084ba40a58453403154a0b480a3104310b0a840a54031a1504310) = box11986_11_gram65_run0 :=
  box11986_11_gram65_run0_eq

def box11986_11_gram65 : Tree 12 := .close 25 0x40a550a454834031431084ba40a554a354834031b480431084ba40a58453403154a0b480a3104310b0a840a54031a1504310
private theorem box11986_11_gram65_checked : box11986_11_gram65.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram65_run (by decide +kernel)

def box11986_11_gram63 : Tree 12 := .split 46 0x54ba40a54031b480431054ba84534031b480431040a584534031431054ba40a54031b480431054ba40a584534031b480431054ba40a54031b480431054ba84534031b480431084534031431040314310403143104031431040a54031 0 10 (190173842058640) box11986_11_gram64 box11986_11_gram65
private theorem box11986_11_gram63_checked : box11986_11_gram63.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box11986_11_gram63_run box11986_11_gram63_left_eq box11986_11_gram63_right_eq box11986_11_gram64_checked box11986_11_gram65_checked

private def box11986_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_11_gram62_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_11_gram66_run0 : Option (Grid 12) := box11986_11_gram66_run0Rows.map Grid.ofRows
private theorem box11986_11_gram66_run0_eq : (box11986_11_gram62_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_11_gram66_run0 := by decide +kernel

private theorem box11986_11_gram66_run : box11986_11_gram62_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_11_gram66_run0 :=
  box11986_11_gram66_run0_eq

def box11986_11_gram66 : Tree 12 := .close 1 0x5130
private theorem box11986_11_gram66_checked : box11986_11_gram66.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box11986_11_gram66_run (by decide +kernel)

def box11986_11_gram62 : Tree 12 := .split 1 0xb0a8 0 5 (136948164337796) box11986_11_gram63 box11986_11_gram66
theorem box11986_11_gram62_checked : box11986_11_gram62.checkToFrom row11986Orientation.signs (fun _ => false) box11986_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box11986_11_gram62_run box11986_11_gram62_left_eq box11986_11_gram62_right_eq box11986_11_gram63_checked box11986_11_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
