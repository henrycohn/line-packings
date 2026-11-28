module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram231_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_13_gram245_run0 : Option (Grid 12) := box21995_13_gram245_run0Rows.map Grid.ofRows
private theorem box21995_13_gram245_run0_eq : (box21995_13_gram231_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_13_gram245_run0 := by decide +kernel

private theorem box21995_13_gram245_run : box21995_13_gram231_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_13_gram245_run0 :=
  box21995_13_gram245_run0_eq

private def box21995_13_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram245_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram245_left : Option (Grid 12) := box21995_13_gram245_leftRows.map Grid.ofRows
private theorem box21995_13_gram245_left_eq : splitChild? row21995Orientation.signs box21995_13_gram245_run0 0 0 0 5 (192848810022344) false = box21995_13_gram245_left := by decide +kernel

private def box21995_13_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram245_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram245_right : Option (Grid 12) := box21995_13_gram245_rightRows.map Grid.ofRows
private theorem box21995_13_gram245_right_eq : splitChild? row21995Orientation.signs box21995_13_gram245_run0 0 0 0 5 (192848810022344) true = box21995_13_gram245_right := by decide +kernel

private def box21995_13_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram245_left.bind (run row21995Orientation.signs 7 0x7532703232107385805321505310))).map Grid.toRows)
private def box21995_13_gram246_run0 : Option (Grid 12) := box21995_13_gram246_run0Rows.map Grid.ofRows
private theorem box21995_13_gram246_run0_eq : (box21995_13_gram245_left.bind (run row21995Orientation.signs 7 0x7532703232107385805321505310)) = box21995_13_gram246_run0 := by decide +kernel

private theorem box21995_13_gram246_run : box21995_13_gram245_left.bind (run row21995Orientation.signs 7 0x7532703232107385805321505310) = box21995_13_gram246_run0 :=
  box21995_13_gram246_run0_eq

private def box21995_13_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram246_run0 0 0 1 11 (101533950601876) false).map Grid.toRows)
private def box21995_13_gram246_left : Option (Grid 12) := box21995_13_gram246_leftRows.map Grid.ofRows
private theorem box21995_13_gram246_left_eq : splitChild? row21995Orientation.signs box21995_13_gram246_run0 0 0 1 11 (101533950601876) false = box21995_13_gram246_left := by decide +kernel

private def box21995_13_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram246_run0 0 0 1 11 (101533950601876) true).map Grid.toRows)
private def box21995_13_gram246_right : Option (Grid 12) := box21995_13_gram246_rightRows.map Grid.ofRows
private theorem box21995_13_gram246_right_eq : splitChild? row21995Orientation.signs box21995_13_gram246_run0 0 0 1 11 (101533950601876) true = box21995_13_gram246_right := by decide +kernel

private def box21995_13_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram246_left.bind (run row21995Orientation.signs 12 0xb690a3b8738598b382b39083b31098b3a8b2b351b251b051))).map Grid.toRows)
private def box21995_13_gram247_run0 : Option (Grid 12) := box21995_13_gram247_run0Rows.map Grid.ofRows
private theorem box21995_13_gram247_run0_eq : (box21995_13_gram246_left.bind (run row21995Orientation.signs 12 0xb690a3b8738598b382b39083b31098b3a8b2b351b251b051)) = box21995_13_gram247_run0 := by decide +kernel

private theorem box21995_13_gram247_run : box21995_13_gram246_left.bind (run row21995Orientation.signs 12 0xb690a3b8738598b382b39083b31098b3a8b2b351b251b051) = box21995_13_gram247_run0 :=
  box21995_13_gram247_run0_eq

private def box21995_13_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram247_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram247_left : Option (Grid 12) := box21995_13_gram247_leftRows.map Grid.ofRows
private theorem box21995_13_gram247_left_eq : splitChild? row21995Orientation.signs box21995_13_gram247_run0 0 0 0 5 (190163614053472) false = box21995_13_gram247_left := by decide +kernel

private def box21995_13_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram247_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram247_right : Option (Grid 12) := box21995_13_gram247_rightRows.map Grid.ofRows
private theorem box21995_13_gram247_right_eq : splitChild? row21995Orientation.signs box21995_13_gram247_run0 0 0 0 5 (190163614053472) true = box21995_13_gram247_right := by decide +kernel

private def box21995_13_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram247_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a164a06480b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram248_run0 : Option (Grid 12) := box21995_13_gram248_run0Rows.map Grid.ofRows
private theorem box21995_13_gram248_run0_eq : (box21995_13_gram247_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a164a06480b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram248_run0 := by decide +kernel

private def box21995_13_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram248_run0.bind (run row21995Orientation.signs 8 0xa7b1b7a1b751a1b071baa087a164a064))).map Grid.toRows)
private def box21995_13_gram248_run32 : Option (Grid 12) := box21995_13_gram248_run32Rows.map Grid.ofRows
private theorem box21995_13_gram248_run32_eq : (box21995_13_gram248_run0.bind (run row21995Orientation.signs 8 0xa7b1b7a1b751a1b071baa087a164a064)) = box21995_13_gram248_run32 := by decide +kernel

private theorem box21995_13_gram248_run : box21995_13_gram247_left.bind (run row21995Orientation.signs 40 0xa7b1b7a1b751a1b071baa087a164a06480b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram248_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa7b1b7a1b751a1b071baa087a164a06480b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram248_run0_eq (box21995_13_gram248_run32_eq)

def box21995_13_gram248 : Tree 12 := .close 40 0xa7b1b7a1b751a1b071baa087a164a06480b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram248_checked : box21995_13_gram248.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram247_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram248_run (by decide +kernel)

private def box21995_13_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram247_right.bind (run row21995Orientation.signs 30 0xa072a2b1a0b1a27171baa164a2b361b2a6b0a1b0b690b7207120a087a1b5a5b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram249_run0 : Option (Grid 12) := box21995_13_gram249_run0Rows.map Grid.ofRows
private theorem box21995_13_gram249_run0_eq : (box21995_13_gram247_right.bind (run row21995Orientation.signs 30 0xa072a2b1a0b1a27171baa164a2b361b2a6b0a1b0b690b7207120a087a1b5a5b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram249_run0 := by decide +kernel

private theorem box21995_13_gram249_run : box21995_13_gram247_right.bind (run row21995Orientation.signs 30 0xa072a2b1a0b1a27171baa164a2b361b2a6b0a1b0b690b7207120a087a1b5a5b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram249_run0 :=
  box21995_13_gram249_run0_eq

def box21995_13_gram249 : Tree 12 := .close 30 0xa072a2b1a0b1a27171baa164a2b361b2a6b0a1b0b690b7207120a087a1b5a5b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram249_checked : box21995_13_gram249.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram247_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram249_run (by decide +kernel)

def box21995_13_gram247 : Tree 12 := .split 12 0xb690a3b8738598b382b39083b31098b3a8b2b351b251b051 0 5 (190163614053472) box21995_13_gram248 box21995_13_gram249
private theorem box21995_13_gram247_checked : box21995_13_gram247.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram246_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram247_run box21995_13_gram247_left_eq box21995_13_gram247_right_eq box21995_13_gram248_checked box21995_13_gram249_checked

private def box21995_13_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram246_right.bind (run row21995Orientation.signs 7 0xb690908398b382b3b310b251b051))).map Grid.toRows)
private def box21995_13_gram250_run0 : Option (Grid 12) := box21995_13_gram250_run0Rows.map Grid.ofRows
private theorem box21995_13_gram250_run0_eq : (box21995_13_gram246_right.bind (run row21995Orientation.signs 7 0xb690908398b382b3b310b251b051)) = box21995_13_gram250_run0 := by decide +kernel

private theorem box21995_13_gram250_run : box21995_13_gram246_right.bind (run row21995Orientation.signs 7 0xb690908398b382b3b310b251b051) = box21995_13_gram250_run0 :=
  box21995_13_gram250_run0_eq

private def box21995_13_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram250_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram250_left : Option (Grid 12) := box21995_13_gram250_leftRows.map Grid.ofRows
private theorem box21995_13_gram250_left_eq : splitChild? row21995Orientation.signs box21995_13_gram250_run0 0 0 0 5 (190163614053472) false = box21995_13_gram250_left := by decide +kernel

private def box21995_13_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram250_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram250_right : Option (Grid 12) := box21995_13_gram250_rightRows.map Grid.ofRows
private theorem box21995_13_gram250_right_eq : splitChild? row21995Orientation.signs box21995_13_gram250_run0 0 0 0 5 (190163614053472) true = box21995_13_gram250_right := by decide +kernel

private def box21995_13_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram250_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa087a164a064a2b3a8b261b2a6b0b690b7207120a3b8a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram251_run0 : Option (Grid 12) := box21995_13_gram251_run0Rows.map Grid.ofRows
private theorem box21995_13_gram251_run0_eq : (box21995_13_gram250_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa087a164a064a2b3a8b261b2a6b0b690b7207120a3b8a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram251_run0 := by decide +kernel

private def box21995_13_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram251_run0.bind (run row21995Orientation.signs 1 0xa072))).map Grid.toRows)
private def box21995_13_gram251_run32 : Option (Grid 12) := box21995_13_gram251_run32Rows.map Grid.ofRows
private theorem box21995_13_gram251_run32_eq : (box21995_13_gram251_run0.bind (run row21995Orientation.signs 1 0xa072)) = box21995_13_gram251_run32 := by decide +kernel

private theorem box21995_13_gram251_run : box21995_13_gram250_left.bind (run row21995Orientation.signs 33 0xa072a2b1a0b1a271a1b071baa087a164a064a2b3a8b261b2a6b0b690b7207120a3b8a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram251_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa072a2b1a0b1a271a1b071baa087a164a064a2b3a8b261b2a6b0b690b7207120a3b8a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram251_run0_eq (box21995_13_gram251_run32_eq)

def box21995_13_gram251 : Tree 12 := .close 33 0xa072a2b1a0b1a271a1b071baa087a164a064a2b3a8b261b2a6b0b690b7207120a3b8a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram251_checked : box21995_13_gram251.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram250_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram251_run (by decide +kernel)

private def box21995_13_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram250_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa087a164a064a2b361b2b7627052b7327532a6b0b69071203210a3b8a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram252_run0 : Option (Grid 12) := box21995_13_gram252_run0Rows.map Grid.ofRows
private theorem box21995_13_gram252_run0_eq : (box21995_13_gram250_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa087a164a064a2b361b2b7627052b7327532a6b0b69071203210a3b8a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram252_run0 := by decide +kernel

private def box21995_13_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram252_run0.bind (run row21995Orientation.signs 5 0xa072a2b1a0b1a271a1b0))).map Grid.toRows)
private def box21995_13_gram252_run32 : Option (Grid 12) := box21995_13_gram252_run32Rows.map Grid.ofRows
private theorem box21995_13_gram252_run32_eq : (box21995_13_gram252_run0.bind (run row21995Orientation.signs 5 0xa072a2b1a0b1a271a1b0)) = box21995_13_gram252_run32 := by decide +kernel

private theorem box21995_13_gram252_run : box21995_13_gram250_right.bind (run row21995Orientation.signs 37 0xa072a2b1a0b1a271a1b071baa087a164a064a2b361b2b7627052b7327532a6b0b69071203210a3b8a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram252_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa072a2b1a0b1a271a1b071baa087a164a064a2b361b2b7627052b7327532a6b0b69071203210a3b8a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram252_run0_eq (box21995_13_gram252_run32_eq)

def box21995_13_gram252 : Tree 12 := .close 37 0xa072a2b1a0b1a271a1b071baa087a164a064a2b361b2b7627052b7327532a6b0b69071203210a3b8a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram252_checked : box21995_13_gram252.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram250_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram252_run (by decide +kernel)

def box21995_13_gram250 : Tree 12 := .split 7 0xb690908398b382b3b310b251b051 0 5 (190163614053472) box21995_13_gram251 box21995_13_gram252
private theorem box21995_13_gram250_checked : box21995_13_gram250.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram246_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram250_run box21995_13_gram250_left_eq box21995_13_gram250_right_eq box21995_13_gram251_checked box21995_13_gram252_checked

def box21995_13_gram246 : Tree 12 := .split 7 0x7532703232107385805321505310 1 11 (101533950601876) box21995_13_gram247 box21995_13_gram250
private theorem box21995_13_gram246_checked : box21995_13_gram246.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram245_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram246_run box21995_13_gram246_left_eq box21995_13_gram246_right_eq box21995_13_gram247_checked box21995_13_gram250_checked

private def box21995_13_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram245_right.bind (run row21995Orientation.signs 7 0xb690908380537032325021505310))).map Grid.toRows)
private def box21995_13_gram253_run0 : Option (Grid 12) := box21995_13_gram253_run0Rows.map Grid.ofRows
private theorem box21995_13_gram253_run0_eq : (box21995_13_gram245_right.bind (run row21995Orientation.signs 7 0xb690908380537032325021505310)) = box21995_13_gram253_run0 := by decide +kernel

private theorem box21995_13_gram253_run : box21995_13_gram245_right.bind (run row21995Orientation.signs 7 0xb690908380537032325021505310) = box21995_13_gram253_run0 :=
  box21995_13_gram253_run0_eq

private def box21995_13_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram253_run0 0 0 1 11 (101533950601876) false).map Grid.toRows)
private def box21995_13_gram253_left : Option (Grid 12) := box21995_13_gram253_leftRows.map Grid.ofRows
private theorem box21995_13_gram253_left_eq : splitChild? row21995Orientation.signs box21995_13_gram253_run0 0 0 1 11 (101533950601876) false = box21995_13_gram253_left := by decide +kernel

private def box21995_13_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram253_run0 0 0 1 11 (101533950601876) true).map Grid.toRows)
private def box21995_13_gram253_right : Option (Grid 12) := box21995_13_gram253_rightRows.map Grid.ofRows
private theorem box21995_13_gram253_right_eq : splitChild? row21995Orientation.signs box21995_13_gram253_run0 0 0 1 11 (101533950601876) true = box21995_13_gram253_right := by decide +kernel

private def box21995_13_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram253_left.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0b460a1648153a6b085b1a0b140b1b460a16461b2a6b0a1b0b690a0b390838153a3b8a1b598b3a5b360b27652b690b310a3b8a8b265b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_13_gram254_run0 : Option (Grid 12) := box21995_13_gram254_run0Rows.map Grid.ofRows
private theorem box21995_13_gram254_run0_eq : (box21995_13_gram253_left.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0b460a1648153a6b085b1a0b140b1b460a16461b2a6b0a1b0b690a0b390838153a3b8a1b598b3a5b360b27652b690b310a3b8a8b265b2a0b285b1b351b251b051)) = box21995_13_gram254_run0 := by decide +kernel

private def box21995_13_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram254_run0.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0))).map Grid.toRows)
private def box21995_13_gram254_run32 : Option (Grid 12) := box21995_13_gram254_run32Rows.map Grid.ofRows
private theorem box21995_13_gram254_run32_eq : (box21995_13_gram254_run0.bind (run row21995Orientation.signs 32 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0)) = box21995_13_gram254_run32 := by decide +kernel

private def box21995_13_gram254_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram254_run32.bind (run row21995Orientation.signs 5 0xa0b140b1b4a0b460a164))).map Grid.toRows)
private def box21995_13_gram254_run64 : Option (Grid 12) := box21995_13_gram254_run64Rows.map Grid.ofRows
private theorem box21995_13_gram254_run64_eq : (box21995_13_gram254_run32.bind (run row21995Orientation.signs 5 0xa0b140b1b4a0b460a164)) = box21995_13_gram254_run64 := by decide +kernel

private theorem box21995_13_gram254_run : box21995_13_gram253_left.bind (run row21995Orientation.signs 69 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0b460a1648153a6b085b1a0b140b1b460a16461b2a6b0a1b0b690a0b390838153a3b8a1b598b3a5b360b27652b690b310a3b8a8b265b2a0b285b1b351b251b051) = box21995_13_gram254_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0b460a1648153a6b085b1a0b140b1b460a16461b2a6b0a1b0b690a0b390838153a3b8a1b598b3a5b360b27652b690b310a3b8a8b265b2a0b285b1b351b251b051 box21995_13_gram254_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0 box21995_13_gram254_run32_eq (box21995_13_gram254_run64_eq))

private def box21995_13_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram254_run64 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram254_left : Option (Grid 12) := box21995_13_gram254_leftRows.map Grid.ofRows
private theorem box21995_13_gram254_left_eq : splitChild? row21995Orientation.signs box21995_13_gram254_run64 0 0 0 5 (195534005991215) false = box21995_13_gram254_left := by decide +kernel

private def box21995_13_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram254_run64 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram254_right : Option (Grid 12) := box21995_13_gram254_rightRows.map Grid.ofRows
private theorem box21995_13_gram254_right_eq : splitChild? row21995Orientation.signs box21995_13_gram254_run64 0 0 0 5 (195534005991215) true = box21995_13_gram254_right := by decide +kernel

private def box21995_13_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram254_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0b4a0b690b4909460712071baa16461b260b2b762b732a132a2b1a0b140b1b251b051a6b0a3b0b4a0b46032502150))).map Grid.toRows)
private def box21995_13_gram255_run0 : Option (Grid 12) := box21995_13_gram255_run0Rows.map Grid.ofRows
private theorem box21995_13_gram255_run0_eq : (box21995_13_gram254_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0b4a0b690b4909460712071baa16461b260b2b762b732a132a2b1a0b140b1b251b051a6b0a3b0b4a0b46032502150)) = box21995_13_gram255_run0 := by decide +kernel

private def box21995_13_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram255_run0.bind (run row21995Orientation.signs 1 0xa064))).map Grid.toRows)
private def box21995_13_gram255_run32 : Option (Grid 12) := box21995_13_gram255_run32Rows.map Grid.ofRows
private theorem box21995_13_gram255_run32_eq : (box21995_13_gram255_run0.bind (run row21995Orientation.signs 1 0xa064)) = box21995_13_gram255_run32 := by decide +kernel

private theorem box21995_13_gram255_run : box21995_13_gram254_left.bind (run row21995Orientation.signs 33 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0b4a0b690b4909460712071baa16461b260b2b762b732a132a2b1a0b140b1b251b051a6b0a3b0b4a0b46032502150) = box21995_13_gram255_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0b4a0b690b4909460712071baa16461b260b2b762b732a132a2b1a0b140b1b251b051a6b0a3b0b4a0b46032502150 box21995_13_gram255_run0_eq (box21995_13_gram255_run32_eq)

def box21995_13_gram255 : Tree 12 := .close 33 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0b4a0b690b4909460712071baa16461b260b2b762b732a132a2b1a0b140b1b251b051a6b0a3b0b4a0b46032502150
private theorem box21995_13_gram255_checked : box21995_13_gram255.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram254_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram255_run (by decide +kernel)

private def box21995_13_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram254_right.bind (run row21995Orientation.signs 32 0x9064908360a2a072a642a2b142b1a0b140b1a27194b0b4a0b4909460712071baa1b8a2874296a16498b392b382b3a0b390838153805361b260b2b762b73240b1b351b251b051a6b094b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_13_gram256_run0 : Option (Grid 12) := box21995_13_gram256_run0Rows.map Grid.ofRows
private theorem box21995_13_gram256_run0_eq : (box21995_13_gram254_right.bind (run row21995Orientation.signs 32 0x9064908360a2a072a642a2b142b1a0b140b1a27194b0b4a0b4909460712071baa1b8a2874296a16498b392b382b3a0b390838153805361b260b2b762b73240b1b351b251b051a6b094b0b4a0b460325021505310)) = box21995_13_gram256_run0 := by decide +kernel

private def box21995_13_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram256_run0.bind (run row21995Orientation.signs 10 0x9064908360a2a072a642a2b142b1a0b140b1a271))).map Grid.toRows)
private def box21995_13_gram256_run32 : Option (Grid 12) := box21995_13_gram256_run32Rows.map Grid.ofRows
private theorem box21995_13_gram256_run32_eq : (box21995_13_gram256_run0.bind (run row21995Orientation.signs 10 0x9064908360a2a072a642a2b142b1a0b140b1a271)) = box21995_13_gram256_run32 := by decide +kernel

private theorem box21995_13_gram256_run : box21995_13_gram254_right.bind (run row21995Orientation.signs 42 0x9064908360a2a072a642a2b142b1a0b140b1a27194b0b4a0b4909460712071baa1b8a2874296a16498b392b382b3a0b390838153805361b260b2b762b73240b1b351b251b051a6b094b0b4a0b460325021505310) = box21995_13_gram256_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x9064908360a2a072a642a2b142b1a0b140b1a27194b0b4a0b4909460712071baa1b8a2874296a16498b392b382b3a0b390838153805361b260b2b762b73240b1b351b251b051a6b094b0b4a0b460325021505310 box21995_13_gram256_run0_eq (box21995_13_gram256_run32_eq)

def box21995_13_gram256 : Tree 12 := .close 42 0x9064908360a2a072a642a2b142b1a0b140b1a27194b0b4a0b4909460712071baa1b8a2874296a16498b392b382b3a0b390838153805361b260b2b762b73240b1b351b251b051a6b094b0b4a0b460325021505310
private theorem box21995_13_gram256_checked : box21995_13_gram256.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram254_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram256_run (by decide +kernel)

def box21995_13_gram254 : Tree 12 := .split 69 0xa0b140b1b4a0b460a164a0b340b1a6b0b4a0b460a3b87385a89385b140b1a3b0b4a0a0b3815385b1a0b140b1b4a0b460a3b8a164a893815385b140b1a3b0b4a0a690b460a0b140b1b4a0b460a1648153a6b085b1a0b140b1b460a16461b2a6b0a1b0b690a0b390838153a3b8a1b598b3a5b360b27652b690b310a3b8a8b265b2a0b285b1b351b251b051 0 5 (195534005991215) box21995_13_gram255 box21995_13_gram256
private theorem box21995_13_gram254_checked : box21995_13_gram254.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram253_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram254_run box21995_13_gram254_left_eq box21995_13_gram254_right_eq box21995_13_gram255_checked box21995_13_gram256_checked

private def box21995_13_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram253_right.bind (run row21995Orientation.signs 25 0x40b1b46040b1b690a3b884939083a8b2435143b0b4609460738598b385b382b360b254b140b1b690b460b31060b2b251b051))).map Grid.toRows)
private def box21995_13_gram257_run0 : Option (Grid 12) := box21995_13_gram257_run0Rows.map Grid.ofRows
private theorem box21995_13_gram257_run0_eq : (box21995_13_gram253_right.bind (run row21995Orientation.signs 25 0x40b1b46040b1b690a3b884939083a8b2435143b0b4609460738598b385b382b360b254b140b1b690b460b31060b2b251b051)) = box21995_13_gram257_run0 := by decide +kernel

private theorem box21995_13_gram257_run : box21995_13_gram253_right.bind (run row21995Orientation.signs 25 0x40b1b46040b1b690a3b884939083a8b2435143b0b4609460738598b385b382b360b254b140b1b690b460b31060b2b251b051) = box21995_13_gram257_run0 :=
  box21995_13_gram257_run0_eq

private def box21995_13_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram257_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram257_left : Option (Grid 12) := box21995_13_gram257_leftRows.map Grid.ofRows
private theorem box21995_13_gram257_left_eq : splitChild? row21995Orientation.signs box21995_13_gram257_run0 0 0 0 5 (195534005991215) false = box21995_13_gram257_left := by decide +kernel

private def box21995_13_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram257_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram257_right : Option (Grid 12) := box21995_13_gram257_rightRows.map Grid.ofRows
private theorem box21995_13_gram257_right_eq : splitChild? row21995Orientation.signs box21995_13_gram257_run0 0 0 0 5 (195534005991215) true = box21995_13_gram257_right := by decide +kernel

private def box21995_13_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram257_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491a6b091b0b4a0b690b490946081307120321084baa087738598b385b3a2b380b39083825381538053a8b2a0b260b2705275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram258_run0 : Option (Grid 12) := box21995_13_gram258_run0Rows.map Grid.ofRows
private theorem box21995_13_gram258_run0_eq : (box21995_13_gram257_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491a6b091b0b4a0b690b490946081307120321084baa087738598b385b3a2b380b39083825381538053a8b2a0b260b2705275327032b351b251b051325021505310)) = box21995_13_gram258_run0 := by decide +kernel

private def box21995_13_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram258_run0.bind (run row21995Orientation.signs 28 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491))).map Grid.toRows)
private def box21995_13_gram258_run32 : Option (Grid 12) := box21995_13_gram258_run32Rows.map Grid.ofRows
private theorem box21995_13_gram258_run32_eq : (box21995_13_gram258_run0.bind (run row21995Orientation.signs 28 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491)) = box21995_13_gram258_run32 := by decide +kernel

private theorem box21995_13_gram258_run : box21995_13_gram257_left.bind (run row21995Orientation.signs 60 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491a6b091b0b4a0b690b490946081307120321084baa087738598b385b3a2b380b39083825381538053a8b2a0b260b2705275327032b351b251b051325021505310) = box21995_13_gram258_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491a6b091b0b4a0b690b490946081307120321084baa087738598b385b3a2b380b39083825381538053a8b2a0b260b2705275327032b351b251b051325021505310 box21995_13_gram258_run0_eq (box21995_13_gram258_run32_eq)

def box21995_13_gram258 : Tree 12 := .close 60 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b46071baa087a094a164a06461b2b7627052a842b732753284b142b140b18491a6b091b0b4a0b690b490946081307120321084baa087738598b385b3a2b380b39083825381538053a8b2a0b260b2705275327032b351b251b051325021505310
private theorem box21995_13_gram258_checked : box21995_13_gram258.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram257_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram258_run (by decide +kernel)

private def box21995_13_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram257_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram259_run0 : Option (Grid 12) := box21995_13_gram259_run0Rows.map Grid.ofRows
private theorem box21995_13_gram259_run0_eq : (box21995_13_gram257_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_13_gram259_run0 := by decide +kernel

private def box21995_13_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram259_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0))).map Grid.toRows)
private def box21995_13_gram259_run32 : Option (Grid 12) := box21995_13_gram259_run32Rows.map Grid.ofRows
private theorem box21995_13_gram259_run32_eq : (box21995_13_gram259_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0)) = box21995_13_gram259_run32 := by decide +kernel

private def box21995_13_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram259_run32.bind (run row21995Orientation.signs 4 0xa06460a2a072a642))).map Grid.toRows)
private def box21995_13_gram259_run64 : Option (Grid 12) := box21995_13_gram259_run64Rows.map Grid.ofRows
private theorem box21995_13_gram259_run64_eq : (box21995_13_gram259_run32.bind (run row21995Orientation.signs 4 0xa06460a2a072a642)) = box21995_13_gram259_run64 := by decide +kernel

private theorem box21995_13_gram259_run : box21995_13_gram257_right.bind (run row21995Orientation.signs 68 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_13_gram259_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_13_gram259_run0_eq (run_from_eq row21995Orientation.signs 32 4 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0 box21995_13_gram259_run32_eq (box21995_13_gram259_run64_eq))

def box21995_13_gram259 : Tree 12 := .close 68 0xa06460a2a072a642a2b142b1a0b140b1a271b4a0a690b46071baa1b8a187a087a094a164a06480b39083815361b260b2b7627052a842b7327532713284b142b140b18491a6b091b0b4a0b690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_13_gram259_checked : box21995_13_gram259.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram257_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram259_run (by decide +kernel)

def box21995_13_gram257 : Tree 12 := .split 25 0x40b1b46040b1b690a3b884939083a8b2435143b0b4609460738598b385b382b360b254b140b1b690b460b31060b2b251b051 0 5 (195534005991215) box21995_13_gram258 box21995_13_gram259
private theorem box21995_13_gram257_checked : box21995_13_gram257.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram253_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram257_run box21995_13_gram257_left_eq box21995_13_gram257_right_eq box21995_13_gram258_checked box21995_13_gram259_checked

def box21995_13_gram253 : Tree 12 := .split 7 0xb690908380537032325021505310 1 11 (101533950601876) box21995_13_gram254 box21995_13_gram257
private theorem box21995_13_gram253_checked : box21995_13_gram253.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram245_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram253_run box21995_13_gram253_left_eq box21995_13_gram253_right_eq box21995_13_gram254_checked box21995_13_gram257_checked

def box21995_13_gram245 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192848810022344) box21995_13_gram246 box21995_13_gram253
theorem box21995_13_gram245_checked : box21995_13_gram245.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram231_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram245_run box21995_13_gram245_left_eq box21995_13_gram245_right_eq box21995_13_gram246_checked box21995_13_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
