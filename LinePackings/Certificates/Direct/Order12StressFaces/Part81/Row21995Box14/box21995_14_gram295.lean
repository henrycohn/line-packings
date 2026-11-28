module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram279_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_14_gram295_run0 : Option (Grid 12) := box21995_14_gram295_run0Rows.map Grid.ofRows
private theorem box21995_14_gram295_run0_eq : (box21995_14_gram279_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_14_gram295_run0 := by decide +kernel

private theorem box21995_14_gram295_run : box21995_14_gram279_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_14_gram295_run0 :=
  box21995_14_gram295_run0_eq

private def box21995_14_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram295_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram295_left : Option (Grid 12) := box21995_14_gram295_leftRows.map Grid.ofRows
private theorem box21995_14_gram295_left_eq : splitChild? row21995Orientation.signs box21995_14_gram295_run0 0 0 0 5 (193216745072153) false = box21995_14_gram295_left := by decide +kernel

private def box21995_14_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram295_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram295_right : Option (Grid 12) := box21995_14_gram295_rightRows.map Grid.ofRows
private theorem box21995_14_gram295_right_eq : splitChild? row21995Orientation.signs box21995_14_gram295_run0 0 0 0 5 (193216745072153) true = box21995_14_gram295_right := by decide +kernel

private def box21995_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram295_left.bind (run row21995Orientation.signs 5 0x70323210805321505310))).map Grid.toRows)
private def box21995_14_gram296_run0 : Option (Grid 12) := box21995_14_gram296_run0Rows.map Grid.ofRows
private theorem box21995_14_gram296_run0_eq : (box21995_14_gram295_left.bind (run row21995Orientation.signs 5 0x70323210805321505310)) = box21995_14_gram296_run0 := by decide +kernel

private theorem box21995_14_gram296_run : box21995_14_gram295_left.bind (run row21995Orientation.signs 5 0x70323210805321505310) = box21995_14_gram296_run0 :=
  box21995_14_gram296_run0_eq

private def box21995_14_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram296_run0 0 0 1 11 (101764291530658) false).map Grid.toRows)
private def box21995_14_gram296_left : Option (Grid 12) := box21995_14_gram296_leftRows.map Grid.ofRows
private theorem box21995_14_gram296_left_eq : splitChild? row21995Orientation.signs box21995_14_gram296_run0 0 0 1 11 (101764291530658) false = box21995_14_gram296_left := by decide +kernel

private def box21995_14_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram296_run0 0 0 1 11 (101764291530658) true).map Grid.toRows)
private def box21995_14_gram296_right : Option (Grid 12) := box21995_14_gram296_rightRows.map Grid.ofRows
private theorem box21995_14_gram296_right_eq : splitChild? row21995Orientation.signs box21995_14_gram296_run0 0 0 1 11 (101764291530658) true = box21995_14_gram296_right := by decide +kernel

private def box21995_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram296_left.bind (run row21995Orientation.signs 11 0xb690a3b8738598b382b3a8b260b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram297_run0 : Option (Grid 12) := box21995_14_gram297_run0Rows.map Grid.ofRows
private theorem box21995_14_gram297_run0_eq : (box21995_14_gram296_left.bind (run row21995Orientation.signs 11 0xb690a3b8738598b382b3a8b260b2b690b310b251b051)) = box21995_14_gram297_run0 := by decide +kernel

private theorem box21995_14_gram297_run : box21995_14_gram296_left.bind (run row21995Orientation.signs 11 0xb690a3b8738598b382b3a8b260b2b690b310b251b051) = box21995_14_gram297_run0 :=
  box21995_14_gram297_run0_eq

private def box21995_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram297_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram297_left : Option (Grid 12) := box21995_14_gram297_leftRows.map Grid.ofRows
private theorem box21995_14_gram297_left_eq : splitChild? row21995Orientation.signs box21995_14_gram297_run0 0 0 0 5 (190531298960428) false = box21995_14_gram297_left := by decide +kernel

private def box21995_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram297_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram297_right : Option (Grid 12) := box21995_14_gram297_rightRows.map Grid.ofRows
private theorem box21995_14_gram297_right_eq : splitChild? row21995Orientation.signs box21995_14_gram297_run0 0 0 0 5 (190531298960428) true = box21995_14_gram297_right := by decide +kernel

private def box21995_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram297_left.bind (run row21995Orientation.signs 32 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b261b260b27052b732753240b1a6b0b690b490b46094607120b310a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram298_run0 : Option (Grid 12) := box21995_14_gram298_run0Rows.map Grid.ofRows
private theorem box21995_14_gram298_run0_eq : (box21995_14_gram297_left.bind (run row21995Orientation.signs 32 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b261b260b27052b732753240b1a6b0b690b490b46094607120b310a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram298_run0 := by decide +kernel

private def box21995_14_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram298_run0.bind (run row21995Orientation.signs 22 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b2))).map Grid.toRows)
private def box21995_14_gram298_run32 : Option (Grid 12) := box21995_14_gram298_run32Rows.map Grid.ofRows
private theorem box21995_14_gram298_run32_eq : (box21995_14_gram298_run0.bind (run row21995Orientation.signs 22 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b2)) = box21995_14_gram298_run32 := by decide +kernel

private theorem box21995_14_gram298_run : box21995_14_gram297_left.bind (run row21995Orientation.signs 54 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b261b260b27052b732753240b1a6b0b690b490b46094607120b310a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram298_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b261b260b27052b732753240b1a6b0b690b490b46094607120b310a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram298_run0_eq (box21995_14_gram298_run32_eq)

def box21995_14_gram298 : Tree 12 := .close 54 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a064a2b380b3908382538153a8b261b260b27052b732753240b1a6b0b690b490b46094607120b310a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram298_checked : box21995_14_gram298.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram297_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram298_run (by decide +kernel)

private def box21995_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram297_right.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0a1b0b4a0b690b49094607120b3103210a087a1b5738598b3a5b385b3a2b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram299_run0 : Option (Grid 12) := box21995_14_gram299_run0Rows.map Grid.ofRows
private theorem box21995_14_gram299_run0_eq : (box21995_14_gram297_right.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0a1b0b4a0b690b49094607120b3103210a087a1b5738598b3a5b385b3a2b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram299_run0 := by decide +kernel

private def box21995_14_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram299_run0.bind (run row21995Orientation.signs 29 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0))).map Grid.toRows)
private def box21995_14_gram299_run32 : Option (Grid 12) := box21995_14_gram299_run32Rows.map Grid.ofRows
private theorem box21995_14_gram299_run32_eq : (box21995_14_gram299_run0.bind (run row21995Orientation.signs 29 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0)) = box21995_14_gram299_run32 := by decide +kernel

private theorem box21995_14_gram299_run : box21995_14_gram297_right.bind (run row21995Orientation.signs 61 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0a1b0b4a0b690b49094607120b3103210a087a1b5738598b3a5b385b3a2b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram299_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0a1b0b4a0b690b49094607120b3103210a087a1b5738598b3a5b385b3a2b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_14_gram299_run0_eq (box21995_14_gram299_run32_eq)

def box21995_14_gram299 : Tree 12 := .close 61 0x21a7a287a16461b2a8b1a2b1a821a6b0b69071baa1b8a8b7a087a164a06480b390838153a8b261b260b2b76276527052b7327532813240b1a6b0a1b0b4a0b690b49094607120b3103210a087a1b5738598b3a5b385b3a2b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram299_checked : box21995_14_gram299.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram297_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram299_run (by decide +kernel)

def box21995_14_gram297 : Tree 12 := .split 11 0xb690a3b8738598b382b3a8b260b2b690b310b251b051 0 5 (190531298960428) box21995_14_gram298 box21995_14_gram299
private theorem box21995_14_gram297_checked : box21995_14_gram297.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram296_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram297_run box21995_14_gram297_left_eq box21995_14_gram297_right_eq box21995_14_gram298_checked box21995_14_gram299_checked

private def box21995_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram296_right.bind (run row21995Orientation.signs 8 0xb6909083738598b382b3b310b251b051))).map Grid.toRows)
private def box21995_14_gram300_run0 : Option (Grid 12) := box21995_14_gram300_run0Rows.map Grid.ofRows
private theorem box21995_14_gram300_run0_eq : (box21995_14_gram296_right.bind (run row21995Orientation.signs 8 0xb6909083738598b382b3b310b251b051)) = box21995_14_gram300_run0 := by decide +kernel

private theorem box21995_14_gram300_run : box21995_14_gram296_right.bind (run row21995Orientation.signs 8 0xb6909083738598b382b3b310b251b051) = box21995_14_gram300_run0 :=
  box21995_14_gram300_run0_eq

private def box21995_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram300_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram300_left : Option (Grid 12) := box21995_14_gram300_leftRows.map Grid.ofRows
private theorem box21995_14_gram300_left_eq : splitChild? row21995Orientation.signs box21995_14_gram300_run0 0 0 0 5 (190531298960428) false = box21995_14_gram300_left := by decide +kernel

private def box21995_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram300_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram300_right : Option (Grid 12) := box21995_14_gram300_rightRows.map Grid.ofRows
private theorem box21995_14_gram300_right_eq : splitChild? row21995Orientation.signs box21995_14_gram300_run0 0 0 0 5 (190531298960428) true = box21995_14_gram300_right := by decide +kernel

private def box21995_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram300_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06480b390838153a8b261b260b240b1a6b0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram301_run0 : Option (Grid 12) := box21995_14_gram301_run0Rows.map Grid.ofRows
private theorem box21995_14_gram301_run0_eq : (box21995_14_gram300_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06480b390838153a8b261b260b240b1a6b0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram301_run0 := by decide +kernel

private def box21995_14_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram301_run0.bind (run row21995Orientation.signs 15 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164))).map Grid.toRows)
private def box21995_14_gram301_run32 : Option (Grid 12) := box21995_14_gram301_run32Rows.map Grid.ofRows
private theorem box21995_14_gram301_run32_eq : (box21995_14_gram301_run0.bind (run row21995Orientation.signs 15 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164)) = box21995_14_gram301_run32 := by decide +kernel

private theorem box21995_14_gram301_run : box21995_14_gram300_left.bind (run row21995Orientation.signs 47 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06480b390838153a8b261b260b240b1a6b0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram301_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06480b390838153a8b261b260b240b1a6b0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram301_run0_eq (box21995_14_gram301_run32_eq)

def box21995_14_gram301 : Tree 12 := .close 47 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06480b390838153a8b261b260b240b1a6b0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram301_checked : box21995_14_gram301.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram300_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram301_run (by decide +kernel)

private def box21995_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram300_right.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b261b260b270527532813240b1a6b0b690b460b7207120b3103210a087738598b382b380b3908382538053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram302_run0 : Option (Grid 12) := box21995_14_gram302_run0Rows.map Grid.ofRows
private theorem box21995_14_gram302_run0_eq : (box21995_14_gram300_right.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b261b260b270527532813240b1a6b0b690b460b7207120b3103210a087738598b382b380b3908382538053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram302_run0 := by decide +kernel

private def box21995_14_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram302_run0.bind (run row21995Orientation.signs 22 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b2))).map Grid.toRows)
private def box21995_14_gram302_run32 : Option (Grid 12) := box21995_14_gram302_run32Rows.map Grid.ofRows
private theorem box21995_14_gram302_run32_eq : (box21995_14_gram302_run0.bind (run row21995Orientation.signs 22 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b2)) = box21995_14_gram302_run32 := by decide +kernel

private theorem box21995_14_gram302_run : box21995_14_gram300_right.bind (run row21995Orientation.signs 54 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b261b260b270527532813240b1a6b0b690b460b7207120b3103210a087738598b382b380b3908382538053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram302_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b261b260b270527532813240b1a6b0b690b460b7207120b3103210a087738598b382b380b3908382538053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram302_run0_eq (box21995_14_gram302_run32_eq)

def box21995_14_gram302 : Tree 12 := .close 54 0x21a7a287a187a16461b28132a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06482b380b390838253a8b261b260b270527532813240b1a6b0b690b460b7207120b3103210a087738598b382b380b3908382538053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram302_checked : box21995_14_gram302.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram300_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram302_run (by decide +kernel)

def box21995_14_gram300 : Tree 12 := .split 8 0xb6909083738598b382b3b310b251b051 0 5 (190531298960428) box21995_14_gram301 box21995_14_gram302
private theorem box21995_14_gram300_checked : box21995_14_gram300.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram296_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram300_run box21995_14_gram300_left_eq box21995_14_gram300_right_eq box21995_14_gram301_checked box21995_14_gram302_checked

def box21995_14_gram296 : Tree 12 := .split 5 0x70323210805321505310 1 11 (101764291530658) box21995_14_gram297 box21995_14_gram300
private theorem box21995_14_gram296_checked : box21995_14_gram296.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram295_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram296_run box21995_14_gram296_left_eq box21995_14_gram296_right_eq box21995_14_gram297_checked box21995_14_gram300_checked

private def box21995_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram295_right.bind (run row21995Orientation.signs 9 0x753232107385908380537032325021505310))).map Grid.toRows)
private def box21995_14_gram303_run0 : Option (Grid 12) := box21995_14_gram303_run0Rows.map Grid.ofRows
private theorem box21995_14_gram303_run0_eq : (box21995_14_gram295_right.bind (run row21995Orientation.signs 9 0x753232107385908380537032325021505310)) = box21995_14_gram303_run0 := by decide +kernel

private theorem box21995_14_gram303_run : box21995_14_gram295_right.bind (run row21995Orientation.signs 9 0x753232107385908380537032325021505310) = box21995_14_gram303_run0 :=
  box21995_14_gram303_run0_eq

private def box21995_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram303_run0 0 0 1 11 (101764291530658) false).map Grid.toRows)
private def box21995_14_gram303_left : Option (Grid 12) := box21995_14_gram303_leftRows.map Grid.ofRows
private theorem box21995_14_gram303_left_eq : splitChild? row21995Orientation.signs box21995_14_gram303_run0 0 0 1 11 (101764291530658) false = box21995_14_gram303_left := by decide +kernel

private def box21995_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram303_run0 0 0 1 11 (101764291530658) true).map Grid.toRows)
private def box21995_14_gram303_right : Option (Grid 12) := box21995_14_gram303_rightRows.map Grid.ofRows
private theorem box21995_14_gram303_right_eq : splitChild? row21995Orientation.signs box21995_14_gram303_run0 0 0 1 11 (101764291530658) true = box21995_14_gram303_right := by decide +kernel

private def box21995_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram303_left.bind (run row21995Orientation.signs 15 0x40b1b690b4609083a1b5738598b3a5b360b2b690b310a3b8a8b2b251b051))).map Grid.toRows)
private def box21995_14_gram304_run0 : Option (Grid 12) := box21995_14_gram304_run0Rows.map Grid.ofRows
private theorem box21995_14_gram304_run0_eq : (box21995_14_gram303_left.bind (run row21995Orientation.signs 15 0x40b1b690b4609083a1b5738598b3a5b360b2b690b310a3b8a8b2b251b051)) = box21995_14_gram304_run0 := by decide +kernel

private theorem box21995_14_gram304_run : box21995_14_gram303_left.bind (run row21995Orientation.signs 15 0x40b1b690b4609083a1b5738598b3a5b360b2b690b310a3b8a8b2b251b051) = box21995_14_gram304_run0 :=
  box21995_14_gram304_run0_eq

private def box21995_14_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram304_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram304_left : Option (Grid 12) := box21995_14_gram304_leftRows.map Grid.ofRows
private theorem box21995_14_gram304_left_eq : splitChild? row21995Orientation.signs box21995_14_gram304_run0 0 0 0 5 (195902191183878) false = box21995_14_gram304_left := by decide +kernel

private def box21995_14_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram304_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram304_right : Option (Grid 12) := box21995_14_gram304_rightRows.map Grid.ofRows
private theorem box21995_14_gram304_right_eq : splitChild? row21995Orientation.signs box21995_14_gram304_run0 0 0 0 5 (195902191183878) true = box21995_14_gram304_right := by decide +kernel

private def box21995_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram304_left.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b390838153a8b261b240b1a6b0a1b0b4a0b690b460b7207120b3103210a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram305_run0 : Option (Grid 12) := box21995_14_gram305_run0Rows.map Grid.ofRows
private theorem box21995_14_gram305_run0_eq : (box21995_14_gram304_left.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b390838153a8b261b240b1a6b0a1b0b4a0b690b460b7207120b3103210a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram305_run0 := by decide +kernel

private def box21995_14_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram305_run0.bind (run row21995Orientation.signs 21 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b3))).map Grid.toRows)
private def box21995_14_gram305_run32 : Option (Grid 12) := box21995_14_gram305_run32Rows.map Grid.ofRows
private theorem box21995_14_gram305_run32_eq : (box21995_14_gram305_run0.bind (run row21995Orientation.signs 21 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b3)) = box21995_14_gram305_run32 := by decide +kernel

private theorem box21995_14_gram305_run : box21995_14_gram304_left.bind (run row21995Orientation.signs 53 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b390838153a8b261b240b1a6b0a1b0b4a0b690b460b7207120b3103210a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram305_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b390838153a8b261b240b1a6b0a1b0b4a0b690b460b7207120b3103210a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram305_run0_eq (box21995_14_gram305_run32_eq)

def box21995_14_gram305 : Tree 12 := .close 53 0x21a7a287a16461b2a132a8b1a2b1a2718271a821a6b0a3b0b69071baa3b8a1b8a087a164a064a2b382b390838153a8b261b240b1a6b0a1b0b4a0b690b460b7207120b3103210a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram305_checked : box21995_14_gram305.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram304_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram305_run (by decide +kernel)

private def box21995_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram304_right.bind (run row21995Orientation.signs 32 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b17621a6b0a1b0b4a0b690b49094607120b3103210a3b8a087738598b385b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram306_run0 : Option (Grid 12) := box21995_14_gram306_run0Rows.map Grid.ofRows
private theorem box21995_14_gram306_run0_eq : (box21995_14_gram304_right.bind (run row21995Orientation.signs 32 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b17621a6b0a1b0b4a0b690b49094607120b3103210a3b8a087738598b385b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram306_run0 := by decide +kernel

private def box21995_14_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram306_run0.bind (run row21995Orientation.signs 32 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b1))).map Grid.toRows)
private def box21995_14_gram306_run32 : Option (Grid 12) := box21995_14_gram306_run32Rows.map Grid.ofRows
private theorem box21995_14_gram306_run32_eq : (box21995_14_gram306_run0.bind (run row21995Orientation.signs 32 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b1)) = box21995_14_gram306_run32 := by decide +kernel

private def box21995_14_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram306_run32.bind (run row21995Orientation.signs 2 0x21a7a287))).map Grid.toRows)
private def box21995_14_gram306_run64 : Option (Grid 12) := box21995_14_gram306_run64Rows.map Grid.ofRows
private theorem box21995_14_gram306_run64_eq : (box21995_14_gram306_run32.bind (run row21995Orientation.signs 2 0x21a7a287)) = box21995_14_gram306_run64 := by decide +kernel

private theorem box21995_14_gram306_run : box21995_14_gram304_right.bind (run row21995Orientation.signs 66 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b17621a6b0a1b0b4a0b690b49094607120b3103210a3b8a087738598b385b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram306_run64 :=
  run_from_eq row21995Orientation.signs 32 34 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b17621a6b0a1b0b4a0b690b49094607120b3103210a3b8a087738598b385b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram306_run0_eq (run_from_eq row21995Orientation.signs 32 2 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b1 box21995_14_gram306_run32_eq (box21995_14_gram306_run64_eq))

def box21995_14_gram306 : Tree 12 := .close 66 0x21a7a287219661a4a164928361b2a132a8b1a2b1a271a321a6b091b0b69071baa3b8a1b8a8b7a094a164a06498b3a2b382b3a0b390838253815361b260b2b762b73240b17621a6b0a1b0b4a0b690b49094607120b3103210a3b8a087738598b385b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram306_checked : box21995_14_gram306.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram304_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram306_run (by decide +kernel)

def box21995_14_gram304 : Tree 12 := .split 15 0x40b1b690b4609083a1b5738598b3a5b360b2b690b310a3b8a8b2b251b051 0 5 (195902191183878) box21995_14_gram305 box21995_14_gram306
private theorem box21995_14_gram304_checked : box21995_14_gram304.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram303_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram304_run box21995_14_gram304_left_eq box21995_14_gram304_right_eq box21995_14_gram305_checked box21995_14_gram306_checked

private def box21995_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram303_right.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b46060b2b69098b382b360b2b690b3107385b251b051))).map Grid.toRows)
private def box21995_14_gram307_run0 : Option (Grid 12) := box21995_14_gram307_run0Rows.map Grid.ofRows
private theorem box21995_14_gram307_run0_eq : (box21995_14_gram303_right.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b46060b2b69098b382b360b2b690b3107385b251b051)) = box21995_14_gram307_run0 := by decide +kernel

private theorem box21995_14_gram307_run : box21995_14_gram303_right.bind (run row21995Orientation.signs 16 0x40b1b46040b1b46040b1b46060b2b69098b382b360b2b690b3107385b251b051) = box21995_14_gram307_run0 :=
  box21995_14_gram307_run0_eq

private def box21995_14_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram307_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram307_left : Option (Grid 12) := box21995_14_gram307_leftRows.map Grid.ofRows
private theorem box21995_14_gram307_left_eq : splitChild? row21995Orientation.signs box21995_14_gram307_run0 0 0 0 5 (195902191183878) false = box21995_14_gram307_left := by decide +kernel

private def box21995_14_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram307_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram307_right : Option (Grid 12) := box21995_14_gram307_rightRows.map Grid.ofRows
private theorem box21995_14_gram307_right_eq : splitChild? row21995Orientation.signs box21995_14_gram307_run0 0 0 0 5 (195902191183878) true = box21995_14_gram307_right := by decide +kernel

private def box21995_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram307_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b3908382538153a8b261b260b240b1a6b0b4a0b690b4609460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram308_run0 : Option (Grid 12) := box21995_14_gram308_run0Rows.map Grid.ofRows
private theorem box21995_14_gram308_run0_eq : (box21995_14_gram307_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b3908382538153a8b261b260b240b1a6b0b4a0b690b4609460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram308_run0 := by decide +kernel

private def box21995_14_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram308_run0.bind (run row21995Orientation.signs 20 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b39083))).map Grid.toRows)
private def box21995_14_gram308_run32 : Option (Grid 12) := box21995_14_gram308_run32Rows.map Grid.ofRows
private theorem box21995_14_gram308_run32_eq : (box21995_14_gram308_run0.bind (run row21995Orientation.signs 20 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b39083)) = box21995_14_gram308_run32 := by decide +kernel

private theorem box21995_14_gram308_run : box21995_14_gram307_left.bind (run row21995Orientation.signs 52 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b3908382538153a8b261b260b240b1a6b0b4a0b690b4609460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram308_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b3908382538153a8b261b260b240b1a6b0b4a0b690b4609460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram308_run0_eq (box21995_14_gram308_run32_eq)

def box21995_14_gram308 : Tree 12 := .close 52 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06482b380b3908382538153a8b261b260b240b1a6b0b4a0b690b4609460b7207120b310a08798b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram308_checked : box21995_14_gram308.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram307_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram308_run (by decide +kernel)

private def box21995_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram307_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738598b385b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram309_run0 : Option (Grid 12) := box21995_14_gram309_run0Rows.map Grid.ofRows
private theorem box21995_14_gram309_run0_eq : (box21995_14_gram307_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738598b385b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram309_run0 := by decide +kernel

private def box21995_14_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram309_run0.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b7327532))).map Grid.toRows)
private def box21995_14_gram309_run32 : Option (Grid 12) := box21995_14_gram309_run32Rows.map Grid.ofRows
private theorem box21995_14_gram309_run32_eq : (box21995_14_gram309_run0.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b7327532)) = box21995_14_gram309_run32 := by decide +kernel

private def box21995_14_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram309_run32.bind (run row21995Orientation.signs 4 0xb1a771a4a16461b2))).map Grid.toRows)
private def box21995_14_gram309_run64 : Option (Grid 12) := box21995_14_gram309_run64Rows.map Grid.ofRows
private theorem box21995_14_gram309_run64_eq : (box21995_14_gram309_run32.bind (run row21995Orientation.signs 4 0xb1a771a4a16461b2)) = box21995_14_gram309_run64 := by decide +kernel

private theorem box21995_14_gram309_run : box21995_14_gram307_right.bind (run row21995Orientation.signs 68 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738598b385b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram309_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738598b385b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram309_run0_eq (run_from_eq row21995Orientation.signs 32 4 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b7327532 box21995_14_gram309_run32_eq (box21995_14_gram309_run64_eq))

def box21995_14_gram309 : Tree 12 := .close 68 0xb1a771a4a16461b2a13274b1a2b1b781a271b721a321a6b0a1b0b4a0b690b46074ba71baa3b8a8b7a087a094a164a064a2b380b390838153a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738598b385b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram309_checked : box21995_14_gram309.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram307_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram309_run (by decide +kernel)

def box21995_14_gram307 : Tree 12 := .split 16 0x40b1b46040b1b46040b1b46060b2b69098b382b360b2b690b3107385b251b051 0 5 (195902191183878) box21995_14_gram308 box21995_14_gram309
private theorem box21995_14_gram307_checked : box21995_14_gram307.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram303_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram307_run box21995_14_gram307_left_eq box21995_14_gram307_right_eq box21995_14_gram308_checked box21995_14_gram309_checked

def box21995_14_gram303 : Tree 12 := .split 9 0x753232107385908380537032325021505310 1 11 (101764291530658) box21995_14_gram304 box21995_14_gram307
private theorem box21995_14_gram303_checked : box21995_14_gram303.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram295_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram303_run box21995_14_gram303_left_eq box21995_14_gram303_right_eq box21995_14_gram304_checked box21995_14_gram307_checked

def box21995_14_gram295 : Tree 12 := .split 3 0x98b3b310b051 0 5 (193216745072153) box21995_14_gram296 box21995_14_gram303
theorem box21995_14_gram295_checked : box21995_14_gram295.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram279_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram295_run box21995_14_gram295_left_eq box21995_14_gram295_right_eq box21995_14_gram296_checked box21995_14_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
