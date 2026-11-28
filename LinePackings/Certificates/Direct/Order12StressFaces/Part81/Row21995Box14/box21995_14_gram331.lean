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
private def box21995_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram330_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_14_gram331_run0 : Option (Grid 12) := box21995_14_gram331_run0Rows.map Grid.ofRows
private theorem box21995_14_gram331_run0_eq : (box21995_14_gram330_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_14_gram331_run0 := by decide +kernel

private theorem box21995_14_gram331_run : box21995_14_gram330_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_14_gram331_run0 :=
  box21995_14_gram331_run0_eq

private def box21995_14_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram331_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram331_left : Option (Grid 12) := box21995_14_gram331_leftRows.map Grid.ofRows
private theorem box21995_14_gram331_left_eq : splitChild? row21995Orientation.signs box21995_14_gram331_run0 0 0 0 5 (193216745072153) false = box21995_14_gram331_left := by decide +kernel

private def box21995_14_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram331_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram331_right : Option (Grid 12) := box21995_14_gram331_rightRows.map Grid.ofRows
private theorem box21995_14_gram331_right_eq : splitChild? row21995Orientation.signs box21995_14_gram331_run0 0 0 0 5 (193216745072153) true = box21995_14_gram331_right := by decide +kernel

private def box21995_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram331_left.bind (run row21995Orientation.signs 6 0x703232109083805321505310))).map Grid.toRows)
private def box21995_14_gram332_run0 : Option (Grid 12) := box21995_14_gram332_run0Rows.map Grid.ofRows
private theorem box21995_14_gram332_run0_eq : (box21995_14_gram331_left.bind (run row21995Orientation.signs 6 0x703232109083805321505310)) = box21995_14_gram332_run0 := by decide +kernel

private theorem box21995_14_gram332_run : box21995_14_gram331_left.bind (run row21995Orientation.signs 6 0x703232109083805321505310) = box21995_14_gram332_run0 :=
  box21995_14_gram332_run0_eq

private def box21995_14_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram332_run0 0 0 1 11 (107170656661913) false).map Grid.toRows)
private def box21995_14_gram332_left : Option (Grid 12) := box21995_14_gram332_leftRows.map Grid.ofRows
private theorem box21995_14_gram332_left_eq : splitChild? row21995Orientation.signs box21995_14_gram332_run0 0 0 1 11 (107170656661913) false = box21995_14_gram332_left := by decide +kernel

private def box21995_14_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram332_run0 0 0 1 11 (107170656661913) true).map Grid.toRows)
private def box21995_14_gram332_right : Option (Grid 12) := box21995_14_gram332_rightRows.map Grid.ofRows
private theorem box21995_14_gram332_right_eq : splitChild? row21995Orientation.signs box21995_14_gram332_run0 0 0 1 11 (107170656661913) true = box21995_14_gram332_right := by decide +kernel

private def box21995_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram332_left.bind (run row21995Orientation.signs 8 0xb690738582b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram333_run0 : Option (Grid 12) := box21995_14_gram333_run0Rows.map Grid.ofRows
private theorem box21995_14_gram333_run0_eq : (box21995_14_gram332_left.bind (run row21995Orientation.signs 8 0xb690738582b360b2b690b310b251b051)) = box21995_14_gram333_run0 := by decide +kernel

private theorem box21995_14_gram333_run : box21995_14_gram332_left.bind (run row21995Orientation.signs 8 0xb690738582b360b2b690b310b251b051) = box21995_14_gram333_run0 :=
  box21995_14_gram333_run0_eq

private def box21995_14_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram333_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram333_left : Option (Grid 12) := box21995_14_gram333_leftRows.map Grid.ofRows
private theorem box21995_14_gram333_left_eq : splitChild? row21995Orientation.signs box21995_14_gram333_run0 0 0 0 5 (190531298960428) false = box21995_14_gram333_left := by decide +kernel

private def box21995_14_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram333_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram333_right : Option (Grid 12) := box21995_14_gram333_rightRows.map Grid.ofRows
private theorem box21995_14_gram333_right_eq : splitChild? row21995Orientation.signs box21995_14_gram333_run0 0 0 0 5 (190531298960428) true = box21995_14_gram333_right := by decide +kernel

private def box21995_14_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram333_left.bind (run row21995Orientation.signs 32 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b261b260b27052b732753240b1a6b0b6907120b3103210a3b8a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram334_run0 : Option (Grid 12) := box21995_14_gram334_run0Rows.map Grid.ofRows
private theorem box21995_14_gram334_run0_eq : (box21995_14_gram333_left.bind (run row21995Orientation.signs 32 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b261b260b27052b732753240b1a6b0b6907120b3103210a3b8a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051b460325021505310)) = box21995_14_gram334_run0 := by decide +kernel

private def box21995_14_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram334_run0.bind (run row21995Orientation.signs 17 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b2))).map Grid.toRows)
private def box21995_14_gram334_run32 : Option (Grid 12) := box21995_14_gram334_run32Rows.map Grid.ofRows
private theorem box21995_14_gram334_run32_eq : (box21995_14_gram334_run0.bind (run row21995Orientation.signs 17 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b2)) = box21995_14_gram334_run32 := by decide +kernel

private theorem box21995_14_gram334_run : box21995_14_gram333_left.bind (run row21995Orientation.signs 49 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b261b260b27052b732753240b1a6b0b6907120b3103210a3b8a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051b460325021505310) = box21995_14_gram334_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b261b260b27052b732753240b1a6b0b6907120b3103210a3b8a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051b460325021505310 box21995_14_gram334_run0_eq (box21995_14_gram334_run32_eq)

def box21995_14_gram334 : Tree 12 := .close 49 0x21a7a187a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b39083a8b261b260b27052b732753240b1a6b0b6907120b3103210a3b8a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051b460325021505310
private theorem box21995_14_gram334_checked : box21995_14_gram334.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram333_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram334_run (by decide +kernel)

private def box21995_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram333_right.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b240b1a6b0b4a0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram335_run0 : Option (Grid 12) := box21995_14_gram335_run0Rows.map Grid.ofRows
private theorem box21995_14_gram335_run0_eq : (box21995_14_gram333_right.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b240b1a6b0b4a0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram335_run0 := by decide +kernel

private def box21995_14_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram335_run0.bind (run row21995Orientation.signs 19 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b39083))).map Grid.toRows)
private def box21995_14_gram335_run32 : Option (Grid 12) := box21995_14_gram335_run32Rows.map Grid.ofRows
private theorem box21995_14_gram335_run32_eq : (box21995_14_gram335_run0.bind (run row21995Orientation.signs 19 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b39083)) = box21995_14_gram335_run32 := by decide +kernel

private theorem box21995_14_gram335_run : box21995_14_gram333_right.bind (run row21995Orientation.signs 51 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b240b1a6b0b4a0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram335_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b240b1a6b0b4a0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram335_run0_eq (box21995_14_gram335_run32_eq)

def box21995_14_gram335 : Tree 12 := .close 51 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b240b1a6b0b4a0b690b460b7207120b310a08798b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram335_checked : box21995_14_gram335.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram333_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram335_run (by decide +kernel)

def box21995_14_gram333 : Tree 12 := .split 8 0xb690738582b360b2b690b310b251b051 0 5 (190531298960428) box21995_14_gram334 box21995_14_gram335
private theorem box21995_14_gram333_checked : box21995_14_gram333.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram332_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram333_run box21995_14_gram333_left_eq box21995_14_gram333_right_eq box21995_14_gram334_checked box21995_14_gram335_checked

private def box21995_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram332_right.bind (run row21995Orientation.signs 10 0xb69060b2b690738582b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram336_run0 : Option (Grid 12) := box21995_14_gram336_run0Rows.map Grid.ofRows
private theorem box21995_14_gram336_run0_eq : (box21995_14_gram332_right.bind (run row21995Orientation.signs 10 0xb69060b2b690738582b360b2b690b310b251b051)) = box21995_14_gram336_run0 := by decide +kernel

private theorem box21995_14_gram336_run : box21995_14_gram332_right.bind (run row21995Orientation.signs 10 0xb69060b2b690738582b360b2b690b310b251b051) = box21995_14_gram336_run0 :=
  box21995_14_gram336_run0_eq

private def box21995_14_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram336_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram336_left : Option (Grid 12) := box21995_14_gram336_leftRows.map Grid.ofRows
private theorem box21995_14_gram336_left_eq : splitChild? row21995Orientation.signs box21995_14_gram336_run0 0 0 0 5 (190531298960428) false = box21995_14_gram336_left := by decide +kernel

private def box21995_14_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram336_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram336_right : Option (Grid 12) := box21995_14_gram336_rightRows.map Grid.ofRows
private theorem box21995_14_gram336_right_eq : splitChild? row21995Orientation.signs box21995_14_gram336_run0 0 0 0 5 (190531298960428) true = box21995_14_gram336_right := by decide +kernel

private def box21995_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram336_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b361b260b27052753240b1a6b0b690b460b7207120b3103210a08780b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram337_run0 : Option (Grid 12) := box21995_14_gram337_run0Rows.map Grid.ofRows
private theorem box21995_14_gram337_run0_eq : (box21995_14_gram336_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b361b260b27052753240b1a6b0b690b460b7207120b3103210a08780b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram337_run0 := by decide +kernel

private def box21995_14_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram337_run0.bind (run row21995Orientation.signs 9 0xb1a7a187a16461b2b721a6b0b69071baa087))).map Grid.toRows)
private def box21995_14_gram337_run32 : Option (Grid 12) := box21995_14_gram337_run32Rows.map Grid.ofRows
private theorem box21995_14_gram337_run32_eq : (box21995_14_gram337_run0.bind (run row21995Orientation.signs 9 0xb1a7a187a16461b2b721a6b0b69071baa087)) = box21995_14_gram337_run32 := by decide +kernel

private theorem box21995_14_gram337_run : box21995_14_gram336_left.bind (run row21995Orientation.signs 41 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b361b260b27052753240b1a6b0b690b460b7207120b3103210a08780b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram337_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b361b260b27052753240b1a6b0b690b460b7207120b3103210a08780b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram337_run0_eq (box21995_14_gram337_run32_eq)

def box21995_14_gram337 : Tree 12 := .close 41 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b361b260b27052753240b1a6b0b690b460b7207120b3103210a08780b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram337_checked : box21995_14_gram337.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram336_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram337_run (by decide +kernel)

private def box21995_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram336_right.bind (run row21995Orientation.signs 32 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram338_run0 : Option (Grid 12) := box21995_14_gram338_run0Rows.map Grid.ofRows
private theorem box21995_14_gram338_run0_eq : (box21995_14_gram336_right.bind (run row21995Orientation.signs 32 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram338_run0 := by decide +kernel

private def box21995_14_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram338_run0.bind (run row21995Orientation.signs 15 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b2))).map Grid.toRows)
private def box21995_14_gram338_run32 : Option (Grid 12) := box21995_14_gram338_run32Rows.map Grid.ofRows
private theorem box21995_14_gram338_run32_eq : (box21995_14_gram338_run0.bind (run row21995Orientation.signs 15 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b2)) = box21995_14_gram338_run32 := by decide +kernel

private theorem box21995_14_gram338_run : box21995_14_gram336_right.bind (run row21995Orientation.signs 47 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram338_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram338_run0_eq (box21995_14_gram338_run32_eq)

def box21995_14_gram338 : Tree 12 := .close 47 0x21a7a16461b2a2b1a271a6b0a1b0b69071baa087a164a064a2b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram338_checked : box21995_14_gram338.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram336_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram338_run (by decide +kernel)

def box21995_14_gram336 : Tree 12 := .split 10 0xb69060b2b690738582b360b2b690b310b251b051 0 5 (190531298960428) box21995_14_gram337 box21995_14_gram338
private theorem box21995_14_gram336_checked : box21995_14_gram336.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram332_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram336_run box21995_14_gram336_left_eq box21995_14_gram336_right_eq box21995_14_gram337_checked box21995_14_gram338_checked

def box21995_14_gram332 : Tree 12 := .split 6 0x703232109083805321505310 1 11 (107170656661913) box21995_14_gram333 box21995_14_gram336
private theorem box21995_14_gram332_checked : box21995_14_gram332.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram331_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram332_run box21995_14_gram332_left_eq box21995_14_gram332_right_eq box21995_14_gram333_checked box21995_14_gram336_checked

private def box21995_14_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram331_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310))).map Grid.toRows)
private def box21995_14_gram339_run0 : Option (Grid 12) := box21995_14_gram339_run0Rows.map Grid.ofRows
private theorem box21995_14_gram339_run0_eq : (box21995_14_gram331_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310)) = box21995_14_gram339_run0 := by decide +kernel

private theorem box21995_14_gram339_run : box21995_14_gram331_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310) = box21995_14_gram339_run0 :=
  box21995_14_gram339_run0_eq

private def box21995_14_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram339_run0 0 0 1 11 (107170656661913) false).map Grid.toRows)
private def box21995_14_gram339_left : Option (Grid 12) := box21995_14_gram339_leftRows.map Grid.ofRows
private theorem box21995_14_gram339_left_eq : splitChild? row21995Orientation.signs box21995_14_gram339_run0 0 0 1 11 (107170656661913) false = box21995_14_gram339_left := by decide +kernel

private def box21995_14_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram339_run0 0 0 1 11 (107170656661913) true).map Grid.toRows)
private def box21995_14_gram339_right : Option (Grid 12) := box21995_14_gram339_rightRows.map Grid.ofRows
private theorem box21995_14_gram339_right_eq : splitChild? row21995Orientation.signs box21995_14_gram339_run0 0 0 1 11 (107170656661913) true = box21995_14_gram339_right := by decide +kernel

private def box21995_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram339_left.bind (run row21995Orientation.signs 12 0xb69060b240b1b46040b1b690b46060b2b6907385b251b051))).map Grid.toRows)
private def box21995_14_gram340_run0 : Option (Grid 12) := box21995_14_gram340_run0Rows.map Grid.ofRows
private theorem box21995_14_gram340_run0_eq : (box21995_14_gram339_left.bind (run row21995Orientation.signs 12 0xb69060b240b1b46040b1b690b46060b2b6907385b251b051)) = box21995_14_gram340_run0 := by decide +kernel

private theorem box21995_14_gram340_run : box21995_14_gram339_left.bind (run row21995Orientation.signs 12 0xb69060b240b1b46040b1b690b46060b2b6907385b251b051) = box21995_14_gram340_run0 :=
  box21995_14_gram340_run0_eq

private def box21995_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram340_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram340_left : Option (Grid 12) := box21995_14_gram340_leftRows.map Grid.ofRows
private theorem box21995_14_gram340_left_eq : splitChild? row21995Orientation.signs box21995_14_gram340_run0 0 0 0 5 (195902191183878) false = box21995_14_gram340_left := by decide +kernel

private def box21995_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram340_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram340_right : Option (Grid 12) := box21995_14_gram340_rightRows.map Grid.ofRows
private theorem box21995_14_gram340_right_eq : splitChild? row21995Orientation.signs box21995_14_gram340_run0 0 0 0 5 (195902191183878) true = box21995_14_gram340_right := by decide +kernel

private def box21995_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram340_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06490838153a8b261b260b27052b7327532a6b0b69094607120a087738598b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram341_run0 : Option (Grid 12) := box21995_14_gram341_run0Rows.map Grid.ofRows
private theorem box21995_14_gram341_run0_eq : (box21995_14_gram340_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06490838153a8b261b260b27052b7327532a6b0b69094607120a087738598b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram341_run0 := by decide +kernel

private def box21995_14_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram341_run0.bind (run row21995Orientation.signs 18 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a0649083))).map Grid.toRows)
private def box21995_14_gram341_run32 : Option (Grid 12) := box21995_14_gram341_run32Rows.map Grid.ofRows
private theorem box21995_14_gram341_run32_eq : (box21995_14_gram341_run0.bind (run row21995Orientation.signs 18 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a0649083)) = box21995_14_gram341_run32 := by decide +kernel

private theorem box21995_14_gram341_run : box21995_14_gram340_left.bind (run row21995Orientation.signs 50 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06490838153a8b261b260b27052b7327532a6b0b69094607120a087738598b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram341_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06490838153a8b261b260b27052b7327532a6b0b69094607120a087738598b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram341_run0_eq (box21995_14_gram341_run32_eq)

def box21995_14_gram341 : Tree 12 := .close 50 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a094a164a06490838153a8b261b260b27052b7327532a6b0b69094607120a087738598b385b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram341_checked : box21995_14_gram341.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram340_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram341_run (by decide +kernel)

private def box21995_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram340_right.bind (run row21995Orientation.signs 32 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1a6b091b061b0b4a0b690b4909460b7207120b3103210a3b8a087738598b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram342_run0 : Option (Grid 12) := box21995_14_gram342_run0Rows.map Grid.ofRows
private theorem box21995_14_gram342_run0_eq : (box21995_14_gram340_right.bind (run row21995Orientation.signs 32 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1a6b091b061b0b4a0b690b4909460b7207120b3103210a3b8a087738598b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram342_run0 := by decide +kernel

private def box21995_14_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram342_run0.bind (run row21995Orientation.signs 32 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1))).map Grid.toRows)
private def box21995_14_gram342_run32 : Option (Grid 12) := box21995_14_gram342_run32Rows.map Grid.ofRows
private theorem box21995_14_gram342_run32_eq : (box21995_14_gram342_run0.bind (run row21995Orientation.signs 32 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1)) = box21995_14_gram342_run32 := by decide +kernel

private def box21995_14_gram342_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram342_run32.bind (run row21995Orientation.signs 7 0x21a7a287a18771a4a16461b2a132))).map Grid.toRows)
private def box21995_14_gram342_run64 : Option (Grid 12) := box21995_14_gram342_run64Rows.map Grid.ofRows
private theorem box21995_14_gram342_run64_eq : (box21995_14_gram342_run32.bind (run row21995Orientation.signs 7 0x21a7a287a18771a4a16461b2a132)) = box21995_14_gram342_run64 := by decide +kernel

private theorem box21995_14_gram342_run : box21995_14_gram340_right.bind (run row21995Orientation.signs 71 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1a6b091b061b0b4a0b690b4909460b7207120b3103210a3b8a087738598b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram342_run64 :=
  run_from_eq row21995Orientation.signs 32 39 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1a6b091b061b0b4a0b690b4909460b7207120b3103210a3b8a087738598b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram342_run0_eq (run_from_eq row21995Orientation.signs 32 7 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1 box21995_14_gram342_run32_eq (box21995_14_gram342_run64_eq))

def box21995_14_gram342 : Tree 12 := .close 71 0x21a7a287a18771a4a16461b2a1328132a8b174b1a2b1a891b781a271a9b0a6b0a3b0a1b0b4a0b69074ba71baa3b8a087a194a094a164a06498b3a2b382b380b3908382538153a8b27052753240b1a6b091b061b0b4a0b690b4909460b7207120b3103210a3b8a087738598b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram342_checked : box21995_14_gram342.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram340_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram342_run (by decide +kernel)

def box21995_14_gram340 : Tree 12 := .split 12 0xb69060b240b1b46040b1b690b46060b2b6907385b251b051 0 5 (195902191183878) box21995_14_gram341 box21995_14_gram342
private theorem box21995_14_gram340_checked : box21995_14_gram340.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram339_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram340_run box21995_14_gram340_left_eq box21995_14_gram340_right_eq box21995_14_gram341_checked box21995_14_gram342_checked

private def box21995_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram339_right.bind (run row21995Orientation.signs 12 0x40b1b690b46060b240b1b690b460738560b2b690b251b051))).map Grid.toRows)
private def box21995_14_gram343_run0 : Option (Grid 12) := box21995_14_gram343_run0Rows.map Grid.ofRows
private theorem box21995_14_gram343_run0_eq : (box21995_14_gram339_right.bind (run row21995Orientation.signs 12 0x40b1b690b46060b240b1b690b460738560b2b690b251b051)) = box21995_14_gram343_run0 := by decide +kernel

private theorem box21995_14_gram343_run : box21995_14_gram339_right.bind (run row21995Orientation.signs 12 0x40b1b690b46060b240b1b690b460738560b2b690b251b051) = box21995_14_gram343_run0 :=
  box21995_14_gram343_run0_eq

private def box21995_14_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram343_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram343_left : Option (Grid 12) := box21995_14_gram343_leftRows.map Grid.ofRows
private theorem box21995_14_gram343_left_eq : splitChild? row21995Orientation.signs box21995_14_gram343_run0 0 0 0 5 (195902191183878) false = box21995_14_gram343_left := by decide +kernel

private def box21995_14_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram343_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram343_right : Option (Grid 12) := box21995_14_gram343_rightRows.map Grid.ofRows
private theorem box21995_14_gram343_right_eq : splitChild? row21995Orientation.signs box21995_14_gram343_run0 0 0 0 5 (195902191183878) true = box21995_14_gram343_right := by decide +kernel

private def box21995_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram343_left.bind (run row21995Orientation.signs 32 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram344_run0 : Option (Grid 12) := box21995_14_gram344_run0Rows.map Grid.ofRows
private theorem box21995_14_gram344_run0_eq : (box21995_14_gram343_left.bind (run row21995Orientation.signs 32 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram344_run0 := by decide +kernel

private def box21995_14_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram344_run0.bind (run row21995Orientation.signs 32 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052))).map Grid.toRows)
private def box21995_14_gram344_run32 : Option (Grid 12) := box21995_14_gram344_run32Rows.map Grid.ofRows
private theorem box21995_14_gram344_run32_eq : (box21995_14_gram344_run0.bind (run row21995Orientation.signs 32 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052)) = box21995_14_gram344_run32 := by decide +kernel

private theorem box21995_14_gram344_run : box21995_14_gram343_left.bind (run row21995Orientation.signs 64 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram344_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram344_run0_eq (box21995_14_gram344_run32_eq)

def box21995_14_gram344 : Tree 12 := .close 64 0x21a7a18771a4a16461b2a172a832813274b1a2b1b7818271a6b0a3b0a1b0b4a0b690b46074ba71baa087a094a164a064a2b380b38153a8b261b260b2b7627052b732753240b1a6b0b4a0b690b49094607120b3103210a3b8a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram344_checked : box21995_14_gram344.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram343_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram344_run (by decide +kernel)

private def box21995_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram343_right.bind (run row21995Orientation.signs 32 0x21a7a187a16461b2a2b1a271a1b0a69071baa087a194a094a164a064a2b380b340b1a6b091b061b0b690b4609460b7207120a3b8a08790838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram345_run0 : Option (Grid 12) := box21995_14_gram345_run0Rows.map Grid.ofRows
private theorem box21995_14_gram345_run0_eq : (box21995_14_gram343_right.bind (run row21995Orientation.signs 32 0x21a7a187a16461b2a2b1a271a1b0a69071baa087a194a094a164a064a2b380b340b1a6b091b061b0b690b4609460b7207120a3b8a08790838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram345_run0 := by decide +kernel

private def box21995_14_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram345_run0.bind (run row21995Orientation.signs 10 0x21a7a187a16461b2a2b1a271a1b0a69071baa087))).map Grid.toRows)
private def box21995_14_gram345_run32 : Option (Grid 12) := box21995_14_gram345_run32Rows.map Grid.ofRows
private theorem box21995_14_gram345_run32_eq : (box21995_14_gram345_run0.bind (run row21995Orientation.signs 10 0x21a7a187a16461b2a2b1a271a1b0a69071baa087)) = box21995_14_gram345_run32 := by decide +kernel

private theorem box21995_14_gram345_run : box21995_14_gram343_right.bind (run row21995Orientation.signs 42 0x21a7a187a16461b2a2b1a271a1b0a69071baa087a194a094a164a064a2b380b340b1a6b091b061b0b690b4609460b7207120a3b8a08790838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram345_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x21a7a187a16461b2a2b1a271a1b0a69071baa087a194a094a164a064a2b380b340b1a6b091b061b0b690b4609460b7207120a3b8a08790838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram345_run0_eq (box21995_14_gram345_run32_eq)

def box21995_14_gram345 : Tree 12 := .close 42 0x21a7a187a16461b2a2b1a271a1b0a69071baa087a194a094a164a064a2b380b340b1a6b091b061b0b690b4609460b7207120a3b8a08790838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram345_checked : box21995_14_gram345.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram343_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram345_run (by decide +kernel)

def box21995_14_gram343 : Tree 12 := .split 12 0x40b1b690b46060b240b1b690b460738560b2b690b251b051 0 5 (195902191183878) box21995_14_gram344 box21995_14_gram345
private theorem box21995_14_gram343_checked : box21995_14_gram343.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram339_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram343_run box21995_14_gram343_left_eq box21995_14_gram343_right_eq box21995_14_gram344_checked box21995_14_gram345_checked

def box21995_14_gram339 : Tree 12 := .split 6 0x908380537032325021505310 1 11 (107170656661913) box21995_14_gram340 box21995_14_gram343
private theorem box21995_14_gram339_checked : box21995_14_gram339.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram331_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram339_run box21995_14_gram339_left_eq box21995_14_gram339_right_eq box21995_14_gram340_checked box21995_14_gram343_checked

def box21995_14_gram331 : Tree 12 := .split 3 0x98b3b310b051 0 5 (193216745072153) box21995_14_gram332 box21995_14_gram339
theorem box21995_14_gram331_checked : box21995_14_gram331.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram330_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram331_run box21995_14_gram331_left_eq box21995_14_gram331_right_eq box21995_14_gram332_checked box21995_14_gram339_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
