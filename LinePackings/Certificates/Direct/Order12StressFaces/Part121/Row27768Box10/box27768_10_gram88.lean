module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram52_right.bind (run row27768Orientation.signs 32 0x1053536253215021321063a8a675753275a152a18671a6217621a3217321532121305210321071a5a1756152753252a1a25173215321502121305210321073a2764252a1a2515021213052103210))).map Grid.toRows)
private def box27768_10_gram88_run0 : Option (Grid 12) := box27768_10_gram88_run0Rows.map Grid.ofRows
private theorem box27768_10_gram88_run0_eq : (box27768_10_gram52_right.bind (run row27768Orientation.signs 32 0x1053536253215021321063a8a675753275a152a18671a6217621a3217321532121305210321071a5a1756152753252a1a25173215321502121305210321073a2764252a1a2515021213052103210)) = box27768_10_gram88_run0 := by decide +kernel

private def box27768_10_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram88_run0.bind (run row27768Orientation.signs 7 0x1053536253215021321063a8a675))).map Grid.toRows)
private def box27768_10_gram88_run32 : Option (Grid 12) := box27768_10_gram88_run32Rows.map Grid.ofRows
private theorem box27768_10_gram88_run32_eq : (box27768_10_gram88_run0.bind (run row27768Orientation.signs 7 0x1053536253215021321063a8a675)) = box27768_10_gram88_run32 := by decide +kernel

private theorem box27768_10_gram88_run : box27768_10_gram52_right.bind (run row27768Orientation.signs 39 0x1053536253215021321063a8a675753275a152a18671a6217621a3217321532121305210321071a5a1756152753252a1a25173215321502121305210321073a2764252a1a2515021213052103210) = box27768_10_gram88_run32 :=
  run_from_eq row27768Orientation.signs 32 7 0x1053536253215021321063a8a675753275a152a18671a6217621a3217321532121305210321071a5a1756152753252a1a25173215321502121305210321073a2764252a1a2515021213052103210 box27768_10_gram88_run0_eq (box27768_10_gram88_run32_eq)

def box27768_10_gram88 : Tree 12 := .close 39 0x1053536253215021321063a8a675753275a152a18671a6217621a3217321532121305210321071a5a1756152753252a1a25173215321502121305210321073a2764252a1a2515021213052103210
theorem box27768_10_gram88_checked : box27768_10_gram88.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram88_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
