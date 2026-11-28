module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Box12.Bounds

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30664_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram54_right.bind (run row30664Orientation.signs 32 0xb1a4b29421946094409263a942b7b4a773b692b6b294a674a76442b7b4a792b6a7b5a6b5a794b2949764a793409194bab3a964b742b7649797b675b6b596b294b492))).map Grid.toRows)
private def box30664_12_gram68_run0 : Option (Grid 12) := box30664_12_gram68_run0Rows.map Grid.ofRows
private theorem box30664_12_gram68_run0_eq : (box30664_12_gram54_right.bind (run row30664Orientation.signs 32 0xb1a4b29421946094409263a942b7b4a773b692b6b294a674a76442b7b4a792b6a7b5a6b5a794b2949764a793409194bab3a964b742b7649797b675b6b596b294b492)) = box30664_12_gram68_run0 := by decide +kernel

private def box30664_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram68_run0.bind (run row30664Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30664_12_gram68_run32 : Option (Grid 12) := box30664_12_gram68_run32Rows.map Grid.ofRows
private theorem box30664_12_gram68_run32_eq : (box30664_12_gram68_run0.bind (run row30664Orientation.signs 1 0xb1a4)) = box30664_12_gram68_run32 := by decide +kernel

private theorem box30664_12_gram68_run : box30664_12_gram54_right.bind (run row30664Orientation.signs 33 0xb1a4b29421946094409263a942b7b4a773b692b6b294a674a76442b7b4a792b6a7b5a6b5a794b2949764a793409194bab3a964b742b7649797b675b6b596b294b492) = box30664_12_gram68_run32 :=
  run_from_eq row30664Orientation.signs 32 1 0xb1a4b29421946094409263a942b7b4a773b692b6b294a674a76442b7b4a792b6a7b5a6b5a794b2949764a793409194bab3a964b742b7649797b675b6b596b294b492 box30664_12_gram68_run0_eq (box30664_12_gram68_run32_eq)

private def box30664_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram68_run32 0 0 6 7 (142265425513499) false).map Grid.toRows)
private def box30664_12_gram68_left : Option (Grid 12) := box30664_12_gram68_leftRows.map Grid.ofRows
private theorem box30664_12_gram68_left_eq : splitChild? row30664Orientation.signs box30664_12_gram68_run32 0 0 6 7 (142265425513499) false = box30664_12_gram68_left := by decide +kernel

private def box30664_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram68_run32 0 0 6 7 (142265425513499) true).map Grid.toRows)
private def box30664_12_gram68_right : Option (Grid 12) := box30664_12_gram68_rightRows.map Grid.ofRows
private theorem box30664_12_gram68_right_eq : splitChild? row30664Orientation.signs box30664_12_gram68_run32 0 0 6 7 (142265425513499) true = box30664_12_gram68_right := by decide +kernel

private def box30664_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram68_left.bind (run row30664Orientation.signs 32 0x4093905252b1439140915261504121903120509792b632b65496619591656394b2942194976461b3b14391436143b492b19270924092974243912190312063a9a6b764b742b76497429797b675b692b652b632b64376b276))).map Grid.toRows)
private def box30664_12_gram69_run0 : Option (Grid 12) := box30664_12_gram69_run0Rows.map Grid.ofRows
private theorem box30664_12_gram69_run0_eq : (box30664_12_gram68_left.bind (run row30664Orientation.signs 32 0x4093905252b1439140915261504121903120509792b632b65496619591656394b2942194976461b3b14391436143b492b19270924092974243912190312063a9a6b764b742b76497429797b675b692b652b632b64376b276)) = box30664_12_gram69_run0 := by decide +kernel

private def box30664_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram69_run0.bind (run row30664Orientation.signs 12 0x4093905252b1439140915261504121903120509792b632b6))).map Grid.toRows)
private def box30664_12_gram69_run32 : Option (Grid 12) := box30664_12_gram69_run32Rows.map Grid.ofRows
private theorem box30664_12_gram69_run32_eq : (box30664_12_gram69_run0.bind (run row30664Orientation.signs 12 0x4093905252b1439140915261504121903120509792b632b6)) = box30664_12_gram69_run32 := by decide +kernel

private theorem box30664_12_gram69_run : box30664_12_gram68_left.bind (run row30664Orientation.signs 44 0x4093905252b1439140915261504121903120509792b632b65496619591656394b2942194976461b3b14391436143b492b19270924092974243912190312063a9a6b764b742b76497429797b675b692b652b632b64376b276) = box30664_12_gram69_run32 :=
  run_from_eq row30664Orientation.signs 32 12 0x4093905252b1439140915261504121903120509792b632b65496619591656394b2942194976461b3b14391436143b492b19270924092974243912190312063a9a6b764b742b76497429797b675b692b652b632b64376b276 box30664_12_gram69_run0_eq (box30664_12_gram69_run32_eq)

def box30664_12_gram69 : Tree 12 := .close 44 0x4093905252b1439140915261504121903120509792b632b65496619591656394b2942194976461b3b14391436143b492b19270924092974243912190312063a9a6b764b742b76497429797b675b692b652b632b64376b276
private theorem box30664_12_gram69_checked : box30664_12_gram69.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box30664_12_gram69_run (by decide +kernel)

private def box30664_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram68_right.bind (run row30664Orientation.signs 9 0x504154baa5b7509797b675b6a76497647062))).map Grid.toRows)
private def box30664_12_gram70_run0 : Option (Grid 12) := box30664_12_gram70_run0Rows.map Grid.ofRows
private theorem box30664_12_gram70_run0_eq : (box30664_12_gram68_right.bind (run row30664Orientation.signs 9 0x504154baa5b7509797b675b6a76497647062)) = box30664_12_gram70_run0 := by decide +kernel

private theorem box30664_12_gram70_run : box30664_12_gram68_right.bind (run row30664Orientation.signs 9 0x504154baa5b7509797b675b6a76497647062) = box30664_12_gram70_run0 :=
  box30664_12_gram70_run0_eq

def box30664_12_gram70 : Tree 12 := .close 9 0x504154baa5b7509797b675b6a76497647062
private theorem box30664_12_gram70_checked : box30664_12_gram70.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box30664_12_gram70_run (by decide +kernel)

def box30664_12_gram68 : Tree 12 := .split 33 0xb1a4b29421946094409263a942b7b4a773b692b6b294a674a76442b7b4a792b6a7b5a6b5a794b2949764a793409194bab3a964b742b7649797b675b6b596b294b492 6 7 (142265425513499) box30664_12_gram69 box30664_12_gram70
theorem box30664_12_gram68_checked : box30664_12_gram68.checkToFrom row30664Orientation.signs (fun _ => false) box30664_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box30664_12_gram68_run box30664_12_gram68_left_eq box30664_12_gram68_right_eq box30664_12_gram69_checked box30664_12_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
