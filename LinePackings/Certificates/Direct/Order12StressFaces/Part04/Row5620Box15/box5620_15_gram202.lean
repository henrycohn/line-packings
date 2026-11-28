module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram201_left.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a39760979076769371936093907397639063))).map Grid.toRows)
private def box5620_15_gram202_run0 : Option (Grid 12) := box5620_15_gram202_run0Rows.map Grid.ofRows
private theorem box5620_15_gram202_run0_eq : (box5620_15_gram201_left.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a39760979076769371936093907397639063)) = box5620_15_gram202_run0 := by decide +kernel

private def box5620_15_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram202_run0.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a397))).map Grid.toRows)
private def box5620_15_gram202_run8 : Option (Grid 12) := box5620_15_gram202_run8Rows.map Grid.ofRows
private theorem box5620_15_gram202_run8_eq : (box5620_15_gram202_run0.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a397)) = box5620_15_gram202_run8 := by decide +kernel

private def box5620_15_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram202_run8.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093))).map Grid.toRows)
private def box5620_15_gram202_run16 : Option (Grid 12) := box5620_15_gram202_run16Rows.map Grid.ofRows
private theorem box5620_15_gram202_run16_eq : (box5620_15_gram202_run8.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093)) = box5620_15_gram202_run16 := by decide +kernel

private def box5620_15_gram202_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram202_run16.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0))).map Grid.toRows)
private def box5620_15_gram202_run24 : Option (Grid 12) := box5620_15_gram202_run24Rows.map Grid.ofRows
private theorem box5620_15_gram202_run24_eq : (box5620_15_gram202_run16.bind (run row5620Orientation.signs 8 0x72a5a295a291759072902190926195a0)) = box5620_15_gram202_run24 := by decide +kernel

private theorem box5620_15_gram202_run : box5620_15_gram201_left.bind (run row5620Orientation.signs 32 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a39760979076769371936093907397639063) = box5620_15_gram202_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a39760979076769371936093907397639063 box5620_15_gram202_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a397 box5620_15_gram202_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093 box5620_15_gram202_run16_eq (box5620_15_gram202_run24_eq)))

def box5620_15_gram202 : Tree 12 := .close 32 0x72a5a295a291759072902190926195a0219091306130a197a097907676937093a1739763a0635062931065a7a697a39760979076769371936093907397639063
theorem box5620_15_gram202_checked : box5620_15_gram202.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram201_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram202_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
