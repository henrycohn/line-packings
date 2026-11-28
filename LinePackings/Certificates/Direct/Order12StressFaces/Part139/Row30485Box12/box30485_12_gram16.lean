module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box12.Bounds

/-! # Gram checks for row 30485 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram4_right.bind (run row30485Orientation.signs 11 0xb7a9b762765021507054605250414072705440515041))).map Grid.toRows)
private def box30485_12_gram16_run0 : Option (Grid 12) := box30485_12_gram16_run0Rows.map Grid.ofRows
private theorem box30485_12_gram16_run0_eq : (box30485_12_gram4_right.bind (run row30485Orientation.signs 11 0xb7a9b762765021507054605250414072705440515041)) = box30485_12_gram16_run0 := by decide +kernel

private theorem box30485_12_gram16_run : box30485_12_gram4_right.bind (run row30485Orientation.signs 11 0xb7a9b762765021507054605250414072705440515041) = box30485_12_gram16_run0 :=
  box30485_12_gram16_run0_eq

private def box30485_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram16_run0 0 0 5 6 (91925870301171) false).map Grid.toRows)
private def box30485_12_gram16_left : Option (Grid 12) := box30485_12_gram16_leftRows.map Grid.ofRows
private theorem box30485_12_gram16_left_eq : splitChild? row30485Orientation.signs box30485_12_gram16_run0 0 0 5 6 (91925870301171) false = box30485_12_gram16_left := by decide +kernel

private def box30485_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram16_run0 0 0 5 6 (91925870301171) true).map Grid.toRows)
private def box30485_12_gram16_right : Option (Grid 12) := box30485_12_gram16_rightRows.map Grid.ofRows
private theorem box30485_12_gram16_right_eq : splitChild? row30485Orientation.signs box30485_12_gram16_run0 0 0 5 6 (91925870301171) true = box30485_12_gram16_right := by decide +kernel

private def box30485_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram16_left.bind (run row30485Orientation.signs 6 0x547075404051706250626052))).map Grid.toRows)
private def box30485_12_gram17_run0 : Option (Grid 12) := box30485_12_gram17_run0Rows.map Grid.ofRows
private theorem box30485_12_gram17_run0_eq : (box30485_12_gram16_left.bind (run row30485Orientation.signs 6 0x547075404051706250626052)) = box30485_12_gram17_run0 := by decide +kernel

private theorem box30485_12_gram17_run : box30485_12_gram16_left.bind (run row30485Orientation.signs 6 0x547075404051706250626052) = box30485_12_gram17_run0 :=
  box30485_12_gram17_run0_eq

def box30485_12_gram17 : Tree 12 := .close 6 0x547075404051706250626052
private theorem box30485_12_gram17_checked : box30485_12_gram17.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box30485_12_gram17_run (by decide +kernel)

private def box30485_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram16_right.bind (run row30485Orientation.signs 32 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a154715470544072756254717451754150417120a1b742b6b475b175216576a461a4a564a154715470544072547174517541a1b7b1757154745171bab497a154b7627120b2652165a564))).map Grid.toRows)
private def box30485_12_gram18_run0 : Option (Grid 12) := box30485_12_gram18_run0Rows.map Grid.ofRows
private theorem box30485_12_gram18_run0_eq : (box30485_12_gram16_right.bind (run row30485Orientation.signs 32 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a154715470544072756254717451754150417120a1b742b6b475b175216576a461a4a564a154715470544072547174517541a1b7b1757154745171bab497a154b7627120b2652165a564)) = box30485_12_gram18_run0 := by decide +kernel

private def box30485_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram18_run0.bind (run row30485Orientation.signs 32 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a1547154705440727562))).map Grid.toRows)
private def box30485_12_gram18_run32 : Option (Grid 12) := box30485_12_gram18_run32Rows.map Grid.ofRows
private theorem box30485_12_gram18_run32_eq : (box30485_12_gram18_run0.bind (run row30485Orientation.signs 32 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a1547154705440727562)) = box30485_12_gram18_run32 := by decide +kernel

private def box30485_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram18_run32.bind (run row30485Orientation.signs 15 0x5074705440525042547150714071745175417120216565a4a57471547054))).map Grid.toRows)
private def box30485_12_gram18_run64 : Option (Grid 12) := box30485_12_gram18_run64Rows.map Grid.ofRows
private theorem box30485_12_gram18_run64_eq : (box30485_12_gram18_run32.bind (run row30485Orientation.signs 15 0x5074705440525042547150714071745175417120216565a4a57471547054)) = box30485_12_gram18_run64 := by decide +kernel

private theorem box30485_12_gram18_run : box30485_12_gram16_right.bind (run row30485Orientation.signs 79 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a154715470544072756254717451754150417120a1b742b6b475b175216576a461a4a564a154715470544072547174517541a1b7b1757154745171bab497a154b7627120b2652165a564) = box30485_12_gram18_run64 :=
  run_from_eq row30485Orientation.signs 32 47 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a154715470544072756254717451754150417120a1b742b6b475b175216576a461a4a564a154715470544072547174517541a1b7b1757154745171bab497a154b7627120b2652165a564 box30485_12_gram18_run0_eq (run_from_eq row30485Orientation.signs 32 15 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a1547154705440727562 box30485_12_gram18_run32_eq (box30485_12_gram18_run64_eq))

def box30485_12_gram18 : Tree 12 := .close 79 0x5074705440525042547150714071745175417120216565a4a57471547054405250425471745175415041712042b6b475216561a4a174705440727562504254717451754150417120a1b742b6b475216576a461a4a154715470544072756254717451754150417120a1b742b6b475b175216576a461a4a564a154715470544072547174517541a1b7b1757154745171bab497a154b7627120b2652165a564
private theorem box30485_12_gram18_checked : box30485_12_gram18.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box30485_12_gram18_run (by decide +kernel)

def box30485_12_gram16 : Tree 12 := .split 11 0xb7a9b762765021507054605250414072705440515041 5 6 (91925870301171) box30485_12_gram17 box30485_12_gram18
theorem box30485_12_gram16_checked : box30485_12_gram16.checkToFrom row30485Orientation.signs (fun _ => false) box30485_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_12_gram16_run box30485_12_gram16_left_eq box30485_12_gram16_right_eq box30485_12_gram17_checked box30485_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
