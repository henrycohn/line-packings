module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box13.Bounds

/-! # Gram checks for row 30485 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram4_right.bind (run row30485Orientation.signs 7 0x2150705450414072705440515041))).map Grid.toRows)
private def box30485_13_gram20_run0 : Option (Grid 12) := box30485_13_gram20_run0Rows.map Grid.ofRows
private theorem box30485_13_gram20_run0_eq : (box30485_13_gram4_right.bind (run row30485Orientation.signs 7 0x2150705450414072705440515041)) = box30485_13_gram20_run0 := by decide +kernel

private theorem box30485_13_gram20_run : box30485_13_gram4_right.bind (run row30485Orientation.signs 7 0x2150705450414072705440515041) = box30485_13_gram20_run0 :=
  box30485_13_gram20_run0_eq

private def box30485_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram20_run0 0 0 5 6 (91680138389207) false).map Grid.toRows)
private def box30485_13_gram20_left : Option (Grid 12) := box30485_13_gram20_leftRows.map Grid.ofRows
private theorem box30485_13_gram20_left_eq : splitChild? row30485Orientation.signs box30485_13_gram20_run0 0 0 5 6 (91680138389207) false = box30485_13_gram20_left := by decide +kernel

private def box30485_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram20_run0 0 0 5 6 (91680138389207) true).map Grid.toRows)
private def box30485_13_gram20_right : Option (Grid 12) := box30485_13_gram20_rightRows.map Grid.ofRows
private theorem box30485_13_gram20_right_eq : splitChild? row30485Orientation.signs box30485_13_gram20_run0 0 0 5 6 (91680138389207) true = box30485_13_gram20_right := by decide +kernel

private def box30485_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram20_left.bind (run row30485Orientation.signs 31 0x7054507140717451405154707540712040752165507471546154705440727451504154707540712071654072745140512150712021657062506260527650))).map Grid.toRows)
private def box30485_13_gram21_run0 : Option (Grid 12) := box30485_13_gram21_run0Rows.map Grid.ofRows
private theorem box30485_13_gram21_run0_eq : (box30485_13_gram20_left.bind (run row30485Orientation.signs 31 0x7054507140717451405154707540712040752165507471546154705440727451504154707540712071654072745140512150712021657062506260527650)) = box30485_13_gram21_run0 := by decide +kernel

private theorem box30485_13_gram21_run : box30485_13_gram20_left.bind (run row30485Orientation.signs 31 0x7054507140717451405154707540712040752165507471546154705440727451504154707540712071654072745140512150712021657062506260527650) = box30485_13_gram21_run0 :=
  box30485_13_gram21_run0_eq

def box30485_13_gram21 : Tree 12 := .close 31 0x7054507140717451405154707540712040752165507471546154705440727451504154707540712071654072745140512150712021657062506260527650
private theorem box30485_13_gram21_checked : box30485_13_gram21.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30485_13_gram21_run (by decide +kernel)

private def box30485_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram20_right.bind (run row30485Orientation.signs 9 0x71bab7a9a154b7627120b2652165a5647650))).map Grid.toRows)
private def box30485_13_gram22_run0 : Option (Grid 12) := box30485_13_gram22_run0Rows.map Grid.ofRows
private theorem box30485_13_gram22_run0_eq : (box30485_13_gram20_right.bind (run row30485Orientation.signs 9 0x71bab7a9a154b7627120b2652165a5647650)) = box30485_13_gram22_run0 := by decide +kernel

private theorem box30485_13_gram22_run : box30485_13_gram20_right.bind (run row30485Orientation.signs 9 0x71bab7a9a154b7627120b2652165a5647650) = box30485_13_gram22_run0 :=
  box30485_13_gram22_run0_eq

private def box30485_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram22_run0 0 0 4 5 (79262193222307) false).map Grid.toRows)
private def box30485_13_gram22_left : Option (Grid 12) := box30485_13_gram22_leftRows.map Grid.ofRows
private theorem box30485_13_gram22_left_eq : splitChild? row30485Orientation.signs box30485_13_gram22_run0 0 0 4 5 (79262193222307) false = box30485_13_gram22_left := by decide +kernel

private def box30485_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram22_run0 0 0 4 5 (79262193222307) true).map Grid.toRows)
private def box30485_13_gram22_right : Option (Grid 12) := box30485_13_gram22_rightRows.map Grid.ofRows
private theorem box30485_13_gram22_right_eq : splitChild? row30485Orientation.signs box30485_13_gram22_run0 0 0 4 5 (79262193222307) true = box30485_13_gram22_right := by decide +kernel

private def box30485_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram22_left.bind (run row30485Orientation.signs 32 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174a154715470544072405250427451754150417120a1b742b6b475b1757154215470544072745175415041712042b6b465715421547054407242b6b475b465a564))).map Grid.toRows)
private def box30485_13_gram23_run0 : Option (Grid 12) := box30485_13_gram23_run0Rows.map Grid.ofRows
private theorem box30485_13_gram23_run0_eq : (box30485_13_gram22_left.bind (run row30485Orientation.signs 32 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174a154715470544072405250427451754150417120a1b742b6b475b1757154215470544072745175415041712042b6b465715421547054407242b6b475b465a564)) = box30485_13_gram23_run0 := by decide +kernel

private def box30485_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram23_run0.bind (run row30485Orientation.signs 28 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174))).map Grid.toRows)
private def box30485_13_gram23_run32 : Option (Grid 12) := box30485_13_gram23_run32Rows.map Grid.ofRows
private theorem box30485_13_gram23_run32_eq : (box30485_13_gram23_run0.bind (run row30485Orientation.signs 28 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174)) = box30485_13_gram23_run32 := by decide +kernel

private theorem box30485_13_gram23_run : box30485_13_gram22_left.bind (run row30485Orientation.signs 60 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174a154715470544072405250427451754150417120a1b742b6b475b1757154215470544072745175415041712042b6b465715421547054407242b6b475b465a564) = box30485_13_gram23_run32 :=
  run_from_eq row30485Orientation.signs 32 28 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174a154715470544072405250427451754150417120a1b742b6b475b1757154215470544072745175415041712042b6b465715421547054407242b6b475b465a564 box30485_13_gram23_run0_eq (box30485_13_gram23_run32_eq)

def box30485_13_gram23 : Tree 12 := .close 60 0x207575a4a564705440525042547150714071745175417120216565a4a5747154705450425471745175415041712042b6b475216561a4a174a154715470544072405250427451754150417120a1b742b6b475b1757154215470544072745175415041712042b6b465715421547054407242b6b475b465a564
private theorem box30485_13_gram23_checked : box30485_13_gram23.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box30485_13_gram23_run (by decide +kernel)

private def box30485_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram22_right.bind (run row30485Orientation.signs 6 0x507470547451405175415041))).map Grid.toRows)
private def box30485_13_gram24_run0 : Option (Grid 12) := box30485_13_gram24_run0Rows.map Grid.ofRows
private theorem box30485_13_gram24_run0_eq : (box30485_13_gram22_right.bind (run row30485Orientation.signs 6 0x507470547451405175415041)) = box30485_13_gram24_run0 := by decide +kernel

private theorem box30485_13_gram24_run : box30485_13_gram22_right.bind (run row30485Orientation.signs 6 0x507470547451405175415041) = box30485_13_gram24_run0 :=
  box30485_13_gram24_run0_eq

def box30485_13_gram24 : Tree 12 := .close 6 0x507470547451405175415041
private theorem box30485_13_gram24_checked : box30485_13_gram24.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box30485_13_gram24_run (by decide +kernel)

def box30485_13_gram22 : Tree 12 := .split 9 0x71bab7a9a154b7627120b2652165a5647650 4 5 (79262193222307) box30485_13_gram23 box30485_13_gram24
private theorem box30485_13_gram22_checked : box30485_13_gram22.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box30485_13_gram22_run box30485_13_gram22_left_eq box30485_13_gram22_right_eq box30485_13_gram23_checked box30485_13_gram24_checked

def box30485_13_gram20 : Tree 12 := .split 7 0x2150705450414072705440515041 5 6 (91680138389207) box30485_13_gram21 box30485_13_gram22
theorem box30485_13_gram20_checked : box30485_13_gram20.checkToFrom row30485Orientation.signs (fun _ => false) box30485_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_13_gram20_run box30485_13_gram20_left_eq box30485_13_gram20_right_eq box30485_13_gram21_checked box30485_13_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
