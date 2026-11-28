module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.Bounds

/-! # Gram checks for row 30485 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram4_right.bind (run row30485Orientation.signs 7 0x2150705450414072705440515041))).map Grid.toRows)
private def box30485_14_gram26_run0 : Option (Grid 12) := box30485_14_gram26_run0Rows.map Grid.ofRows
private theorem box30485_14_gram26_run0_eq : (box30485_14_gram4_right.bind (run row30485Orientation.signs 7 0x2150705450414072705440515041)) = box30485_14_gram26_run0 := by decide +kernel

private theorem box30485_14_gram26_run : box30485_14_gram4_right.bind (run row30485Orientation.signs 7 0x2150705450414072705440515041) = box30485_14_gram26_run0 :=
  box30485_14_gram26_run0_eq

private def box30485_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram26_run0 0 0 5 6 (91422425083605) false).map Grid.toRows)
private def box30485_14_gram26_left : Option (Grid 12) := box30485_14_gram26_leftRows.map Grid.ofRows
private theorem box30485_14_gram26_left_eq : splitChild? row30485Orientation.signs box30485_14_gram26_run0 0 0 5 6 (91422425083605) false = box30485_14_gram26_left := by decide +kernel

private def box30485_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram26_run0 0 0 5 6 (91422425083605) true).map Grid.toRows)
private def box30485_14_gram26_right : Option (Grid 12) := box30485_14_gram26_rightRows.map Grid.ofRows
private theorem box30485_14_gram26_right_eq : splitChild? row30485Orientation.signs box30485_14_gram26_run0 0 0 5 6 (91422425083605) true = box30485_14_gram26_right := by decide +kernel

private def box30485_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram26_left.bind (run row30485Orientation.signs 32 0x75407420751042b6b4754075507471547054504154707450754040a660525471504175407120a0b740a6ba60a0b7a064a054b762b0524051b7a9a0b7b2652165b065a564b7627062506260527650))).map Grid.toRows)
private def box30485_14_gram27_run0 : Option (Grid 12) := box30485_14_gram27_run0Rows.map Grid.ofRows
private theorem box30485_14_gram27_run0_eq : (box30485_14_gram26_left.bind (run row30485Orientation.signs 32 0x75407420751042b6b4754075507471547054504154707450754040a660525471504175407120a0b740a6ba60a0b7a064a054b762b0524051b7a9a0b7b2652165b065a564b7627062506260527650)) = box30485_14_gram27_run0 := by decide +kernel

private def box30485_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram27_run0.bind (run row30485Orientation.signs 7 0x75407420751042b6b47540755074))).map Grid.toRows)
private def box30485_14_gram27_run32 : Option (Grid 12) := box30485_14_gram27_run32Rows.map Grid.ofRows
private theorem box30485_14_gram27_run32_eq : (box30485_14_gram27_run0.bind (run row30485Orientation.signs 7 0x75407420751042b6b47540755074)) = box30485_14_gram27_run32 := by decide +kernel

private theorem box30485_14_gram27_run : box30485_14_gram26_left.bind (run row30485Orientation.signs 39 0x75407420751042b6b4754075507471547054504154707450754040a660525471504175407120a0b740a6ba60a0b7a064a054b762b0524051b7a9a0b7b2652165b065a564b7627062506260527650) = box30485_14_gram27_run32 :=
  run_from_eq row30485Orientation.signs 32 7 0x75407420751042b6b4754075507471547054504154707450754040a660525471504175407120a0b740a6ba60a0b7a064a054b762b0524051b7a9a0b7b2652165b065a564b7627062506260527650 box30485_14_gram27_run0_eq (box30485_14_gram27_run32_eq)

def box30485_14_gram27 : Tree 12 := .close 39 0x75407420751042b6b4754075507471547054504154707450754040a660525471504175407120a0b740a6ba60a0b7a064a054b762b0524051b7a9a0b7b2652165b065a564b7627062506260527650
private theorem box30485_14_gram27_checked : box30485_14_gram27.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box30485_14_gram27_run (by decide +kernel)

private def box30485_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram26_right.bind (run row30485Orientation.signs 9 0x71bab7a9a154b7627120b2652165a5647650))).map Grid.toRows)
private def box30485_14_gram28_run0 : Option (Grid 12) := box30485_14_gram28_run0Rows.map Grid.ofRows
private theorem box30485_14_gram28_run0_eq : (box30485_14_gram26_right.bind (run row30485Orientation.signs 9 0x71bab7a9a154b7627120b2652165a5647650)) = box30485_14_gram28_run0 := by decide +kernel

private theorem box30485_14_gram28_run : box30485_14_gram26_right.bind (run row30485Orientation.signs 9 0x71bab7a9a154b7627120b2652165a5647650) = box30485_14_gram28_run0 :=
  box30485_14_gram28_run0_eq

private def box30485_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram28_run0 0 0 4 5 (79062393365610) false).map Grid.toRows)
private def box30485_14_gram28_left : Option (Grid 12) := box30485_14_gram28_leftRows.map Grid.ofRows
private theorem box30485_14_gram28_left_eq : splitChild? row30485Orientation.signs box30485_14_gram28_run0 0 0 4 5 (79062393365610) false = box30485_14_gram28_left := by decide +kernel

private def box30485_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram28_run0 0 0 4 5 (79062393365610) true).map Grid.toRows)
private def box30485_14_gram28_right : Option (Grid 12) := box30485_14_gram28_rightRows.map Grid.ofRows
private theorem box30485_14_gram28_right_eq : splitChild? row30485Orientation.signs box30485_14_gram28_run0 0 0 4 5 (79062393365610) true = box30485_14_gram28_right := by decide +kernel

private def box30485_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram28_left.bind (run row30485Orientation.signs 32 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b475715470544072405250427451754150417120715421547054407274517541712042b6b46521547054504142b6b4754072745175417120b4654265a564715421547054))).map Grid.toRows)
private def box30485_14_gram29_run0 : Option (Grid 12) := box30485_14_gram29_run0Rows.map Grid.ofRows
private theorem box30485_14_gram29_run0_eq : (box30485_14_gram28_left.bind (run row30485Orientation.signs 32 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b475715470544072405250427451754150417120715421547054407274517541712042b6b46521547054504142b6b4754072745175417120b4654265a564715421547054)) = box30485_14_gram29_run0 := by decide +kernel

private def box30485_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram29_run0.bind (run row30485Orientation.signs 32 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b4757154))).map Grid.toRows)
private def box30485_14_gram29_run32 : Option (Grid 12) := box30485_14_gram29_run32Rows.map Grid.ofRows
private theorem box30485_14_gram29_run32_eq : (box30485_14_gram29_run0.bind (run row30485Orientation.signs 32 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b4757154)) = box30485_14_gram29_run32 := by decide +kernel

private def box30485_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram29_run32.bind (run row30485Orientation.signs 25 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072))).map Grid.toRows)
private def box30485_14_gram29_run64 : Option (Grid 12) := box30485_14_gram29_run64Rows.map Grid.ofRows
private theorem box30485_14_gram29_run64_eq : (box30485_14_gram29_run32.bind (run row30485Orientation.signs 25 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072)) = box30485_14_gram29_run64 := by decide +kernel

private theorem box30485_14_gram29_run : box30485_14_gram28_left.bind (run row30485Orientation.signs 89 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b475715470544072405250427451754150417120715421547054407274517541712042b6b46521547054504142b6b4754072745175417120b4654265a564715421547054) = box30485_14_gram29_run64 :=
  run_from_eq row30485Orientation.signs 32 57 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b475715470544072405250427451754150417120715421547054407274517541712042b6b46521547054504142b6b4754072745175417120b4654265a564715421547054 box30485_14_gram29_run0_eq (run_from_eq row30485Orientation.signs 32 25 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b4757154 box30485_14_gram29_run32_eq (box30485_14_gram29_run64_eq))

def box30485_14_gram29 : Tree 12 := .close 89 0x75417120216565a461a4a574a174a15470545042547140717451405175415041712042b6b475216565a4a574a56471544072504254714071b761745170517541712042b6b475216576a461a4a174a1547154705454717451405175415041712050427051754121507120a1b742b6b475715470544072405250427451754150417120715421547054407274517541712042b6b46521547054504142b6b4754072745175417120b4654265a564715421547054
private theorem box30485_14_gram29_checked : box30485_14_gram29.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box30485_14_gram29_run (by decide +kernel)

private def box30485_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram28_right.bind (run row30485Orientation.signs 5 0x75405074705440515041))).map Grid.toRows)
private def box30485_14_gram30_run0 : Option (Grid 12) := box30485_14_gram30_run0Rows.map Grid.ofRows
private theorem box30485_14_gram30_run0_eq : (box30485_14_gram28_right.bind (run row30485Orientation.signs 5 0x75405074705440515041)) = box30485_14_gram30_run0 := by decide +kernel

private theorem box30485_14_gram30_run : box30485_14_gram28_right.bind (run row30485Orientation.signs 5 0x75405074705440515041) = box30485_14_gram30_run0 :=
  box30485_14_gram30_run0_eq

def box30485_14_gram30 : Tree 12 := .close 5 0x75405074705440515041
private theorem box30485_14_gram30_checked : box30485_14_gram30.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box30485_14_gram30_run (by decide +kernel)

def box30485_14_gram28 : Tree 12 := .split 9 0x71bab7a9a154b7627120b2652165a5647650 4 5 (79062393365610) box30485_14_gram29 box30485_14_gram30
private theorem box30485_14_gram28_checked : box30485_14_gram28.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box30485_14_gram28_run box30485_14_gram28_left_eq box30485_14_gram28_right_eq box30485_14_gram29_checked box30485_14_gram30_checked

def box30485_14_gram26 : Tree 12 := .split 7 0x2150705450414072705440515041 5 6 (91422425083605) box30485_14_gram27 box30485_14_gram28
theorem box30485_14_gram26_checked : box30485_14_gram26.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_14_gram26_run box30485_14_gram26_left_eq box30485_14_gram26_right_eq box30485_14_gram27_checked box30485_14_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
