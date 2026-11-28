module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row6007Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 6007 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box6007_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row6007Pattern row6007Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box6007_7_start : Option (Grid 12) := box6007_7_startRows.map Grid.ofRows
private theorem box6007_7_start_eq : (some (angleStart row6007Pattern row6007Cuts (206373934487043, 206743370393976))) = box6007_7_start := by decide +kernel

private def box6007_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_start.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b374874332612130321064a964a843a8a384a843326121303210))).map Grid.toRows)
private def box6007_7_gram0_run0 : Option (Grid 12) := box6007_7_gram0_run0Rows.map Grid.ofRows
private theorem box6007_7_gram0_run0_eq : (box6007_7_start.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b374874332612130321064a964a843a8a384a843326121303210)) = box6007_7_gram0_run0 := by decide +kernel

private def box6007_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_run0.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b3748743326121303210))).map Grid.toRows)
private def box6007_7_gram0_run8 : Option (Grid 12) := box6007_7_gram0_run8Rows.map Grid.ofRows
private theorem box6007_7_gram0_run8_eq : (box6007_7_gram0_run0.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b3748743326121303210)) = box6007_7_gram0_run8 := by decide +kernel

private def box6007_7_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_run8.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b4838743326121303210))).map Grid.toRows)
private def box6007_7_gram0_run16 : Option (Grid 12) := box6007_7_gram0_run16Rows.map Grid.ofRows
private theorem box6007_7_gram0_run16_eq : (box6007_7_gram0_run8.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b4838743326121303210)) = box6007_7_gram0_run16 := by decide +kernel

private def box6007_7_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_run16.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4))).map Grid.toRows)
private def box6007_7_gram0_run24 : Option (Grid 12) := box6007_7_gram0_run24Rows.map Grid.ofRows
private theorem box6007_7_gram0_run24_eq : (box6007_7_gram0_run16.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4)) = box6007_7_gram0_run24 := by decide +kernel

private def box6007_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_run24.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b48371838143))).map Grid.toRows)
private def box6007_7_gram0_run32 : Option (Grid 12) := box6007_7_gram0_run32Rows.map Grid.ofRows
private theorem box6007_7_gram0_run32_eq : (box6007_7_gram0_run24.bind (run row6007Orientation.signs 8 0xa2865062603282913261403121303210a694a184b374a174b48371838143)) = box6007_7_gram0_run32 := by decide +kernel

private def box6007_7_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_run32.bind (run row6007Orientation.signs 7 0xa286506260328291326140312130))).map Grid.toRows)
private def box6007_7_gram0_run40 : Option (Grid 12) := box6007_7_gram0_run40Rows.map Grid.ofRows
private theorem box6007_7_gram0_run40_eq : (box6007_7_gram0_run32.bind (run row6007Orientation.signs 7 0xa286506260328291326140312130)) = box6007_7_gram0_run40 := by decide +kernel

private theorem box6007_7_gram0_run : box6007_7_start.bind (run row6007Orientation.signs 47 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b374874332612130321064a964a843a8a384a843326121303210) = box6007_7_gram0_run40 :=
  run_from_eq row6007Orientation.signs 8 39 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b374874332612130321064a964a843a8a384a843326121303210 box6007_7_gram0_run0_eq (run_from_eq row6007Orientation.signs 8 31 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b3748743326121303210 box6007_7_gram0_run8_eq (run_from_eq row6007Orientation.signs 8 23 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b4838743326121303210 box6007_7_gram0_run16_eq (run_from_eq row6007Orientation.signs 8 15 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4 box6007_7_gram0_run24_eq (run_from_eq row6007Orientation.signs 8 7 0xa2865062603282913261403121303210a694a184b374a174b48371838143 box6007_7_gram0_run32_eq (box6007_7_gram0_run40_eq)))))

private def box6007_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_7_gram0_run40 0 0 1 5 (53653818843990) false).map Grid.toRows)
private def box6007_7_gram0_left : Option (Grid 12) := box6007_7_gram0_leftRows.map Grid.ofRows
private theorem box6007_7_gram0_left_eq : splitChild? row6007Orientation.signs box6007_7_gram0_run40 0 0 1 5 (53653818843990) false = box6007_7_gram0_left := by decide +kernel

private def box6007_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_7_gram0_run40 0 0 1 5 (53653818843990) true).map Grid.toRows)
private def box6007_7_gram0_right : Option (Grid 12) := box6007_7_gram0_rightRows.map Grid.ofRows
private theorem box6007_7_gram0_right_eq : splitChild? row6007Orientation.signs box6007_7_gram0_run40 0 0 1 5 (53653818843990) true = box6007_7_gram0_right := by decide +kernel

private def box6007_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_left.bind (run row6007Orientation.signs 8 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b73261754021303210546132615041213032105192))).map Grid.toRows)
private def box6007_7_gram1_run0 : Option (Grid 12) := box6007_7_gram1_run0Rows.map Grid.ofRows
private theorem box6007_7_gram1_run0_eq : (box6007_7_gram0_left.bind (run row6007Orientation.signs 8 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b73261754021303210546132615041213032105192)) = box6007_7_gram1_run0 := by decide +kernel

private def box6007_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram1_run0.bind (run row6007Orientation.signs 8 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b732617540))).map Grid.toRows)
private def box6007_7_gram1_run8 : Option (Grid 12) := box6007_7_gram1_run8Rows.map Grid.ofRows
private theorem box6007_7_gram1_run8_eq : (box6007_7_gram1_run0.bind (run row6007Orientation.signs 8 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b732617540)) = box6007_7_gram1_run8 := by decide +kernel

private def box6007_7_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram1_run8.bind (run row6007Orientation.signs 8 0xa291a154548385a353b77543534175405483519221303210))).map Grid.toRows)
private def box6007_7_gram1_run16 : Option (Grid 12) := box6007_7_gram1_run16Rows.map Grid.ofRows
private theorem box6007_7_gram1_run16_eq : (box6007_7_gram1_run8.bind (run row6007Orientation.signs 8 0xa291a154548385a353b77543534175405483519221303210)) = box6007_7_gram1_run16 := by decide +kernel

private def box6007_7_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram1_run16.bind (run row6007Orientation.signs 4 0xa291a154548385a3))).map Grid.toRows)
private def box6007_7_gram1_run24 : Option (Grid 12) := box6007_7_gram1_run24Rows.map Grid.ofRows
private theorem box6007_7_gram1_run24_eq : (box6007_7_gram1_run16.bind (run row6007Orientation.signs 4 0xa291a154548385a3)) = box6007_7_gram1_run24 := by decide +kernel

private theorem box6007_7_gram1_run : box6007_7_gram0_left.bind (run row6007Orientation.signs 28 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b73261754021303210546132615041213032105192) = box6007_7_gram1_run24 :=
  run_from_eq row6007Orientation.signs 8 20 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b73261754021303210546132615041213032105192 box6007_7_gram1_run0_eq (run_from_eq row6007Orientation.signs 8 12 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b732617540 box6007_7_gram1_run8_eq (run_from_eq row6007Orientation.signs 8 4 0xa291a154548385a353b77543534175405483519221303210 box6007_7_gram1_run16_eq (box6007_7_gram1_run24_eq)))

private def box6007_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_7_gram1_run24 0 0 10 11 (154434785267188) false).map Grid.toRows)
private def box6007_7_gram1_left : Option (Grid 12) := box6007_7_gram1_leftRows.map Grid.ofRows
private theorem box6007_7_gram1_left_eq : splitChild? row6007Orientation.signs box6007_7_gram1_run24 0 0 10 11 (154434785267188) false = box6007_7_gram1_left := by decide +kernel

private def box6007_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6007Orientation.signs box6007_7_gram1_run24 0 0 10 11 (154434785267188) true).map Grid.toRows)
private def box6007_7_gram1_right : Option (Grid 12) := box6007_7_gram1_rightRows.map Grid.ofRows
private theorem box6007_7_gram1_right_eq : splitChild? row6007Orientation.signs box6007_7_gram1_run24 0 0 10 11 (154434785267188) true = box6007_7_gram1_right := by decide +kernel

private def box6007_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram1_left.bind (run row6007Orientation.signs 8 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53a8438743534143a8a3b753b7b3a7ba53))).map Grid.toRows)
private def box6007_7_gram2_run0 : Option (Grid 12) := box6007_7_gram2_run0Rows.map Grid.ofRows
private theorem box6007_7_gram2_run0_eq : (box6007_7_gram1_left.bind (run row6007Orientation.signs 8 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53a8438743534143a8a3b753b7b3a7ba53)) = box6007_7_gram2_run0 := by decide +kernel

private def box6007_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram2_run0.bind (run row6007Orientation.signs 8 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53))).map Grid.toRows)
private def box6007_7_gram2_run8 : Option (Grid 12) := box6007_7_gram2_run8Rows.map Grid.ofRows
private theorem box6007_7_gram2_run8_eq : (box6007_7_gram2_run0.bind (run row6007Orientation.signs 8 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53)) = box6007_7_gram2_run8 := by decide +kernel

private def box6007_7_gram2_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram2_run8.bind (run row6007Orientation.signs 8 0x534143a8a3b753b7b3a7b387ba53a843874351925341))).map Grid.toRows)
private def box6007_7_gram2_run16 : Option (Grid 12) := box6007_7_gram2_run16Rows.map Grid.ofRows
private theorem box6007_7_gram2_run16_eq : (box6007_7_gram2_run8.bind (run row6007Orientation.signs 8 0x534143a8a3b753b7b3a7b387ba53a843874351925341)) = box6007_7_gram2_run16 := by decide +kernel

private def box6007_7_gram2_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram2_run16.bind (run row6007Orientation.signs 3 0x534143a8a3b7))).map Grid.toRows)
private def box6007_7_gram2_run24 : Option (Grid 12) := box6007_7_gram2_run24Rows.map Grid.ofRows
private theorem box6007_7_gram2_run24_eq : (box6007_7_gram2_run16.bind (run row6007Orientation.signs 3 0x534143a8a3b7)) = box6007_7_gram2_run24 := by decide +kernel

private theorem box6007_7_gram2_run : box6007_7_gram1_left.bind (run row6007Orientation.signs 27 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53a8438743534143a8a3b753b7b3a7ba53) = box6007_7_gram2_run24 :=
  run_from_eq row6007Orientation.signs 8 19 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53a8438743534143a8a3b753b7b3a7ba53 box6007_7_gram2_run0_eq (run_from_eq row6007Orientation.signs 8 11 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53 box6007_7_gram2_run8_eq (run_from_eq row6007Orientation.signs 8 3 0x534143a8a3b753b7b3a7b387ba53a843874351925341 box6007_7_gram2_run16_eq (box6007_7_gram2_run24_eq)))

def box6007_7_gram2 : Tree 12 := .close 27 0x534143a8a3b753b7b3a7b387ba53a843874351925341213043a8a3b753b7b3a7b38732a5ba53a8438743534143a8a3b753b7b3a7ba53
private theorem box6007_7_gram2_checked : box6007_7_gram2.checkToFrom row6007Orientation.signs (fun _ => false) box6007_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box6007_7_gram2_run (by decide +kernel)

private def box6007_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53))).map Grid.toRows)
private def box6007_7_gram3_run0 : Option (Grid 12) := box6007_7_gram3_run0Rows.map Grid.ofRows
private theorem box6007_7_gram3_run0_eq : (box6007_7_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53)) = box6007_7_gram3_run0 := by decide +kernel

private theorem box6007_7_gram3_run : box6007_7_gram1_right.bind (run row6007Orientation.signs 2 0xb0a4ba53) = box6007_7_gram3_run0 :=
  box6007_7_gram3_run0_eq

def box6007_7_gram3 : Tree 12 := .close 2 0xb0a4ba53
private theorem box6007_7_gram3_checked : box6007_7_gram3.checkToFrom row6007Orientation.signs (fun _ => false) box6007_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box6007_7_gram3_run (by decide +kernel)

def box6007_7_gram1 : Tree 12 := .split 28 0xa291a154548385a353b7754353417540548351922130321085a3326153412130321053b73261754021303210546132615041213032105192 10 11 (154434785267188) box6007_7_gram2 box6007_7_gram3
private theorem box6007_7_gram1_checked : box6007_7_gram1.checkToFrom row6007Orientation.signs (fun _ => false) box6007_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box6007_7_gram1_run box6007_7_gram1_left_eq box6007_7_gram1_right_eq box6007_7_gram2_checked box6007_7_gram3_checked

private def box6007_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6007_7_gram0_right.bind (run row6007Orientation.signs 6 0x21a521955192213051203210))).map Grid.toRows)
private def box6007_7_gram4_run0 : Option (Grid 12) := box6007_7_gram4_run0Rows.map Grid.ofRows
private theorem box6007_7_gram4_run0_eq : (box6007_7_gram0_right.bind (run row6007Orientation.signs 6 0x21a521955192213051203210)) = box6007_7_gram4_run0 := by decide +kernel

private theorem box6007_7_gram4_run : box6007_7_gram0_right.bind (run row6007Orientation.signs 6 0x21a521955192213051203210) = box6007_7_gram4_run0 :=
  box6007_7_gram4_run0_eq

def box6007_7_gram4 : Tree 12 := .close 6 0x21a521955192213051203210
private theorem box6007_7_gram4_checked : box6007_7_gram4.checkToFrom row6007Orientation.signs (fun _ => false) box6007_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box6007_7_gram4_run (by decide +kernel)

def box6007_7_gram0 : Tree 12 := .split 47 0xa2865062603282913261403121303210a694a184b374a174b4837183814332612130321064a9b3874387819698a4a694b3749864b483874332612130321064a94387a694b374874332612130321064a964a843a8a384a843326121303210 1 5 (53653818843990) box6007_7_gram1 box6007_7_gram4
private theorem box6007_7_gram0_checked : box6007_7_gram0.checkToFrom row6007Orientation.signs (fun _ => false) box6007_7_start = true :=
  Tree.checkToFrom_split_eq box6007_7_gram0_run box6007_7_gram0_left_eq box6007_7_gram0_right_eq box6007_7_gram1_checked box6007_7_gram4_checked

def box6007_7 : CoherenceTree 12 := .box box6007_7_gram0

theorem box6007_7_checked : box6007_7.withAngles row6007Pattern row6007Orientation.signs row6007Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row6007Pattern) (s := row6007Orientation.signs) (cuts := row6007Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box6007_7_gram0)
    box6007_7_start_eq box6007_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
