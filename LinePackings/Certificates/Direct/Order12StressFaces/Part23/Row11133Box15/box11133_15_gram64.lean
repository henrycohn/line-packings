module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box15.Bounds

/-! # Gram checks for row 11133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11133_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631))).map Grid.toRows)
private def box11133_15_gram64_run0 : Option (Grid 12) := box11133_15_gram64_run0Rows.map Grid.ofRows
private theorem box11133_15_gram64_run0_eq : (box11133_15_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631)) = box11133_15_gram64_run0 := by decide +kernel

private theorem box11133_15_gram64_run : box11133_15_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631) = box11133_15_gram64_run0 :=
  box11133_15_gram64_run0_eq

private def box11133_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram64_run0 0 0 3 4 (73759057668231) false).map Grid.toRows)
private def box11133_15_gram64_left : Option (Grid 12) := box11133_15_gram64_leftRows.map Grid.ofRows
private theorem box11133_15_gram64_left_eq : splitChild? row11133Orientation.signs box11133_15_gram64_run0 0 0 3 4 (73759057668231) false = box11133_15_gram64_left := by decide +kernel

private def box11133_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram64_run0 0 0 3 4 (73759057668231) true).map Grid.toRows)
private def box11133_15_gram64_right : Option (Grid 12) := box11133_15_gram64_rightRows.map Grid.ofRows
private theorem box11133_15_gram64_right_eq : splitChild? row11133Orientation.signs box11133_15_gram64_run0 0 0 3 4 (73759057668231) true = box11133_15_gram64_right := by decide +kernel

private theorem box11133_15_gram65_run : box11133_15_gram64_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram64_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram64_left

private def box11133_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram64_left 0 0 3 6 (135255579751968) false).map Grid.toRows)
private def box11133_15_gram65_left : Option (Grid 12) := box11133_15_gram65_leftRows.map Grid.ofRows
private theorem box11133_15_gram65_left_eq : splitChild? row11133Orientation.signs box11133_15_gram64_left 0 0 3 6 (135255579751968) false = box11133_15_gram65_left := by decide +kernel

private def box11133_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram64_left 0 0 3 6 (135255579751968) true).map Grid.toRows)
private def box11133_15_gram65_right : Option (Grid 12) := box11133_15_gram65_rightRows.map Grid.ofRows
private theorem box11133_15_gram65_right_eq : splitChild? row11133Orientation.signs box11133_15_gram64_left 0 0 3 6 (135255579751968) true = box11133_15_gram65_right := by decide +kernel

private theorem box11133_15_gram66_run : box11133_15_gram65_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram65_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram65_left

private def box11133_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram65_left 0 0 3 4 (51817714810916) false).map Grid.toRows)
private def box11133_15_gram66_left : Option (Grid 12) := box11133_15_gram66_leftRows.map Grid.ofRows
private theorem box11133_15_gram66_left_eq : splitChild? row11133Orientation.signs box11133_15_gram65_left 0 0 3 4 (51817714810916) false = box11133_15_gram66_left := by decide +kernel

private def box11133_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram65_left 0 0 3 4 (51817714810916) true).map Grid.toRows)
private def box11133_15_gram66_right : Option (Grid 12) := box11133_15_gram66_rightRows.map Grid.ofRows
private theorem box11133_15_gram66_right_eq : splitChild? row11133Orientation.signs box11133_15_gram65_left 0 0 3 4 (51817714810916) true = box11133_15_gram66_right := by decide +kernel

private def box11133_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram66_left.bind (run row11133Orientation.signs 7 0x3210213032102130321021303264))).map Grid.toRows)
private def box11133_15_gram67_run0 : Option (Grid 12) := box11133_15_gram67_run0Rows.map Grid.ofRows
private theorem box11133_15_gram67_run0_eq : (box11133_15_gram66_left.bind (run row11133Orientation.signs 7 0x3210213032102130321021303264)) = box11133_15_gram67_run0 := by decide +kernel

private theorem box11133_15_gram67_run : box11133_15_gram66_left.bind (run row11133Orientation.signs 7 0x3210213032102130321021303264) = box11133_15_gram67_run0 :=
  box11133_15_gram67_run0_eq

private def box11133_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram67_run0 0 0 3 6 (123401546481374) false).map Grid.toRows)
private def box11133_15_gram67_left : Option (Grid 12) := box11133_15_gram67_leftRows.map Grid.ofRows
private theorem box11133_15_gram67_left_eq : splitChild? row11133Orientation.signs box11133_15_gram67_run0 0 0 3 6 (123401546481374) false = box11133_15_gram67_left := by decide +kernel

private def box11133_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram67_run0 0 0 3 6 (123401546481374) true).map Grid.toRows)
private def box11133_15_gram67_right : Option (Grid 12) := box11133_15_gram67_rightRows.map Grid.ofRows
private theorem box11133_15_gram67_right_eq : splitChild? row11133Orientation.signs box11133_15_gram67_run0 0 0 3 6 (123401546481374) true = box11133_15_gram67_right := by decide +kernel

private theorem box11133_15_gram68_run : box11133_15_gram67_left.bind (run row11133Orientation.signs 0 0x0) = box11133_15_gram67_left :=
  run_from_zero row11133Orientation.signs 0 box11133_15_gram67_left

private def box11133_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram67_left 0 0 3 4 (40847043382259) false).map Grid.toRows)
private def box11133_15_gram68_left : Option (Grid 12) := box11133_15_gram68_leftRows.map Grid.ofRows
private theorem box11133_15_gram68_left_eq : splitChild? row11133Orientation.signs box11133_15_gram67_left 0 0 3 4 (40847043382259) false = box11133_15_gram68_left := by decide +kernel

private def box11133_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram67_left 0 0 3 4 (40847043382259) true).map Grid.toRows)
private def box11133_15_gram68_right : Option (Grid 12) := box11133_15_gram68_rightRows.map Grid.ofRows
private theorem box11133_15_gram68_right_eq : splitChild? row11133Orientation.signs box11133_15_gram67_left 0 0 3 4 (40847043382259) true = box11133_15_gram68_right := by decide +kernel

private def box11133_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram68_left.bind (run row11133Orientation.signs 10 0x3210a39721303210213097649364326474634031))).map Grid.toRows)
private def box11133_15_gram69_run0 : Option (Grid 12) := box11133_15_gram69_run0Rows.map Grid.ofRows
private theorem box11133_15_gram69_run0_eq : (box11133_15_gram68_left.bind (run row11133Orientation.signs 10 0x3210a39721303210213097649364326474634031)) = box11133_15_gram69_run0 := by decide +kernel

private theorem box11133_15_gram69_run : box11133_15_gram68_left.bind (run row11133Orientation.signs 10 0x3210a39721303210213097649364326474634031) = box11133_15_gram69_run0 :=
  box11133_15_gram69_run0_eq

private def box11133_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram69_run0 0 0 3 6 (117474529846077) false).map Grid.toRows)
private def box11133_15_gram69_left : Option (Grid 12) := box11133_15_gram69_leftRows.map Grid.ofRows
private theorem box11133_15_gram69_left_eq : splitChild? row11133Orientation.signs box11133_15_gram69_run0 0 0 3 6 (117474529846077) false = box11133_15_gram69_left := by decide +kernel

private def box11133_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram69_run0 0 0 3 6 (117474529846077) true).map Grid.toRows)
private def box11133_15_gram69_right : Option (Grid 12) := box11133_15_gram69_rightRows.map Grid.ofRows
private theorem box11133_15_gram69_right_eq : splitChild? row11133Orientation.signs box11133_15_gram69_run0 0 0 3 6 (117474529846077) true = box11133_15_gram69_right := by decide +kernel

private def box11133_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram69_left.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170b398b9a7a2b5726342638163b243b74272613210b398b9a7b2a56194a964a2639143b7422170a397b2a5a674a964976493647463a263726342637063a6436043))).map Grid.toRows)
private def box11133_15_gram70_run0 : Option (Grid 12) := box11133_15_gram70_run0Rows.map Grid.ofRows
private theorem box11133_15_gram70_run0_eq : (box11133_15_gram69_left.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170b398b9a7a2b5726342638163b243b74272613210b398b9a7b2a56194a964a2639143b7422170a397b2a5a674a964976493647463a263726342637063a6436043)) = box11133_15_gram70_run0 := by decide +kernel

private def box11133_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram70_run0.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170))).map Grid.toRows)
private def box11133_15_gram70_run32 : Option (Grid 12) := box11133_15_gram70_run32Rows.map Grid.ofRows
private theorem box11133_15_gram70_run32_eq : (box11133_15_gram70_run0.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170)) = box11133_15_gram70_run32 := by decide +kernel

private def box11133_15_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram70_run32.bind (run row11133Orientation.signs 23 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263))).map Grid.toRows)
private def box11133_15_gram70_run64 : Option (Grid 12) := box11133_15_gram70_run64Rows.map Grid.ofRows
private theorem box11133_15_gram70_run64_eq : (box11133_15_gram70_run32.bind (run row11133Orientation.signs 23 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263)) = box11133_15_gram70_run64 := by decide +kernel

private theorem box11133_15_gram70_run : box11133_15_gram69_left.bind (run row11133Orientation.signs 87 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170b398b9a7a2b5726342638163b243b74272613210b398b9a7b2a56194a964a2639143b7422170a397b2a5a674a964976493647463a263726342637063a6436043) = box11133_15_gram70_run64 :=
  run_from_eq row11133Orientation.signs 32 55 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170b398b9a7a2b5726342638163b243b74272613210b398b9a7b2a56194a964a2639143b7422170a397b2a5a674a964976493647463a263726342637063a6436043 box11133_15_gram70_run0_eq (run_from_eq row11133Orientation.signs 32 23 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170 box11133_15_gram70_run32_eq (box11133_15_gram70_run64_eq))

def box11133_15_gram70 : Tree 12 := .close 87 0x312032bab398b9a7a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32bab398b9a7a2b5b2a57263b243b7a2b721b398b9a7a2b5b2a532b4b183b243b742b342b1422170b398b9a7a2b5b2a572634263b243b7423210b398b9a7a2b5b2a5b183b243b742b3422170b398b9a7a2b5726342638163b243b74272613210b398b9a7b2a56194a964a2639143b7422170a397b2a5a674a964976493647463a263726342637063a6436043
private theorem box11133_15_gram70_checked : box11133_15_gram70.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram70_run (by decide +kernel)

private def box11133_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram69_right.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210b398b9a7a397a2b5b2a5a26372634263b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a5a9649764936432647463a26372634263a643))).map Grid.toRows)
private def box11133_15_gram71_run0 : Option (Grid 12) := box11133_15_gram71_run0Rows.map Grid.ofRows
private theorem box11133_15_gram71_run0_eq : (box11133_15_gram69_right.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210b398b9a7a397a2b5b2a5a26372634263b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a5a9649764936432647463a26372634263a643)) = box11133_15_gram71_run0 := by decide +kernel

private def box11133_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram71_run0.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210))).map Grid.toRows)
private def box11133_15_gram71_run32 : Option (Grid 12) := box11133_15_gram71_run32Rows.map Grid.ofRows
private theorem box11133_15_gram71_run32_eq : (box11133_15_gram71_run0.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210)) = box11133_15_gram71_run32 := by decide +kernel

private def box11133_15_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram71_run32.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2))).map Grid.toRows)
private def box11133_15_gram71_run64 : Option (Grid 12) := box11133_15_gram71_run64Rows.map Grid.ofRows
private theorem box11133_15_gram71_run64_eq : (box11133_15_gram71_run32.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2)) = box11133_15_gram71_run64 := by decide +kernel

private def box11133_15_gram71_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram71_run64.bind (run row11133Orientation.signs 18 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba))).map Grid.toRows)
private def box11133_15_gram71_run96 : Option (Grid 12) := box11133_15_gram71_run96Rows.map Grid.ofRows
private theorem box11133_15_gram71_run96_eq : (box11133_15_gram71_run64.bind (run row11133Orientation.signs 18 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba)) = box11133_15_gram71_run96 := by decide +kernel

private theorem box11133_15_gram71_run : box11133_15_gram69_right.bind (run row11133Orientation.signs 114 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210b398b9a7a397a2b5b2a5a26372634263b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a5a9649764936432647463a26372634263a643) = box11133_15_gram71_run96 :=
  run_from_eq row11133Orientation.signs 32 82 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210b398b9a7a397a2b5b2a5a26372634263b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a5a9649764936432647463a26372634263a643 box11133_15_gram71_run0_eq (run_from_eq row11133Orientation.signs 32 50 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210 box11133_15_gram71_run32_eq (run_from_eq row11133Orientation.signs 32 18 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2 box11133_15_gram71_run64_eq (box11133_15_gram71_run96_eq)))

def box11133_15_gram71 : Tree 12 := .close 114 0x312032bab398b9a7a397a2b5b2a5a9649764a643b243a3b2b7a2b4a274a2a342321072ba32ba93b8b398b9a7a2b5b2a5a96497647263a643b243b7a2b4a274a2b342a342213072bab398b9a7a2b5b2a532b4b243b7a272bab398b9a7a2b5b2a5b243b7a2b398b9a7a2b5b2a5a9647263a643b243b7a2b7423210b398b9a7a397a2b5b2a572634263b243b74221303210b398b9a7a2b5b2a5a964a643b243b74221303210b398b9a7a397a2b5b2a5a26372634263b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a5a9649764936432647463a26372634263a643
private theorem box11133_15_gram71_checked : box11133_15_gram71.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram71_run (by decide +kernel)

def box11133_15_gram69 : Tree 12 := .split 10 0x3210a39721303210213097649364326474634031 3 6 (117474529846077) box11133_15_gram70 box11133_15_gram71
private theorem box11133_15_gram69_checked : box11133_15_gram69.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram69_run box11133_15_gram69_left_eq box11133_15_gram69_right_eq box11133_15_gram70_checked box11133_15_gram71_checked

private def box11133_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram68_right.bind (run row11133Orientation.signs 18 0x5372536265325376726365323240532065a753a7a3979764936432647463a64350424031))).map Grid.toRows)
private def box11133_15_gram72_run0 : Option (Grid 12) := box11133_15_gram72_run0Rows.map Grid.ofRows
private theorem box11133_15_gram72_run0_eq : (box11133_15_gram68_right.bind (run row11133Orientation.signs 18 0x5372536265325376726365323240532065a753a7a3979764936432647463a64350424031)) = box11133_15_gram72_run0 := by decide +kernel

private theorem box11133_15_gram72_run : box11133_15_gram68_right.bind (run row11133Orientation.signs 18 0x5372536265325376726365323240532065a753a7a3979764936432647463a64350424031) = box11133_15_gram72_run0 :=
  box11133_15_gram72_run0_eq

def box11133_15_gram72 : Tree 12 := .close 18 0x5372536265325376726365323240532065a753a7a3979764936432647463a64350424031
private theorem box11133_15_gram72_checked : box11133_15_gram72.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram72_run (by decide +kernel)

def box11133_15_gram68 : Tree 12 := .split 0 0x0 3 4 (40847043382259) box11133_15_gram69 box11133_15_gram72
private theorem box11133_15_gram68_checked : box11133_15_gram68.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram68_run box11133_15_gram68_left_eq box11133_15_gram68_right_eq box11133_15_gram69_checked box11133_15_gram72_checked

private def box11133_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram67_right.bind (run row11133Orientation.signs 32 0x53766573536253766573653253766532537665325376653253203210537650636532213053203210537665325361603150215320517271325021213051203210619472635172916251427132213032107263426365439243213053203210914350422130936432646083))).map Grid.toRows)
private def box11133_15_gram73_run0 : Option (Grid 12) := box11133_15_gram73_run0Rows.map Grid.ofRows
private theorem box11133_15_gram73_run0_eq : (box11133_15_gram67_right.bind (run row11133Orientation.signs 32 0x53766573536253766573653253766532537665325376653253203210537650636532213053203210537665325361603150215320517271325021213051203210619472635172916251427132213032107263426365439243213053203210914350422130936432646083)) = box11133_15_gram73_run0 := by decide +kernel

private def box11133_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram73_run0.bind (run row11133Orientation.signs 21 0x537665735362537665736532537665325376653253766532532032105376506365322130532032105376))).map Grid.toRows)
private def box11133_15_gram73_run32 : Option (Grid 12) := box11133_15_gram73_run32Rows.map Grid.ofRows
private theorem box11133_15_gram73_run32_eq : (box11133_15_gram73_run0.bind (run row11133Orientation.signs 21 0x537665735362537665736532537665325376653253766532532032105376506365322130532032105376)) = box11133_15_gram73_run32 := by decide +kernel

private theorem box11133_15_gram73_run : box11133_15_gram67_right.bind (run row11133Orientation.signs 53 0x53766573536253766573653253766532537665325376653253203210537650636532213053203210537665325361603150215320517271325021213051203210619472635172916251427132213032107263426365439243213053203210914350422130936432646083) = box11133_15_gram73_run32 :=
  run_from_eq row11133Orientation.signs 32 21 0x53766573536253766573653253766532537665325376653253203210537650636532213053203210537665325361603150215320517271325021213051203210619472635172916251427132213032107263426365439243213053203210914350422130936432646083 box11133_15_gram73_run0_eq (box11133_15_gram73_run32_eq)

private def box11133_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram73_run32 0 0 3 4 (40847043382259) false).map Grid.toRows)
private def box11133_15_gram73_left : Option (Grid 12) := box11133_15_gram73_leftRows.map Grid.ofRows
private theorem box11133_15_gram73_left_eq : splitChild? row11133Orientation.signs box11133_15_gram73_run32 0 0 3 4 (40847043382259) false = box11133_15_gram73_left := by decide +kernel

private def box11133_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_15_gram73_run32 0 0 3 4 (40847043382259) true).map Grid.toRows)
private def box11133_15_gram73_right : Option (Grid 12) := box11133_15_gram73_rightRows.map Grid.ofRows
private theorem box11133_15_gram73_right_eq : splitChild? row11133Orientation.signs box11133_15_gram73_run32 0 0 3 4 (40847043382259) true = box11133_15_gram73_right := by decide +kernel

private def box11133_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram73_left.bind (run row11133Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11133_15_gram74_run0 : Option (Grid 12) := box11133_15_gram74_run0Rows.map Grid.ofRows
private theorem box11133_15_gram74_run0_eq : (box11133_15_gram73_left.bind (run row11133Orientation.signs 1 0x5362)) = box11133_15_gram74_run0 := by decide +kernel

private theorem box11133_15_gram74_run : box11133_15_gram73_left.bind (run row11133Orientation.signs 1 0x5362) = box11133_15_gram74_run0 :=
  box11133_15_gram74_run0_eq

def box11133_15_gram74 : Tree 12 := .close 1 0x5362
private theorem box11133_15_gram74_checked : box11133_15_gram74.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram73_left = true :=
  Tree.checkToFrom_close_eq box11133_15_gram74_run (by decide +kernel)

private def box11133_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram73_right.bind (run row11133Orientation.signs 5 0x60526532603250323241))).map Grid.toRows)
private def box11133_15_gram75_run0 : Option (Grid 12) := box11133_15_gram75_run0Rows.map Grid.ofRows
private theorem box11133_15_gram75_run0_eq : (box11133_15_gram73_right.bind (run row11133Orientation.signs 5 0x60526532603250323241)) = box11133_15_gram75_run0 := by decide +kernel

private theorem box11133_15_gram75_run : box11133_15_gram73_right.bind (run row11133Orientation.signs 5 0x60526532603250323241) = box11133_15_gram75_run0 :=
  box11133_15_gram75_run0_eq

def box11133_15_gram75 : Tree 12 := .close 5 0x60526532603250323241
private theorem box11133_15_gram75_checked : box11133_15_gram75.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram73_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram75_run (by decide +kernel)

def box11133_15_gram73 : Tree 12 := .split 53 0x53766573536253766573653253766532537665325376653253203210537650636532213053203210537665325361603150215320517271325021213051203210619472635172916251427132213032107263426365439243213053203210914350422130936432646083 3 4 (40847043382259) box11133_15_gram74 box11133_15_gram75
private theorem box11133_15_gram73_checked : box11133_15_gram73.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram73_run box11133_15_gram73_left_eq box11133_15_gram73_right_eq box11133_15_gram74_checked box11133_15_gram75_checked

def box11133_15_gram67 : Tree 12 := .split 7 0x3210213032102130321021303264 3 6 (123401546481374) box11133_15_gram68 box11133_15_gram73
private theorem box11133_15_gram67_checked : box11133_15_gram67.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram67_run box11133_15_gram67_left_eq box11133_15_gram67_right_eq box11133_15_gram68_checked box11133_15_gram73_checked

private def box11133_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram66_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_15_gram76_run0 : Option (Grid 12) := box11133_15_gram76_run0Rows.map Grid.ofRows
private theorem box11133_15_gram76_run0_eq : (box11133_15_gram66_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_15_gram76_run0 := by decide +kernel

private theorem box11133_15_gram76_run : box11133_15_gram66_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_15_gram76_run0 :=
  box11133_15_gram76_run0_eq

def box11133_15_gram76 : Tree 12 := .close 3 0x432032644031
private theorem box11133_15_gram76_checked : box11133_15_gram76.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram76_run (by decide +kernel)

def box11133_15_gram66 : Tree 12 := .split 0 0x0 3 4 (51817714810916) box11133_15_gram67 box11133_15_gram76
private theorem box11133_15_gram66_checked : box11133_15_gram66.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram66_run box11133_15_gram66_left_eq box11133_15_gram66_right_eq box11133_15_gram67_checked box11133_15_gram76_checked

private def box11133_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram65_right.bind (run row11133Orientation.signs 8 0x64988496869484968694849686948463))).map Grid.toRows)
private def box11133_15_gram77_run0 : Option (Grid 12) := box11133_15_gram77_run0Rows.map Grid.ofRows
private theorem box11133_15_gram77_run0_eq : (box11133_15_gram65_right.bind (run row11133Orientation.signs 8 0x64988496869484968694849686948463)) = box11133_15_gram77_run0 := by decide +kernel

private theorem box11133_15_gram77_run : box11133_15_gram65_right.bind (run row11133Orientation.signs 8 0x64988496869484968694849686948463) = box11133_15_gram77_run0 :=
  box11133_15_gram77_run0_eq

def box11133_15_gram77 : Tree 12 := .close 8 0x64988496869484968694849686948463
private theorem box11133_15_gram77_checked : box11133_15_gram77.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram77_run (by decide +kernel)

def box11133_15_gram65 : Tree 12 := .split 0 0x0 3 6 (135255579751968) box11133_15_gram66 box11133_15_gram77
private theorem box11133_15_gram65_checked : box11133_15_gram65.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box11133_15_gram65_run box11133_15_gram65_left_eq box11133_15_gram65_right_eq box11133_15_gram66_checked box11133_15_gram77_checked

private def box11133_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_15_gram64_right.bind (run row11133Orientation.signs 2 0xa065a643))).map Grid.toRows)
private def box11133_15_gram78_run0 : Option (Grid 12) := box11133_15_gram78_run0Rows.map Grid.ofRows
private theorem box11133_15_gram78_run0_eq : (box11133_15_gram64_right.bind (run row11133Orientation.signs 2 0xa065a643)) = box11133_15_gram78_run0 := by decide +kernel

private theorem box11133_15_gram78_run : box11133_15_gram64_right.bind (run row11133Orientation.signs 2 0xa065a643) = box11133_15_gram78_run0 :=
  box11133_15_gram78_run0_eq

def box11133_15_gram78 : Tree 12 := .close 2 0xa065a643
private theorem box11133_15_gram78_checked : box11133_15_gram78.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box11133_15_gram78_run (by decide +kernel)

def box11133_15_gram64 : Tree 12 := .split 3 0x8496a3428631 3 4 (73759057668231) box11133_15_gram65 box11133_15_gram78
theorem box11133_15_gram64_checked : box11133_15_gram64.checkToFrom row11133Orientation.signs (fun _ => false) box11133_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_15_gram64_run box11133_15_gram64_left_eq box11133_15_gram64_right_eq box11133_15_gram65_checked box11133_15_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
