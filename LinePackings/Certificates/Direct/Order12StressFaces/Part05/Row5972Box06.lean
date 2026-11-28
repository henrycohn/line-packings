module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row5972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part05.Row5972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5972 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5972_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5972Pattern row5972Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box5972_6_start : Option (Grid 12) := box5972_6_startRows.map Grid.ofRows
private theorem box5972_6_start_eq : (some (angleStart row5972Pattern row5972Cuts (208590549928640, 208959985835573))) = box5972_6_start := by decide +kernel

private def box5972_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_start.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130b4a94387a38483745163874371434371))).map Grid.toRows)
private def box5972_6_gram0_run0 : Option (Grid 12) := box5972_6_gram0_run0Rows.map Grid.ofRows
private theorem box5972_6_gram0_run0_eq : (box5972_6_start.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130b4a94387a38483745163874371434371)) = box5972_6_gram0_run0 := by decide +kernel

private def box5972_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run0.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130))).map Grid.toRows)
private def box5972_6_gram0_run8 : Option (Grid 12) := box5972_6_gram0_run8Rows.map Grid.ofRows
private theorem box5972_6_gram0_run8_eq : (box5972_6_gram0_run0.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130)) = box5972_6_gram0_run8 := by decide +kernel

private def box5972_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run8.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b374837480747483))).map Grid.toRows)
private def box5972_6_gram0_run16 : Option (Grid 12) := box5972_6_gram0_run16Rows.map Grid.ofRows
private theorem box5972_6_gram0_run16_eq : (box5972_6_gram0_run8.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b374837480747483)) = box5972_6_gram0_run16 := by decide +kernel

private def box5972_6_gram0_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run16.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487))).map Grid.toRows)
private def box5972_6_gram0_run24 : Option (Grid 12) := box5972_6_gram0_run24Rows.map Grid.ofRows
private theorem box5972_6_gram0_run24_eq : (box5972_6_gram0_run16.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487)) = box5972_6_gram0_run24 := by decide +kernel

private def box5972_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run24.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271))).map Grid.toRows)
private def box5972_6_gram0_run32 : Option (Grid 12) := box5972_6_gram0_run32Rows.map Grid.ofRows
private theorem box5972_6_gram0_run32_eq : (box5972_6_gram0_run24.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271)) = box5972_6_gram0_run32 := by decide +kernel

private def box5972_6_gram0_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run32.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b9428732875187408380728270427021303210213032103287704380728270408393849874))).map Grid.toRows)
private def box5972_6_gram0_run40 : Option (Grid 12) := box5972_6_gram0_run40Rows.map Grid.ofRows
private theorem box5972_6_gram0_run40_eq : (box5972_6_gram0_run32.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b9428732875187408380728270427021303210213032103287704380728270408393849874)) = box5972_6_gram0_run40 := by decide +kernel

private def box5972_6_gram0_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run40.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b94287328751874083807282704270213032102130))).map Grid.toRows)
private def box5972_6_gram0_run48 : Option (Grid 12) := box5972_6_gram0_run48Rows.map Grid.ofRows
private theorem box5972_6_gram0_run48_eq : (box5972_6_gram0_run40.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b94287328751874083807282704270213032102130)) = box5972_6_gram0_run48 := by decide +kernel

private def box5972_6_gram0_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_run48.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287))).map Grid.toRows)
private def box5972_6_gram0_run56 : Option (Grid 12) := box5972_6_gram0_run56Rows.map Grid.ofRows
private theorem box5972_6_gram0_run56_eq : (box5972_6_gram0_run48.bind (run row5972Orientation.signs 8 0xa3657043652121303210a3b942873287)) = box5972_6_gram0_run56 := by decide +kernel

private theorem box5972_6_gram0_run : box5972_6_start.bind (run row5972Orientation.signs 64 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130b4a94387a38483745163874371434371) = box5972_6_gram0_run56 :=
  run_from_eq row5972Orientation.signs 8 56 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130b4a94387a38483745163874371434371 box5972_6_gram0_run0_eq (run_from_eq row5972Orientation.signs 8 48 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130 box5972_6_gram0_run8_eq (run_from_eq row5972Orientation.signs 8 40 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b374837480747483 box5972_6_gram0_run16_eq (run_from_eq row5972Orientation.signs 8 32 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487 box5972_6_gram0_run24_eq (run_from_eq row5972Orientation.signs 8 24 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271 box5972_6_gram0_run32_eq (run_from_eq row5972Orientation.signs 8 16 0xa3657043652121303210a3b9428732875187408380728270427021303210213032103287704380728270408393849874 box5972_6_gram0_run40_eq (run_from_eq row5972Orientation.signs 8 8 0xa3657043652121303210a3b94287328751874083807282704270213032102130 box5972_6_gram0_run48_eq (box5972_6_gram0_run56_eq)))))))

private def box5972_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5972Orientation.signs box5972_6_gram0_run56 0 0 5 9 (113720744306302) false).map Grid.toRows)
private def box5972_6_gram0_left : Option (Grid 12) := box5972_6_gram0_leftRows.map Grid.ofRows
private theorem box5972_6_gram0_left_eq : splitChild? row5972Orientation.signs box5972_6_gram0_run56 0 0 5 9 (113720744306302) false = box5972_6_gram0_left := by decide +kernel

private def box5972_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5972Orientation.signs box5972_6_gram0_run56 0 0 5 9 (113720744306302) true).map Grid.toRows)
private def box5972_6_gram0_right : Option (Grid 12) := box5972_6_gram0_rightRows.map Grid.ofRows
private theorem box5972_6_gram0_right_eq : splitChild? row5972Orientation.signs box5972_6_gram0_run56 0 0 5 9 (113720744306302) true = box5972_6_gram0_right := by decide +kernel

private def box5972_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_left.bind (run row5972Orientation.signs 8 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b592b5a795b39595b3b243932142703210))).map Grid.toRows)
private def box5972_6_gram1_run0 : Option (Grid 12) := box5972_6_gram1_run0Rows.map Grid.ofRows
private theorem box5972_6_gram1_run0_eq : (box5972_6_gram0_left.bind (run row5972Orientation.signs 8 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b592b5a795b39595b3b243932142703210)) = box5972_6_gram1_run0 := by decide +kernel

private def box5972_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram1_run0.bind (run row5972Orientation.signs 8 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b5))).map Grid.toRows)
private def box5972_6_gram1_run8 : Option (Grid 12) := box5972_6_gram1_run8Rows.map Grid.ofRows
private theorem box5972_6_gram1_run8_eq : (box5972_6_gram1_run0.bind (run row5972Orientation.signs 8 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b5)) = box5972_6_gram1_run8 := by decide +kernel

private def box5972_6_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram1_run8.bind (run row5972Orientation.signs 6 0xa785a894987485a398438743))).map Grid.toRows)
private def box5972_6_gram1_run16 : Option (Grid 12) := box5972_6_gram1_run16Rows.map Grid.ofRows
private theorem box5972_6_gram1_run16_eq : (box5972_6_gram1_run8.bind (run row5972Orientation.signs 6 0xa785a894987485a398438743)) = box5972_6_gram1_run16 := by decide +kernel

private theorem box5972_6_gram1_run : box5972_6_gram0_left.bind (run row5972Orientation.signs 22 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b592b5a795b39595b3b243932142703210) = box5972_6_gram1_run16 :=
  run_from_eq row5972Orientation.signs 8 14 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b592b5a795b39595b3b243932142703210 box5972_6_gram1_run0_eq (run_from_eq row5972Orientation.signs 8 6 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b5 box5972_6_gram1_run8_eq (box5972_6_gram1_run16_eq))

def box5972_6_gram1 : Tree 12 := .close 22 0xa785a894987485a3984387438532a3b974a953b7a3973297329693b592b5a795b39595b3b243932142703210
private theorem box5972_6_gram1_checked : box5972_6_gram1.checkToFrom row5972Orientation.signs (fun _ => false) box5972_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box5972_6_gram1_run (by decide +kernel)

private def box5972_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram0_right.bind (run row5972Orientation.signs 8 0xa795a78595a4a894987485749854984374a954a993b5a79595a454a995a454a3))).map Grid.toRows)
private def box5972_6_gram2_run0 : Option (Grid 12) := box5972_6_gram2_run0Rows.map Grid.ofRows
private theorem box5972_6_gram2_run0_eq : (box5972_6_gram0_right.bind (run row5972Orientation.signs 8 0xa795a78595a4a894987485749854984374a954a993b5a79595a454a995a454a3)) = box5972_6_gram2_run0 := by decide +kernel

private def box5972_6_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5972_6_gram2_run0.bind (run row5972Orientation.signs 8 0xa795a78595a4a8949874857498549843))).map Grid.toRows)
private def box5972_6_gram2_run8 : Option (Grid 12) := box5972_6_gram2_run8Rows.map Grid.ofRows
private theorem box5972_6_gram2_run8_eq : (box5972_6_gram2_run0.bind (run row5972Orientation.signs 8 0xa795a78595a4a8949874857498549843)) = box5972_6_gram2_run8 := by decide +kernel

private theorem box5972_6_gram2_run : box5972_6_gram0_right.bind (run row5972Orientation.signs 16 0xa795a78595a4a894987485749854984374a954a993b5a79595a454a995a454a3) = box5972_6_gram2_run8 :=
  run_from_eq row5972Orientation.signs 8 8 0xa795a78595a4a894987485749854984374a954a993b5a79595a454a995a454a3 box5972_6_gram2_run0_eq (box5972_6_gram2_run8_eq)

def box5972_6_gram2 : Tree 12 := .close 16 0xa795a78595a4a894987485749854984374a954a993b5a79595a454a995a454a3
private theorem box5972_6_gram2_checked : box5972_6_gram2.checkToFrom row5972Orientation.signs (fun _ => false) box5972_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box5972_6_gram2_run (by decide +kernel)

def box5972_6_gram0 : Tree 12 := .split 64 0xa3657043652121303210a3b942873287518740838072827042702130321021303210328770438072827040839384987483747483874380438072806260328271807140312130321085b754b753b7b487b387438751a4a184b37483748074748387438143714332618041403121702130b4a94387a38483745163874371434371 5 9 (113720744306302) box5972_6_gram1 box5972_6_gram2
private theorem box5972_6_gram0_checked : box5972_6_gram0.checkToFrom row5972Orientation.signs (fun _ => false) box5972_6_start = true :=
  Tree.checkToFrom_split_eq box5972_6_gram0_run box5972_6_gram0_left_eq box5972_6_gram0_right_eq box5972_6_gram1_checked box5972_6_gram2_checked

def box5972_6 : CoherenceTree 12 := .box box5972_6_gram0

theorem box5972_6_checked : box5972_6.withAngles row5972Pattern row5972Orientation.signs row5972Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5972Pattern) (s := row5972Orientation.signs) (cuts := row5972Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box5972_6_gram0)
    box5972_6_start_eq box5972_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
