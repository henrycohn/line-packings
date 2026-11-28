module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9686Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9686_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9686Pattern row9686Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box9686_0_start : Option (Grid 12) := box9686_0_startRows.map Grid.ofRows
private theorem box9686_0_start_eq : (some (angleStart row9686Pattern row9686Cuts (203787883138514, 205265626766245))) = box9686_0_start := by decide +kernel

private def box9686_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_start.bind (run row9686Orientation.signs 18 0x40314380431074a9a49740314380431040314380431074a94031438074a6ba7540212140))).map Grid.toRows)
private def box9686_0_gram0_run0 : Option (Grid 12) := box9686_0_gram0_run0Rows.map Grid.ofRows
private theorem box9686_0_gram0_run0_eq : (box9686_0_start.bind (run row9686Orientation.signs 18 0x40314380431074a9a49740314380431040314380431074a94031438074a6ba7540212140)) = box9686_0_gram0_run0 := by decide +kernel

private theorem box9686_0_gram0_run : box9686_0_start.bind (run row9686Orientation.signs 18 0x40314380431074a9a49740314380431040314380431074a94031438074a6ba7540212140) = box9686_0_gram0_run0 :=
  box9686_0_gram0_run0_eq

private def box9686_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_0_gram0_run0 0 0 3 4 (96882696134070) false).map Grid.toRows)
private def box9686_0_gram0_left : Option (Grid 12) := box9686_0_gram0_leftRows.map Grid.ofRows
private theorem box9686_0_gram0_left_eq : splitChild? row9686Orientation.signs box9686_0_gram0_run0 0 0 3 4 (96882696134070) false = box9686_0_gram0_left := by decide +kernel

private def box9686_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_0_gram0_run0 0 0 3 4 (96882696134070) true).map Grid.toRows)
private def box9686_0_gram0_right : Option (Grid 12) := box9686_0_gram0_rightRows.map Grid.ofRows
private theorem box9686_0_gram0_right_eq : splitChild? row9686Orientation.signs box9686_0_gram0_run0 0 0 3 4 (96882696134070) true = box9686_0_gram0_right := by decide +kernel

private def box9686_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_gram0_left.bind (run row9686Orientation.signs 32 0x82b6438082403240213072938642b271403143803240213082b6b184729392438642b27140314380824032402130b476b18492418231403143803240213074a9a497b4768241403143803240213074a9a497918381434031438032403210))).map Grid.toRows)
private def box9686_0_gram1_run0 : Option (Grid 12) := box9686_0_gram1_run0Rows.map Grid.ofRows
private theorem box9686_0_gram1_run0_eq : (box9686_0_gram0_left.bind (run row9686Orientation.signs 32 0x82b6438082403240213072938642b271403143803240213082b6b184729392438642b27140314380824032402130b476b18492418231403143803240213074a9a497b4768241403143803240213074a9a497918381434031438032403210)) = box9686_0_gram1_run0 := by decide +kernel

private def box9686_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_gram1_run0.bind (run row9686Orientation.signs 15 0x82b6438082403240213072938642b271403143803240213082b6b1847293))).map Grid.toRows)
private def box9686_0_gram1_run32 : Option (Grid 12) := box9686_0_gram1_run32Rows.map Grid.ofRows
private theorem box9686_0_gram1_run32_eq : (box9686_0_gram1_run0.bind (run row9686Orientation.signs 15 0x82b6438082403240213072938642b271403143803240213082b6b1847293)) = box9686_0_gram1_run32 := by decide +kernel

private theorem box9686_0_gram1_run : box9686_0_gram0_left.bind (run row9686Orientation.signs 47 0x82b6438082403240213072938642b271403143803240213082b6b184729392438642b27140314380824032402130b476b18492418231403143803240213074a9a497b4768241403143803240213074a9a497918381434031438032403210) = box9686_0_gram1_run32 :=
  run_from_eq row9686Orientation.signs 32 15 0x82b6438082403240213072938642b271403143803240213082b6b184729392438642b27140314380824032402130b476b18492418231403143803240213074a9a497b4768241403143803240213074a9a497918381434031438032403210 box9686_0_gram1_run0_eq (box9686_0_gram1_run32_eq)

private def box9686_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_0_gram1_run32 0 0 4 7 (-87158288831281) false).map Grid.toRows)
private def box9686_0_gram1_left : Option (Grid 12) := box9686_0_gram1_leftRows.map Grid.ofRows
private theorem box9686_0_gram1_left_eq : splitChild? row9686Orientation.signs box9686_0_gram1_run32 0 0 4 7 (-87158288831281) false = box9686_0_gram1_left := by decide +kernel

private def box9686_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9686Orientation.signs box9686_0_gram1_run32 0 0 4 7 (-87158288831281) true).map Grid.toRows)
private def box9686_0_gram1_right : Option (Grid 12) := box9686_0_gram1_rightRows.map Grid.ofRows
private theorem box9686_0_gram1_right_eq : splitChild? row9686Orientation.signs box9686_0_gram1_run32 0 0 4 7 (-87158288831281) true = box9686_0_gram1_right := by decide +kernel

private def box9686_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_gram1_left.bind (run row9686Orientation.signs 31 0xa421428082402130321082b621a64276a2b5b2a5b2848674a174ba64a2438642726174a9a697a49782b6b476a19461949674b2749174726474a9a4978642))).map Grid.toRows)
private def box9686_0_gram2_run0 : Option (Grid 12) := box9686_0_gram2_run0Rows.map Grid.ofRows
private theorem box9686_0_gram2_run0_eq : (box9686_0_gram1_left.bind (run row9686Orientation.signs 31 0xa421428082402130321082b621a64276a2b5b2a5b2848674a174ba64a2438642726174a9a697a49782b6b476a19461949674b2749174726474a9a4978642)) = box9686_0_gram2_run0 := by decide +kernel

private theorem box9686_0_gram2_run : box9686_0_gram1_left.bind (run row9686Orientation.signs 31 0xa421428082402130321082b621a64276a2b5b2a5b2848674a174ba64a2438642726174a9a697a49782b6b476a19461949674b2749174726474a9a4978642) = box9686_0_gram2_run0 :=
  box9686_0_gram2_run0_eq

def box9686_0_gram2 : Tree 12 := .close 31 0xa421428082402130321082b621a64276a2b5b2a5b2848674a174ba64a2438642726174a9a697a49782b6b476a19461949674b2749174726474a9a4978642
private theorem box9686_0_gram2_checked : box9686_0_gram2.checkToFrom row9686Orientation.signs (fun _ => false) box9686_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box9686_0_gram2_run (by decide +kernel)

private def box9686_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_gram1_right.bind (run row9686Orientation.signs 32 0x43212130321042a943a7a3973276a2b56394b2842174ba647293924372434392a342934271424271726121303210a69782b6b476a47692769674b274a27421747264))).map Grid.toRows)
private def box9686_0_gram3_run0 : Option (Grid 12) := box9686_0_gram3_run0Rows.map Grid.ofRows
private theorem box9686_0_gram3_run0_eq : (box9686_0_gram1_right.bind (run row9686Orientation.signs 32 0x43212130321042a943a7a3973276a2b56394b2842174ba647293924372434392a342934271424271726121303210a69782b6b476a47692769674b274a27421747264)) = box9686_0_gram3_run0 := by decide +kernel

private def box9686_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_gram3_run0.bind (run row9686Orientation.signs 1 0x4321))).map Grid.toRows)
private def box9686_0_gram3_run32 : Option (Grid 12) := box9686_0_gram3_run32Rows.map Grid.ofRows
private theorem box9686_0_gram3_run32_eq : (box9686_0_gram3_run0.bind (run row9686Orientation.signs 1 0x4321)) = box9686_0_gram3_run32 := by decide +kernel

private theorem box9686_0_gram3_run : box9686_0_gram1_right.bind (run row9686Orientation.signs 33 0x43212130321042a943a7a3973276a2b56394b2842174ba647293924372434392a342934271424271726121303210a69782b6b476a47692769674b274a27421747264) = box9686_0_gram3_run32 :=
  run_from_eq row9686Orientation.signs 32 1 0x43212130321042a943a7a3973276a2b56394b2842174ba647293924372434392a342934271424271726121303210a69782b6b476a47692769674b274a27421747264 box9686_0_gram3_run0_eq (box9686_0_gram3_run32_eq)

def box9686_0_gram3 : Tree 12 := .close 33 0x43212130321042a943a7a3973276a2b56394b2842174ba647293924372434392a342934271424271726121303210a69782b6b476a47692769674b274a27421747264
private theorem box9686_0_gram3_checked : box9686_0_gram3.checkToFrom row9686Orientation.signs (fun _ => false) box9686_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box9686_0_gram3_run (by decide +kernel)

def box9686_0_gram1 : Tree 12 := .split 47 0x82b6438082403240213072938642b271403143803240213082b6b184729392438642b27140314380824032402130b476b18492418231403143803240213074a9a497b4768241403143803240213074a9a497918381434031438032403210 4 7 (-87158288831281) box9686_0_gram2 box9686_0_gram3
private theorem box9686_0_gram1_checked : box9686_0_gram1.checkToFrom row9686Orientation.signs (fun _ => false) box9686_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box9686_0_gram1_run box9686_0_gram1_left_eq box9686_0_gram1_right_eq box9686_0_gram2_checked box9686_0_gram3_checked

private def box9686_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9686_0_gram0_right.bind (run row9686Orientation.signs 30 0x40b8b4638043b362b062634260426032b2717261423140313240213043103210b184b16381432143634240313240214043103210b463304140314310))).map Grid.toRows)
private def box9686_0_gram4_run0 : Option (Grid 12) := box9686_0_gram4_run0Rows.map Grid.ofRows
private theorem box9686_0_gram4_run0_eq : (box9686_0_gram0_right.bind (run row9686Orientation.signs 30 0x40b8b4638043b362b062634260426032b2717261423140313240213043103210b184b16381432143634240313240214043103210b463304140314310)) = box9686_0_gram4_run0 := by decide +kernel

private theorem box9686_0_gram4_run : box9686_0_gram0_right.bind (run row9686Orientation.signs 30 0x40b8b4638043b362b062634260426032b2717261423140313240213043103210b184b16381432143634240313240214043103210b463304140314310) = box9686_0_gram4_run0 :=
  box9686_0_gram4_run0_eq

def box9686_0_gram4 : Tree 12 := .close 30 0x40b8b4638043b362b062634260426032b2717261423140313240213043103210b184b16381432143634240313240214043103210b463304140314310
private theorem box9686_0_gram4_checked : box9686_0_gram4.checkToFrom row9686Orientation.signs (fun _ => false) box9686_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box9686_0_gram4_run (by decide +kernel)

def box9686_0_gram0 : Tree 12 := .split 18 0x40314380431074a9a49740314380431040314380431074a94031438074a6ba7540212140 3 4 (96882696134070) box9686_0_gram1 box9686_0_gram4
private theorem box9686_0_gram0_checked : box9686_0_gram0.checkToFrom row9686Orientation.signs (fun _ => false) box9686_0_start = true :=
  Tree.checkToFrom_split_eq box9686_0_gram0_run box9686_0_gram0_left_eq box9686_0_gram0_right_eq box9686_0_gram1_checked box9686_0_gram4_checked

def box9686_0 : CoherenceTree 12 := .box box9686_0_gram0

theorem box9686_0_checked : box9686_0.withAngles row9686Pattern row9686Orientation.signs row9686Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9686Pattern) (s := row9686Orientation.signs) (cuts := row9686Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box9686_0_gram0)
    box9686_0_start_eq box9686_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
