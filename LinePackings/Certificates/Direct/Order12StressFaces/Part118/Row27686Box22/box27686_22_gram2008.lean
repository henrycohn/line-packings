module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram2008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1968_right.bind (run row27686Orientation.signs 11 0x32108273213032102130321021303210217332717531))).map Grid.toRows)
private def box27686_22_gram2008_run0 : Option (Grid 12) := box27686_22_gram2008_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2008_run0_eq : (box27686_22_gram1968_right.bind (run row27686Orientation.signs 11 0x32108273213032102130321021303210217332717531)) = box27686_22_gram2008_run0 := by decide +kernel

private theorem box27686_22_gram2008_run : box27686_22_gram1968_right.bind (run row27686Orientation.signs 11 0x32108273213032102130321021303210217332717531) = box27686_22_gram2008_run0 :=
  box27686_22_gram2008_run0_eq

private def box27686_22_gram2008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2008_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram2008_left : Option (Grid 12) := box27686_22_gram2008_leftRows.map Grid.ofRows
private theorem box27686_22_gram2008_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2008_run0 0 0 1 10 (93948630028776) false = box27686_22_gram2008_left := by decide +kernel

private def box27686_22_gram2008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2008_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram2008_right : Option (Grid 12) := box27686_22_gram2008_rightRows.map Grid.ofRows
private theorem box27686_22_gram2008_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2008_run0 0 0 1 10 (93948630028776) true = box27686_22_gram2008_right := by decide +kernel

private def box27686_22_gram2009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2008_left.bind (run row27686Orientation.signs 7 0x9173974191747183817387a19731))).map Grid.toRows)
private def box27686_22_gram2009_run0 : Option (Grid 12) := box27686_22_gram2009_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2009_run0_eq : (box27686_22_gram2008_left.bind (run row27686Orientation.signs 7 0x9173974191747183817387a19731)) = box27686_22_gram2009_run0 := by decide +kernel

private theorem box27686_22_gram2009_run : box27686_22_gram2008_left.bind (run row27686Orientation.signs 7 0x9173974191747183817387a19731) = box27686_22_gram2009_run0 :=
  box27686_22_gram2009_run0_eq

def box27686_22_gram2009 : Tree 12 := .close 7 0x9173974191747183817387a19731
private theorem box27686_22_gram2009_checked : box27686_22_gram2009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2008_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2009_run (by decide +kernel)

private def box27686_22_gram2010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2008_right.bind (run row27686Orientation.signs 14 0x923143909143904387a14031502143a787a2a37275a182a1a471a271))).map Grid.toRows)
private def box27686_22_gram2010_run0 : Option (Grid 12) := box27686_22_gram2010_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2010_run0_eq : (box27686_22_gram2008_right.bind (run row27686Orientation.signs 14 0x923143909143904387a14031502143a787a2a37275a182a1a471a271)) = box27686_22_gram2010_run0 := by decide +kernel

private theorem box27686_22_gram2010_run : box27686_22_gram2008_right.bind (run row27686Orientation.signs 14 0x923143909143904387a14031502143a787a2a37275a182a1a471a271) = box27686_22_gram2010_run0 :=
  box27686_22_gram2010_run0_eq

private def box27686_22_gram2010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2010_run0 0 0 1 7 (-39732885683300) false).map Grid.toRows)
private def box27686_22_gram2010_left : Option (Grid 12) := box27686_22_gram2010_leftRows.map Grid.ofRows
private theorem box27686_22_gram2010_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2010_run0 0 0 1 7 (-39732885683300) false = box27686_22_gram2010_left := by decide +kernel

private def box27686_22_gram2010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2010_run0 0 0 1 7 (-39732885683300) true).map Grid.toRows)
private def box27686_22_gram2010_right : Option (Grid 12) := box27686_22_gram2010_rightRows.map Grid.ofRows
private theorem box27686_22_gram2010_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2010_run0 0 0 1 7 (-39732885683300) true = box27686_22_gram2010_right := by decide +kernel

private def box27686_22_gram2011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2010_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_22_gram2011_run0 : Option (Grid 12) := box27686_22_gram2011_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2011_run0_eq : (box27686_22_gram2010_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_22_gram2011_run0 := by decide +kernel

private theorem box27686_22_gram2011_run : box27686_22_gram2010_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_22_gram2011_run0 :=
  box27686_22_gram2011_run0_eq

def box27686_22_gram2011 : Tree 12 := .close 2 0x71a57531
private theorem box27686_22_gram2011_checked : box27686_22_gram2011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2010_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2011_run (by decide +kernel)

private def box27686_22_gram2012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2010_right.bind (run row27686Orientation.signs 32 0x90a8a09898b69675a0739043a372a072a971967186719571a941974197317621213032a761757093914397417621a321439040938073914390437692615275a152a198714371a2719271527170519741973187317031))).map Grid.toRows)
private def box27686_22_gram2012_run0 : Option (Grid 12) := box27686_22_gram2012_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2012_run0_eq : (box27686_22_gram2010_right.bind (run row27686Orientation.signs 32 0x90a8a09898b69675a0739043a372a072a971967186719571a941974197317621213032a761757093914397417621a321439040938073914390437692615275a152a198714371a2719271527170519741973187317031)) = box27686_22_gram2012_run0 := by decide +kernel

private def box27686_22_gram2012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2012_run0.bind (run row27686Orientation.signs 11 0x90a8a09898b69675a0739043a372a072a97196718671))).map Grid.toRows)
private def box27686_22_gram2012_run32 : Option (Grid 12) := box27686_22_gram2012_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2012_run32_eq : (box27686_22_gram2012_run0.bind (run row27686Orientation.signs 11 0x90a8a09898b69675a0739043a372a072a97196718671)) = box27686_22_gram2012_run32 := by decide +kernel

private theorem box27686_22_gram2012_run : box27686_22_gram2010_right.bind (run row27686Orientation.signs 43 0x90a8a09898b69675a0739043a372a072a971967186719571a941974197317621213032a761757093914397417621a321439040938073914390437692615275a152a198714371a2719271527170519741973187317031) = box27686_22_gram2012_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x90a8a09898b69675a0739043a372a072a971967186719571a941974197317621213032a761757093914397417621a321439040938073914390437692615275a152a198714371a2719271527170519741973187317031 box27686_22_gram2012_run0_eq (box27686_22_gram2012_run32_eq)

def box27686_22_gram2012 : Tree 12 := .close 43 0x90a8a09898b69675a0739043a372a072a971967186719571a941974197317621213032a761757093914397417621a321439040938073914390437692615275a152a198714371a2719271527170519741973187317031
private theorem box27686_22_gram2012_checked : box27686_22_gram2012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2010_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2012_run (by decide +kernel)

def box27686_22_gram2010 : Tree 12 := .split 14 0x923143909143904387a14031502143a787a2a37275a182a1a471a271 1 7 (-39732885683300) box27686_22_gram2011 box27686_22_gram2012
private theorem box27686_22_gram2010_checked : box27686_22_gram2010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2008_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2010_run box27686_22_gram2010_left_eq box27686_22_gram2010_right_eq box27686_22_gram2011_checked box27686_22_gram2012_checked

def box27686_22_gram2008 : Tree 12 := .split 11 0x32108273213032102130321021303210217332717531 1 10 (93948630028776) box27686_22_gram2009 box27686_22_gram2010
theorem box27686_22_gram2008_checked : box27686_22_gram2008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1968_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2008_run box27686_22_gram2008_left_eq box27686_22_gram2008_right_eq box27686_22_gram2009_checked box27686_22_gram2010_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
