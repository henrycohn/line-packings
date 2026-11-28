module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box02.Bounds

/-! # Gram checks for row 8145 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_2_gram32_run : box8145_2_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram0_right

private def box8145_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram0_right 0 0 4 5 (110324860391599) false).map Grid.toRows)
private def box8145_2_gram32_left : Option (Grid 12) := box8145_2_gram32_leftRows.map Grid.ofRows
private theorem box8145_2_gram32_left_eq : splitChild? row8145Orientation.signs box8145_2_gram0_right 0 0 4 5 (110324860391599) false = box8145_2_gram32_left := by decide +kernel

private def box8145_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram0_right 0 0 4 5 (110324860391599) true).map Grid.toRows)
private def box8145_2_gram32_right : Option (Grid 12) := box8145_2_gram32_rightRows.map Grid.ofRows
private theorem box8145_2_gram32_right_eq : splitChild? row8145Orientation.signs box8145_2_gram0_right 0 0 4 5 (110324860391599) true = box8145_2_gram32_right := by decide +kernel

private theorem box8145_2_gram33_run : box8145_2_gram32_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram32_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram32_left

private def box8145_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram32_left 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box8145_2_gram33_left : Option (Grid 12) := box8145_2_gram33_leftRows.map Grid.ofRows
private theorem box8145_2_gram33_left_eq : splitChild? row8145Orientation.signs box8145_2_gram32_left 0 0 5 6 (110324860391599) false = box8145_2_gram33_left := by decide +kernel

private def box8145_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram32_left 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box8145_2_gram33_right : Option (Grid 12) := box8145_2_gram33_rightRows.map Grid.ofRows
private theorem box8145_2_gram33_right_eq : splitChild? row8145Orientation.signs box8145_2_gram32_left 0 0 5 6 (110324860391599) true = box8145_2_gram33_right := by decide +kernel

private theorem box8145_2_gram34_run : box8145_2_gram33_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram33_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram33_left

private def box8145_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram33_left 0 0 1 5 (127553589530170) false).map Grid.toRows)
private def box8145_2_gram34_left : Option (Grid 12) := box8145_2_gram34_leftRows.map Grid.ofRows
private theorem box8145_2_gram34_left_eq : splitChild? row8145Orientation.signs box8145_2_gram33_left 0 0 1 5 (127553589530170) false = box8145_2_gram34_left := by decide +kernel

private def box8145_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram33_left 0 0 1 5 (127553589530170) true).map Grid.toRows)
private def box8145_2_gram34_right : Option (Grid 12) := box8145_2_gram34_rightRows.map Grid.ofRows
private theorem box8145_2_gram34_right_eq : splitChild? row8145Orientation.signs box8145_2_gram33_left 0 0 1 5 (127553589530170) true = box8145_2_gram34_right := by decide +kernel

private theorem box8145_2_gram35_run : box8145_2_gram34_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram34_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram34_left

private def box8145_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram34_left 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram35_left : Option (Grid 12) := box8145_2_gram35_leftRows.map Grid.ofRows
private theorem box8145_2_gram35_left_eq : splitChild? row8145Orientation.signs box8145_2_gram34_left 0 0 4 5 (63039195157742) false = box8145_2_gram35_left := by decide +kernel

private def box8145_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram34_left 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram35_right : Option (Grid 12) := box8145_2_gram35_rightRows.map Grid.ofRows
private theorem box8145_2_gram35_right_eq : splitChild? row8145Orientation.signs box8145_2_gram34_left 0 0 4 5 (63039195157742) true = box8145_2_gram35_right := by decide +kernel

private def box8145_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram35_left.bind (run row8145Orientation.signs 3 0x213032102154))).map Grid.toRows)
private def box8145_2_gram36_run0 : Option (Grid 12) := box8145_2_gram36_run0Rows.map Grid.ofRows
private theorem box8145_2_gram36_run0_eq : (box8145_2_gram35_left.bind (run row8145Orientation.signs 3 0x213032102154)) = box8145_2_gram36_run0 := by decide +kernel

private theorem box8145_2_gram36_run : box8145_2_gram35_left.bind (run row8145Orientation.signs 3 0x213032102154) = box8145_2_gram36_run0 :=
  box8145_2_gram36_run0_eq

private def box8145_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram36_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram36_left : Option (Grid 12) := box8145_2_gram36_leftRows.map Grid.ofRows
private theorem box8145_2_gram36_left_eq : splitChild? row8145Orientation.signs box8145_2_gram36_run0 0 0 5 6 (63039195157742) false = box8145_2_gram36_left := by decide +kernel

private def box8145_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram36_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram36_right : Option (Grid 12) := box8145_2_gram36_rightRows.map Grid.ofRows
private theorem box8145_2_gram36_right_eq : splitChild? row8145Orientation.signs box8145_2_gram36_run0 0 0 5 6 (63039195157742) true = box8145_2_gram36_right := by decide +kernel

private def box8145_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram36_left.bind (run row8145Orientation.signs 32 0x21655164615421737143516261527432432172302130321042a6a46521657264615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265))).map Grid.toRows)
private def box8145_2_gram37_run0 : Option (Grid 12) := box8145_2_gram37_run0Rows.map Grid.ofRows
private theorem box8145_2_gram37_run0_eq : (box8145_2_gram36_left.bind (run row8145Orientation.signs 32 0x21655164615421737143516261527432432172302130321042a6a46521657264615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265)) = box8145_2_gram37_run0 := by decide +kernel

private def box8145_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram37_run0.bind (run row8145Orientation.signs 5 0x21655164615421737143))).map Grid.toRows)
private def box8145_2_gram37_run32 : Option (Grid 12) := box8145_2_gram37_run32Rows.map Grid.ofRows
private theorem box8145_2_gram37_run32_eq : (box8145_2_gram37_run0.bind (run row8145Orientation.signs 5 0x21655164615421737143)) = box8145_2_gram37_run32 := by decide +kernel

private theorem box8145_2_gram37_run : box8145_2_gram36_left.bind (run row8145Orientation.signs 37 0x21655164615421737143516261527432432172302130321042a6a46521657264615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265) = box8145_2_gram37_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x21655164615421737143516261527432432172302130321042a6a46521657264615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265 box8145_2_gram37_run0_eq (box8145_2_gram37_run32_eq)

def box8145_2_gram37 : Tree 12 := .close 37 0x21655164615421737143516261527432432172302130321042a6a46521657264615465a251422130321074a842a6a465a265216565a251422130321042a6a465a265216565a2a452a265
private theorem box8145_2_gram37_checked : box8145_2_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram37_run (by decide +kernel)

private def box8145_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram36_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_2_gram38_run0 : Option (Grid 12) := box8145_2_gram38_run0Rows.map Grid.ofRows
private theorem box8145_2_gram38_run0_eq : (box8145_2_gram36_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_2_gram38_run0 := by decide +kernel

private theorem box8145_2_gram38_run : box8145_2_gram36_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_2_gram38_run0 :=
  box8145_2_gram38_run0_eq

private def box8145_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram38_run0 0 0 1 5 (88882288865599) false).map Grid.toRows)
private def box8145_2_gram38_left : Option (Grid 12) := box8145_2_gram38_leftRows.map Grid.ofRows
private theorem box8145_2_gram38_left_eq : splitChild? row8145Orientation.signs box8145_2_gram38_run0 0 0 1 5 (88882288865599) false = box8145_2_gram38_left := by decide +kernel

private def box8145_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram38_run0 0 0 1 5 (88882288865599) true).map Grid.toRows)
private def box8145_2_gram38_right : Option (Grid 12) := box8145_2_gram38_rightRows.map Grid.ofRows
private theorem box8145_2_gram38_right_eq : splitChild? row8145Orientation.signs box8145_2_gram38_run0 0 0 1 5 (88882288865599) true = box8145_2_gram38_right := by decide +kernel

private def box8145_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram38_left.bind (run row8145Orientation.signs 11 0x652121303210a452615221303210213032102154a152))).map Grid.toRows)
private def box8145_2_gram39_run0 : Option (Grid 12) := box8145_2_gram39_run0Rows.map Grid.ofRows
private theorem box8145_2_gram39_run0_eq : (box8145_2_gram38_left.bind (run row8145Orientation.signs 11 0x652121303210a452615221303210213032102154a152)) = box8145_2_gram39_run0 := by decide +kernel

private theorem box8145_2_gram39_run : box8145_2_gram38_left.bind (run row8145Orientation.signs 11 0x652121303210a452615221303210213032102154a152) = box8145_2_gram39_run0 :=
  box8145_2_gram39_run0_eq

private def box8145_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram39_run0 0 0 4 5 (39396362540814) false).map Grid.toRows)
private def box8145_2_gram39_left : Option (Grid 12) := box8145_2_gram39_leftRows.map Grid.ofRows
private theorem box8145_2_gram39_left_eq : splitChild? row8145Orientation.signs box8145_2_gram39_run0 0 0 4 5 (39396362540814) false = box8145_2_gram39_left := by decide +kernel

private def box8145_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram39_run0 0 0 4 5 (39396362540814) true).map Grid.toRows)
private def box8145_2_gram39_right : Option (Grid 12) := box8145_2_gram39_rightRows.map Grid.ofRows
private theorem box8145_2_gram39_right_eq : splitChild? row8145Orientation.signs box8145_2_gram39_run0 0 0 4 5 (39396362540814) true = box8145_2_gram39_right := by decide +kernel

private def box8145_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram39_left.bind (run row8145Orientation.signs 10 0x6154516261525142652121303210615421546152))).map Grid.toRows)
private def box8145_2_gram40_run0 : Option (Grid 12) := box8145_2_gram40_run0Rows.map Grid.ofRows
private theorem box8145_2_gram40_run0_eq : (box8145_2_gram39_left.bind (run row8145Orientation.signs 10 0x6154516261525142652121303210615421546152)) = box8145_2_gram40_run0 := by decide +kernel

private theorem box8145_2_gram40_run : box8145_2_gram39_left.bind (run row8145Orientation.signs 10 0x6154516261525142652121303210615421546152) = box8145_2_gram40_run0 :=
  box8145_2_gram40_run0_eq

def box8145_2_gram40 : Tree 12 := .close 10 0x6154516261525142652121303210615421546152
private theorem box8145_2_gram40_checked : box8145_2_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram40_run (by decide +kernel)

private def box8145_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram39_right.bind (run row8145Orientation.signs 32 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162a4528342504240518541652121304310321081a6a265a1848192a16261525042869196514051824165212130321082a681949654865492549154215450424051))).map Grid.toRows)
private def box8145_2_gram41_run0 : Option (Grid 12) := box8145_2_gram41_run0Rows.map Grid.ofRows
private theorem box8145_2_gram41_run0_eq : (box8145_2_gram39_right.bind (run row8145Orientation.signs 32 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162a4528342504240518541652121304310321081a6a265a1848192a16261525042869196514051824165212130321082a681949654865492549154215450424051)) = box8145_2_gram41_run0 := by decide +kernel

private def box8145_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram41_run0.bind (run row8145Orientation.signs 21 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162))).map Grid.toRows)
private def box8145_2_gram41_run32 : Option (Grid 12) := box8145_2_gram41_run32Rows.map Grid.ofRows
private theorem box8145_2_gram41_run32_eq : (box8145_2_gram41_run0.bind (run row8145Orientation.signs 21 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162)) = box8145_2_gram41_run32 := by decide +kernel

private theorem box8145_2_gram41_run : box8145_2_gram39_right.bind (run row8145Orientation.signs 53 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162a4528342504240518541652121304310321081a6a265a1848192a16261525042869196514051824165212130321082a681949654865492549154215450424051) = box8145_2_gram41_run32 :=
  run_from_eq row8145Orientation.signs 32 21 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162a4528342504240518541652121304310321081a6a265a1848192a16261525042869196514051824165212130321082a681949654865492549154215450424051 box8145_2_gram41_run0_eq (box8145_2_gram41_run32_eq)

def box8145_2_gram41 : Tree 12 := .close 53 0x21802130321082a686a521848164865480424051854182418041803185a682a681a686a5a18486545162a4528342504240518541652121304310321081a6a265a1848192a16261525042869196514051824165212130321082a681949654865492549154215450424051
private theorem box8145_2_gram41_checked : box8145_2_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram41_run (by decide +kernel)

def box8145_2_gram39 : Tree 12 := .split 11 0x652121303210a452615221303210213032102154a152 4 5 (39396362540814) box8145_2_gram40 box8145_2_gram41
private theorem box8145_2_gram39_checked : box8145_2_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram39_run box8145_2_gram39_left_eq box8145_2_gram39_right_eq box8145_2_gram40_checked box8145_2_gram41_checked

private def box8145_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram38_right.bind (run row8145Orientation.signs 4 0x5162213032102154))).map Grid.toRows)
private def box8145_2_gram42_run0 : Option (Grid 12) := box8145_2_gram42_run0Rows.map Grid.ofRows
private theorem box8145_2_gram42_run0_eq : (box8145_2_gram38_right.bind (run row8145Orientation.signs 4 0x5162213032102154)) = box8145_2_gram42_run0 := by decide +kernel

private theorem box8145_2_gram42_run : box8145_2_gram38_right.bind (run row8145Orientation.signs 4 0x5162213032102154) = box8145_2_gram42_run0 :=
  box8145_2_gram42_run0_eq

def box8145_2_gram42 : Tree 12 := .close 4 0x5162213032102154
private theorem box8145_2_gram42_checked : box8145_2_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram42_run (by decide +kernel)

def box8145_2_gram38 : Tree 12 := .split 1 0xa265 1 5 (88882288865599) box8145_2_gram39 box8145_2_gram42
private theorem box8145_2_gram38_checked : box8145_2_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram38_run box8145_2_gram38_left_eq box8145_2_gram38_right_eq box8145_2_gram39_checked box8145_2_gram42_checked

def box8145_2_gram36 : Tree 12 := .split 3 0x213032102154 5 6 (63039195157742) box8145_2_gram37 box8145_2_gram38
private theorem box8145_2_gram36_checked : box8145_2_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram36_run box8145_2_gram36_left_eq box8145_2_gram36_right_eq box8145_2_gram37_checked box8145_2_gram38_checked

private def box8145_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram35_right.bind (run row8145Orientation.signs 2 0x92549154))).map Grid.toRows)
private def box8145_2_gram43_run0 : Option (Grid 12) := box8145_2_gram43_run0Rows.map Grid.ofRows
private theorem box8145_2_gram43_run0_eq : (box8145_2_gram35_right.bind (run row8145Orientation.signs 2 0x92549154)) = box8145_2_gram43_run0 := by decide +kernel

private theorem box8145_2_gram43_run : box8145_2_gram35_right.bind (run row8145Orientation.signs 2 0x92549154) = box8145_2_gram43_run0 :=
  box8145_2_gram43_run0_eq

private def box8145_2_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram43_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram43_left : Option (Grid 12) := box8145_2_gram43_leftRows.map Grid.ofRows
private theorem box8145_2_gram43_left_eq : splitChild? row8145Orientation.signs box8145_2_gram43_run0 0 0 5 6 (63039195157742) false = box8145_2_gram43_left := by decide +kernel

private def box8145_2_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram43_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram43_right : Option (Grid 12) := box8145_2_gram43_rightRows.map Grid.ofRows
private theorem box8145_2_gram43_right_eq : splitChild? row8145Orientation.signs box8145_2_gram43_run0 0 0 5 6 (63039195157742) true = box8145_2_gram43_right := by decide +kernel

private def box8145_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram43_left.bind (run row8145Orientation.signs 32 0x865486a285a282412130321082a621a6a18461528642a46182412130321081a6a4654265a165216565a28192a16251622130321082a6a2652165865465a221303210a265216565a2a152a265))).map Grid.toRows)
private def box8145_2_gram44_run0 : Option (Grid 12) := box8145_2_gram44_run0Rows.map Grid.ofRows
private theorem box8145_2_gram44_run0_eq : (box8145_2_gram43_left.bind (run row8145Orientation.signs 32 0x865486a285a282412130321082a621a6a18461528642a46182412130321081a6a4654265a165216565a28192a16251622130321082a6a2652165865465a221303210a265216565a2a152a265)) = box8145_2_gram44_run0 := by decide +kernel

private def box8145_2_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram44_run0.bind (run row8145Orientation.signs 6 0x865486a285a2824121303210))).map Grid.toRows)
private def box8145_2_gram44_run32 : Option (Grid 12) := box8145_2_gram44_run32Rows.map Grid.ofRows
private theorem box8145_2_gram44_run32_eq : (box8145_2_gram44_run0.bind (run row8145Orientation.signs 6 0x865486a285a2824121303210)) = box8145_2_gram44_run32 := by decide +kernel

private theorem box8145_2_gram44_run : box8145_2_gram43_left.bind (run row8145Orientation.signs 38 0x865486a285a282412130321082a621a6a18461528642a46182412130321081a6a4654265a165216565a28192a16251622130321082a6a2652165865465a221303210a265216565a2a152a265) = box8145_2_gram44_run32 :=
  run_from_eq row8145Orientation.signs 32 6 0x865486a285a282412130321082a621a6a18461528642a46182412130321081a6a4654265a165216565a28192a16251622130321082a6a2652165865465a221303210a265216565a2a152a265 box8145_2_gram44_run0_eq (box8145_2_gram44_run32_eq)

def box8145_2_gram44 : Tree 12 := .close 38 0x865486a285a282412130321082a621a6a18461528642a46182412130321081a6a4654265a165216565a28192a16251622130321082a6a2652165865465a221303210a265216565a2a152a265
private theorem box8145_2_gram44_checked : box8145_2_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram43_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram44_run (by decide +kernel)

private def box8145_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram43_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_2_gram45_run0 : Option (Grid 12) := box8145_2_gram45_run0Rows.map Grid.ofRows
private theorem box8145_2_gram45_run0_eq : (box8145_2_gram43_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_2_gram45_run0 := by decide +kernel

private theorem box8145_2_gram45_run : box8145_2_gram43_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_2_gram45_run0 :=
  box8145_2_gram45_run0_eq

private def box8145_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram45_run0 0 0 1 5 (88882288865599) false).map Grid.toRows)
private def box8145_2_gram45_left : Option (Grid 12) := box8145_2_gram45_leftRows.map Grid.ofRows
private theorem box8145_2_gram45_left_eq : splitChild? row8145Orientation.signs box8145_2_gram45_run0 0 0 1 5 (88882288865599) false = box8145_2_gram45_left := by decide +kernel

private def box8145_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram45_run0 0 0 1 5 (88882288865599) true).map Grid.toRows)
private def box8145_2_gram45_right : Option (Grid 12) := box8145_2_gram45_rightRows.map Grid.ofRows
private theorem box8145_2_gram45_right_eq : splitChild? row8145Orientation.signs box8145_2_gram45_run0 0 0 1 5 (88882288865599) true = box8145_2_gram45_right := by decide +kernel

private def box8145_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram45_left.bind (run row8145Orientation.signs 22 0x21303210a1848192a1626152a461925182412130321082a68654a1622130321021303210a16521659154a152))).map Grid.toRows)
private def box8145_2_gram46_run0 : Option (Grid 12) := box8145_2_gram46_run0Rows.map Grid.ofRows
private theorem box8145_2_gram46_run0_eq : (box8145_2_gram45_left.bind (run row8145Orientation.signs 22 0x21303210a1848192a1626152a461925182412130321082a68654a1622130321021303210a16521659154a152)) = box8145_2_gram46_run0 := by decide +kernel

private theorem box8145_2_gram46_run : box8145_2_gram45_left.bind (run row8145Orientation.signs 22 0x21303210a1848192a1626152a461925182412130321082a68654a1622130321021303210a16521659154a152) = box8145_2_gram46_run0 :=
  box8145_2_gram46_run0_eq

private def box8145_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram46_run0 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box8145_2_gram46_left : Option (Grid 12) := box8145_2_gram46_leftRows.map Grid.ofRows
private theorem box8145_2_gram46_left_eq : splitChild? row8145Orientation.signs box8145_2_gram46_run0 0 0 4 5 (86682027774670) false = box8145_2_gram46_left := by decide +kernel

private def box8145_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram46_run0 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box8145_2_gram46_right : Option (Grid 12) := box8145_2_gram46_rightRows.map Grid.ofRows
private theorem box8145_2_gram46_right_eq : splitChild? row8145Orientation.signs box8145_2_gram46_run0 0 0 4 5 (86682027774670) true = box8145_2_gram46_right := by decide +kernel

private def box8145_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram46_left.bind (run row8145Orientation.signs 32 0x61a886a5a1848164a16261528691a461854165212130321086a52184a1626152854281428541824121303210219882a681a6a1849654865492549154a4618541))).map Grid.toRows)
private def box8145_2_gram47_run0 : Option (Grid 12) := box8145_2_gram47_run0Rows.map Grid.ofRows
private theorem box8145_2_gram47_run0_eq : (box8145_2_gram46_left.bind (run row8145Orientation.signs 32 0x61a886a5a1848164a16261528691a461854165212130321086a52184a1626152854281428541824121303210219882a681a6a1849654865492549154a4618541)) = box8145_2_gram47_run0 := by decide +kernel

private theorem box8145_2_gram47_run : box8145_2_gram46_left.bind (run row8145Orientation.signs 32 0x61a886a5a1848164a16261528691a461854165212130321086a52184a1626152854281428541824121303210219882a681a6a1849654865492549154a4618541) = box8145_2_gram47_run0 :=
  box8145_2_gram47_run0_eq

def box8145_2_gram47 : Tree 12 := .close 32 0x61a886a5a1848164a16261528691a461854165212130321086a52184a1626152854281428541824121303210219882a681a6a1849654865492549154a4618541
private theorem box8145_2_gram47_checked : box8145_2_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram47_run (by decide +kernel)

private def box8145_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram46_right.bind (run row8145Orientation.signs 32 0x982121303210219882a681a6a184986491649154a16251628652615285428291a4619251964121303210219882a681a6a184916496548654925491546154a452a4618541))).map Grid.toRows)
private def box8145_2_gram48_run0 : Option (Grid 12) := box8145_2_gram48_run0Rows.map Grid.ofRows
private theorem box8145_2_gram48_run0_eq : (box8145_2_gram46_right.bind (run row8145Orientation.signs 32 0x982121303210219882a681a6a184986491649154a16251628652615285428291a4619251964121303210219882a681a6a184916496548654925491546154a452a4618541)) = box8145_2_gram48_run0 := by decide +kernel

private def box8145_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram48_run0.bind (run row8145Orientation.signs 2 0x98212130))).map Grid.toRows)
private def box8145_2_gram48_run32 : Option (Grid 12) := box8145_2_gram48_run32Rows.map Grid.ofRows
private theorem box8145_2_gram48_run32_eq : (box8145_2_gram48_run0.bind (run row8145Orientation.signs 2 0x98212130)) = box8145_2_gram48_run32 := by decide +kernel

private theorem box8145_2_gram48_run : box8145_2_gram46_right.bind (run row8145Orientation.signs 34 0x982121303210219882a681a6a184986491649154a16251628652615285428291a4619251964121303210219882a681a6a184916496548654925491546154a452a4618541) = box8145_2_gram48_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x982121303210219882a681a6a184986491649154a16251628652615285428291a4619251964121303210219882a681a6a184916496548654925491546154a452a4618541 box8145_2_gram48_run0_eq (box8145_2_gram48_run32_eq)

def box8145_2_gram48 : Tree 12 := .close 34 0x982121303210219882a681a6a184986491649154a16251628652615285428291a4619251964121303210219882a681a6a184916496548654925491546154a452a4618541
private theorem box8145_2_gram48_checked : box8145_2_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram48_run (by decide +kernel)

def box8145_2_gram46 : Tree 12 := .split 22 0x21303210a1848192a1626152a461925182412130321082a68654a1622130321021303210a16521659154a152 4 5 (86682027774670) box8145_2_gram47 box8145_2_gram48
private theorem box8145_2_gram46_checked : box8145_2_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram46_run box8145_2_gram46_left_eq box8145_2_gram46_right_eq box8145_2_gram47_checked box8145_2_gram48_checked

private def box8145_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram45_right.bind (run row8145Orientation.signs 11 0x61526521213032102165516261522130321021652154))).map Grid.toRows)
private def box8145_2_gram49_run0 : Option (Grid 12) := box8145_2_gram49_run0Rows.map Grid.ofRows
private theorem box8145_2_gram49_run0_eq : (box8145_2_gram45_right.bind (run row8145Orientation.signs 11 0x61526521213032102165516261522130321021652154)) = box8145_2_gram49_run0 := by decide +kernel

private theorem box8145_2_gram49_run : box8145_2_gram45_right.bind (run row8145Orientation.signs 11 0x61526521213032102165516261522130321021652154) = box8145_2_gram49_run0 :=
  box8145_2_gram49_run0_eq

def box8145_2_gram49 : Tree 12 := .close 11 0x61526521213032102165516261522130321021652154
private theorem box8145_2_gram49_checked : box8145_2_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram49_run (by decide +kernel)

def box8145_2_gram45 : Tree 12 := .split 1 0xa265 1 5 (88882288865599) box8145_2_gram46 box8145_2_gram49
private theorem box8145_2_gram45_checked : box8145_2_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram43_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram45_run box8145_2_gram45_left_eq box8145_2_gram45_right_eq box8145_2_gram46_checked box8145_2_gram49_checked

def box8145_2_gram43 : Tree 12 := .split 2 0x92549154 5 6 (63039195157742) box8145_2_gram44 box8145_2_gram45
private theorem box8145_2_gram43_checked : box8145_2_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram43_run box8145_2_gram43_left_eq box8145_2_gram43_right_eq box8145_2_gram44_checked box8145_2_gram45_checked

def box8145_2_gram35 : Tree 12 := .split 0 0x0 4 5 (63039195157742) box8145_2_gram36 box8145_2_gram43
private theorem box8145_2_gram35_checked : box8145_2_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram35_run box8145_2_gram35_left_eq box8145_2_gram35_right_eq box8145_2_gram36_checked box8145_2_gram43_checked

private def box8145_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram34_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_2_gram50_run0 : Option (Grid 12) := box8145_2_gram50_run0Rows.map Grid.ofRows
private theorem box8145_2_gram50_run0_eq : (box8145_2_gram34_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_2_gram50_run0 := by decide +kernel

private theorem box8145_2_gram50_run : box8145_2_gram34_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_2_gram50_run0 :=
  box8145_2_gram50_run0_eq

private def box8145_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram50_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram50_left : Option (Grid 12) := box8145_2_gram50_leftRows.map Grid.ofRows
private theorem box8145_2_gram50_left_eq : splitChild? row8145Orientation.signs box8145_2_gram50_run0 0 0 4 5 (63039195157742) false = box8145_2_gram50_left := by decide +kernel

private def box8145_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram50_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram50_right : Option (Grid 12) := box8145_2_gram50_rightRows.map Grid.ofRows
private theorem box8145_2_gram50_right_eq : splitChild? row8145Orientation.signs box8145_2_gram50_run0 0 0 4 5 (63039195157742) true = box8145_2_gram50_right := by decide +kernel

private def box8145_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram50_left.bind (run row8145Orientation.signs 8 0x54212130421032102154405251425041))).map Grid.toRows)
private def box8145_2_gram51_run0 : Option (Grid 12) := box8145_2_gram51_run0Rows.map Grid.ofRows
private theorem box8145_2_gram51_run0_eq : (box8145_2_gram50_left.bind (run row8145Orientation.signs 8 0x54212130421032102154405251425041)) = box8145_2_gram51_run0 := by decide +kernel

private theorem box8145_2_gram51_run : box8145_2_gram50_left.bind (run row8145Orientation.signs 8 0x54212130421032102154405251425041) = box8145_2_gram51_run0 :=
  box8145_2_gram51_run0_eq

def box8145_2_gram51 : Tree 12 := .close 8 0x54212130421032102154405251425041
private theorem box8145_2_gram51_checked : box8145_2_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram51_run (by decide +kernel)

private def box8145_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram50_right.bind (run row8145Orientation.signs 2 0x40212154))).map Grid.toRows)
private def box8145_2_gram52_run0 : Option (Grid 12) := box8145_2_gram52_run0Rows.map Grid.ofRows
private theorem box8145_2_gram52_run0_eq : (box8145_2_gram50_right.bind (run row8145Orientation.signs 2 0x40212154)) = box8145_2_gram52_run0 := by decide +kernel

private theorem box8145_2_gram52_run : box8145_2_gram50_right.bind (run row8145Orientation.signs 2 0x40212154) = box8145_2_gram52_run0 :=
  box8145_2_gram52_run0_eq

private def box8145_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram52_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram52_left : Option (Grid 12) := box8145_2_gram52_leftRows.map Grid.ofRows
private theorem box8145_2_gram52_left_eq : splitChild? row8145Orientation.signs box8145_2_gram52_run0 0 0 5 6 (63039195157742) false = box8145_2_gram52_left := by decide +kernel

private def box8145_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram52_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram52_right : Option (Grid 12) := box8145_2_gram52_rightRows.map Grid.ofRows
private theorem box8145_2_gram52_right_eq : splitChild? row8145Orientation.signs box8145_2_gram52_run0 0 0 5 6 (63039195157742) true = box8145_2_gram52_right := by decide +kernel

private def box8145_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram52_left.bind (run row8145Orientation.signs 21 0x31202165215465a25142213032102154514221303210a2654265215465a2a265426565a2a26565a2a265))).map Grid.toRows)
private def box8145_2_gram53_run0 : Option (Grid 12) := box8145_2_gram53_run0Rows.map Grid.ofRows
private theorem box8145_2_gram53_run0_eq : (box8145_2_gram52_left.bind (run row8145Orientation.signs 21 0x31202165215465a25142213032102154514221303210a2654265215465a2a265426565a2a26565a2a265)) = box8145_2_gram53_run0 := by decide +kernel

private theorem box8145_2_gram53_run : box8145_2_gram52_left.bind (run row8145Orientation.signs 21 0x31202165215465a25142213032102154514221303210a2654265215465a2a265426565a2a26565a2a265) = box8145_2_gram53_run0 :=
  box8145_2_gram53_run0_eq

def box8145_2_gram53 : Tree 12 := .close 21 0x31202165215465a25142213032102154514221303210a2654265215465a2a265426565a2a26565a2a265
private theorem box8145_2_gram53_checked : box8145_2_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram53_run (by decide +kernel)

private theorem box8145_2_gram54_run : box8145_2_gram52_right.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram52_right :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram52_right

private def box8145_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram52_right 0 0 1 5 (166224890194741) false).map Grid.toRows)
private def box8145_2_gram54_left : Option (Grid 12) := box8145_2_gram54_leftRows.map Grid.ofRows
private theorem box8145_2_gram54_left_eq : splitChild? row8145Orientation.signs box8145_2_gram52_right 0 0 1 5 (166224890194741) false = box8145_2_gram54_left := by decide +kernel

private def box8145_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram52_right 0 0 1 5 (166224890194741) true).map Grid.toRows)
private def box8145_2_gram54_right : Option (Grid 12) := box8145_2_gram54_rightRows.map Grid.ofRows
private theorem box8145_2_gram54_right_eq : splitChild? row8145Orientation.signs box8145_2_gram52_right 0 0 1 5 (166224890194741) true = box8145_2_gram54_right := by decide +kernel

private def box8145_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram54_left.bind (run row8145Orientation.signs 12 0x615250424051213032105042405121303210215450424051))).map Grid.toRows)
private def box8145_2_gram55_run0 : Option (Grid 12) := box8145_2_gram55_run0Rows.map Grid.ofRows
private theorem box8145_2_gram55_run0_eq : (box8145_2_gram54_left.bind (run row8145Orientation.signs 12 0x615250424051213032105042405121303210215450424051)) = box8145_2_gram55_run0 := by decide +kernel

private theorem box8145_2_gram55_run : box8145_2_gram54_left.bind (run row8145Orientation.signs 12 0x615250424051213032105042405121303210215450424051) = box8145_2_gram55_run0 :=
  box8145_2_gram55_run0_eq

private def box8145_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram55_run0 0 0 4 5 (86682027774670) false).map Grid.toRows)
private def box8145_2_gram55_left : Option (Grid 12) := box8145_2_gram55_leftRows.map Grid.ofRows
private theorem box8145_2_gram55_left_eq : splitChild? row8145Orientation.signs box8145_2_gram55_run0 0 0 4 5 (86682027774670) false = box8145_2_gram55_left := by decide +kernel

private def box8145_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram55_run0 0 0 4 5 (86682027774670) true).map Grid.toRows)
private def box8145_2_gram55_right : Option (Grid 12) := box8145_2_gram55_rightRows.map Grid.ofRows
private theorem box8145_2_gram55_right_eq : splitChild? row8145Orientation.signs box8145_2_gram55_run0 0 0 4 5 (86682027774670) true = box8145_2_gram55_right := by decide +kernel

private def box8145_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram55_left.bind (run row8145Orientation.signs 6 0x541040525142504240515041))).map Grid.toRows)
private def box8145_2_gram56_run0 : Option (Grid 12) := box8145_2_gram56_run0Rows.map Grid.ofRows
private theorem box8145_2_gram56_run0_eq : (box8145_2_gram55_left.bind (run row8145Orientation.signs 6 0x541040525142504240515041)) = box8145_2_gram56_run0 := by decide +kernel

private theorem box8145_2_gram56_run : box8145_2_gram55_left.bind (run row8145Orientation.signs 6 0x541040525142504240515041) = box8145_2_gram56_run0 :=
  box8145_2_gram56_run0_eq

def box8145_2_gram56 : Tree 12 := .close 6 0x541040525142504240515041
private theorem box8145_2_gram56_checked : box8145_2_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram56_run (by decide +kernel)

private def box8145_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram55_right.bind (run row8145Orientation.signs 8 0x31202165516265212130321021652154))).map Grid.toRows)
private def box8145_2_gram57_run0 : Option (Grid 12) := box8145_2_gram57_run0Rows.map Grid.ofRows
private theorem box8145_2_gram57_run0_eq : (box8145_2_gram55_right.bind (run row8145Orientation.signs 8 0x31202165516265212130321021652154)) = box8145_2_gram57_run0 := by decide +kernel

private theorem box8145_2_gram57_run : box8145_2_gram55_right.bind (run row8145Orientation.signs 8 0x31202165516265212130321021652154) = box8145_2_gram57_run0 :=
  box8145_2_gram57_run0_eq

def box8145_2_gram57 : Tree 12 := .close 8 0x31202165516265212130321021652154
private theorem box8145_2_gram57_checked : box8145_2_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram57_run (by decide +kernel)

def box8145_2_gram55 : Tree 12 := .split 12 0x615250424051213032105042405121303210215450424051 4 5 (86682027774670) box8145_2_gram56 box8145_2_gram57
private theorem box8145_2_gram55_checked : box8145_2_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram55_run box8145_2_gram55_left_eq box8145_2_gram55_right_eq box8145_2_gram56_checked box8145_2_gram57_checked

private def box8145_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram54_right.bind (run row8145Orientation.signs 15 0x421021652154405251425042405150412130321021544052504240515041))).map Grid.toRows)
private def box8145_2_gram58_run0 : Option (Grid 12) := box8145_2_gram58_run0Rows.map Grid.ofRows
private theorem box8145_2_gram58_run0_eq : (box8145_2_gram54_right.bind (run row8145Orientation.signs 15 0x421021652154405251425042405150412130321021544052504240515041)) = box8145_2_gram58_run0 := by decide +kernel

private theorem box8145_2_gram58_run : box8145_2_gram54_right.bind (run row8145Orientation.signs 15 0x421021652154405251425042405150412130321021544052504240515041) = box8145_2_gram58_run0 :=
  box8145_2_gram58_run0_eq

def box8145_2_gram58 : Tree 12 := .close 15 0x421021652154405251425042405150412130321021544052504240515041
private theorem box8145_2_gram58_checked : box8145_2_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram58_run (by decide +kernel)

def box8145_2_gram54 : Tree 12 := .split 0 0x0 1 5 (166224890194741) box8145_2_gram55 box8145_2_gram58
private theorem box8145_2_gram54_checked : box8145_2_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram54_run box8145_2_gram54_left_eq box8145_2_gram54_right_eq box8145_2_gram55_checked box8145_2_gram58_checked

def box8145_2_gram52 : Tree 12 := .split 2 0x40212154 5 6 (63039195157742) box8145_2_gram53 box8145_2_gram54
private theorem box8145_2_gram52_checked : box8145_2_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram50_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram52_run box8145_2_gram52_left_eq box8145_2_gram52_right_eq box8145_2_gram53_checked box8145_2_gram54_checked

def box8145_2_gram50 : Tree 12 := .split 1 0x5041 4 5 (63039195157742) box8145_2_gram51 box8145_2_gram52
private theorem box8145_2_gram50_checked : box8145_2_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram50_run box8145_2_gram50_left_eq box8145_2_gram50_right_eq box8145_2_gram51_checked box8145_2_gram52_checked

def box8145_2_gram34 : Tree 12 := .split 0 0x0 1 5 (127553589530170) box8145_2_gram35 box8145_2_gram50
private theorem box8145_2_gram34_checked : box8145_2_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram34_run box8145_2_gram34_left_eq box8145_2_gram34_right_eq box8145_2_gram35_checked box8145_2_gram50_checked

private def box8145_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram33_right.bind (run row8145Orientation.signs 2 0xb4655062))).map Grid.toRows)
private def box8145_2_gram59_run0 : Option (Grid 12) := box8145_2_gram59_run0Rows.map Grid.ofRows
private theorem box8145_2_gram59_run0_eq : (box8145_2_gram33_right.bind (run row8145Orientation.signs 2 0xb4655062)) = box8145_2_gram59_run0 := by decide +kernel

private theorem box8145_2_gram59_run : box8145_2_gram33_right.bind (run row8145Orientation.signs 2 0xb4655062) = box8145_2_gram59_run0 :=
  box8145_2_gram59_run0_eq

private def box8145_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram59_run0 0 0 1 5 (127553589530170) false).map Grid.toRows)
private def box8145_2_gram59_left : Option (Grid 12) := box8145_2_gram59_leftRows.map Grid.ofRows
private theorem box8145_2_gram59_left_eq : splitChild? row8145Orientation.signs box8145_2_gram59_run0 0 0 1 5 (127553589530170) false = box8145_2_gram59_left := by decide +kernel

private def box8145_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram59_run0 0 0 1 5 (127553589530170) true).map Grid.toRows)
private def box8145_2_gram59_right : Option (Grid 12) := box8145_2_gram59_rightRows.map Grid.ofRows
private theorem box8145_2_gram59_right_eq : splitChild? row8145Orientation.signs box8145_2_gram59_run0 0 0 1 5 (127553589530170) true = box8145_2_gram59_right := by decide +kernel

private theorem box8145_2_gram60_run : box8145_2_gram59_left.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram59_left :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram59_left

private def box8145_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram59_left 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram60_left : Option (Grid 12) := box8145_2_gram60_leftRows.map Grid.ofRows
private theorem box8145_2_gram60_left_eq : splitChild? row8145Orientation.signs box8145_2_gram59_left 0 0 4 5 (63039195157742) false = box8145_2_gram60_left := by decide +kernel

private def box8145_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram59_left 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram60_right : Option (Grid 12) := box8145_2_gram60_rightRows.map Grid.ofRows
private theorem box8145_2_gram60_right_eq : splitChild? row8145Orientation.signs box8145_2_gram59_left 0 0 4 5 (63039195157742) true = box8145_2_gram60_right := by decide +kernel

private def box8145_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram60_left.bind (run row8145Orientation.signs 5 0x21303210213032102154))).map Grid.toRows)
private def box8145_2_gram61_run0 : Option (Grid 12) := box8145_2_gram61_run0Rows.map Grid.ofRows
private theorem box8145_2_gram61_run0_eq : (box8145_2_gram60_left.bind (run row8145Orientation.signs 5 0x21303210213032102154)) = box8145_2_gram61_run0 := by decide +kernel

private theorem box8145_2_gram61_run : box8145_2_gram60_left.bind (run row8145Orientation.signs 5 0x21303210213032102154) = box8145_2_gram61_run0 :=
  box8145_2_gram61_run0_eq

private def box8145_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram61_run0 0 0 5 6 (157610525625455) false).map Grid.toRows)
private def box8145_2_gram61_left : Option (Grid 12) := box8145_2_gram61_leftRows.map Grid.ofRows
private theorem box8145_2_gram61_left_eq : splitChild? row8145Orientation.signs box8145_2_gram61_run0 0 0 5 6 (157610525625455) false = box8145_2_gram61_left := by decide +kernel

private def box8145_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram61_run0 0 0 5 6 (157610525625455) true).map Grid.toRows)
private def box8145_2_gram61_right : Option (Grid 12) := box8145_2_gram61_rightRows.map Grid.ofRows
private theorem box8145_2_gram61_right_eq : splitChild? row8145Orientation.signs box8145_2_gram61_run0 0 0 5 6 (157610525625455) true = box8145_2_gram61_right := by decide +kernel

private def box8145_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram61_left.bind (run row8145Orientation.signs 5 0x65212130321021545162))).map Grid.toRows)
private def box8145_2_gram62_run0 : Option (Grid 12) := box8145_2_gram62_run0Rows.map Grid.ofRows
private theorem box8145_2_gram62_run0_eq : (box8145_2_gram61_left.bind (run row8145Orientation.signs 5 0x65212130321021545162)) = box8145_2_gram62_run0 := by decide +kernel

private theorem box8145_2_gram62_run : box8145_2_gram61_left.bind (run row8145Orientation.signs 5 0x65212130321021545162) = box8145_2_gram62_run0 :=
  box8145_2_gram62_run0_eq

def box8145_2_gram62 : Tree 12 := .close 5 0x65212130321021545162
private theorem box8145_2_gram62_checked : box8145_2_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram62_run (by decide +kernel)

private def box8145_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram61_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_2_gram63_run0 : Option (Grid 12) := box8145_2_gram63_run0Rows.map Grid.ofRows
private theorem box8145_2_gram63_run0_eq : (box8145_2_gram61_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_2_gram63_run0 := by decide +kernel

private theorem box8145_2_gram63_run : box8145_2_gram61_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_2_gram63_run0 :=
  box8145_2_gram63_run0_eq

def box8145_2_gram63 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_2_gram63_checked : box8145_2_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram63_run (by decide +kernel)

def box8145_2_gram61 : Tree 12 := .split 5 0x21303210213032102154 5 6 (157610525625455) box8145_2_gram62 box8145_2_gram63
private theorem box8145_2_gram61_checked : box8145_2_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram60_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram61_run box8145_2_gram61_left_eq box8145_2_gram61_right_eq box8145_2_gram62_checked box8145_2_gram63_checked

private def box8145_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram60_right.bind (run row8145Orientation.signs 32 0x83212130321082a621a6a284a1848164a19281928652a152615283428241432121303210618421848192824121404310a9b885a682a68196b864a254a452405186b9a4b8b465a265b8649164516496548654925491546542))).map Grid.toRows)
private def box8145_2_gram64_run0 : Option (Grid 12) := box8145_2_gram64_run0Rows.map Grid.ofRows
private theorem box8145_2_gram64_run0_eq : (box8145_2_gram60_right.bind (run row8145Orientation.signs 32 0x83212130321082a621a6a284a1848164a19281928652a152615283428241432121303210618421848192824121404310a9b885a682a68196b864a254a452405186b9a4b8b465a265b8649164516496548654925491546542)) = box8145_2_gram64_run0 := by decide +kernel

private def box8145_2_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram64_run0.bind (run row8145Orientation.signs 12 0x83212130321082a621a6a284a1848164a19281928652a152))).map Grid.toRows)
private def box8145_2_gram64_run32 : Option (Grid 12) := box8145_2_gram64_run32Rows.map Grid.ofRows
private theorem box8145_2_gram64_run32_eq : (box8145_2_gram64_run0.bind (run row8145Orientation.signs 12 0x83212130321082a621a6a284a1848164a19281928652a152)) = box8145_2_gram64_run32 := by decide +kernel

private theorem box8145_2_gram64_run : box8145_2_gram60_right.bind (run row8145Orientation.signs 44 0x83212130321082a621a6a284a1848164a19281928652a152615283428241432121303210618421848192824121404310a9b885a682a68196b864a254a452405186b9a4b8b465a265b8649164516496548654925491546542) = box8145_2_gram64_run32 :=
  run_from_eq row8145Orientation.signs 32 12 0x83212130321082a621a6a284a1848164a19281928652a152615283428241432121303210618421848192824121404310a9b885a682a68196b864a254a452405186b9a4b8b465a265b8649164516496548654925491546542 box8145_2_gram64_run0_eq (box8145_2_gram64_run32_eq)

def box8145_2_gram64 : Tree 12 := .close 44 0x83212130321082a621a6a284a1848164a19281928652a152615283428241432121303210618421848192824121404310a9b885a682a68196b864a254a452405186b9a4b8b465a265b8649164516496548654925491546542
private theorem box8145_2_gram64_checked : box8145_2_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram64_run (by decide +kernel)

def box8145_2_gram60 : Tree 12 := .split 0 0x0 4 5 (63039195157742) box8145_2_gram61 box8145_2_gram64
private theorem box8145_2_gram60_checked : box8145_2_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram60_run box8145_2_gram60_left_eq box8145_2_gram60_right_eq box8145_2_gram61_checked box8145_2_gram64_checked

private def box8145_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram59_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_2_gram65_run0 : Option (Grid 12) := box8145_2_gram65_run0Rows.map Grid.ofRows
private theorem box8145_2_gram65_run0_eq : (box8145_2_gram59_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_2_gram65_run0 := by decide +kernel

private theorem box8145_2_gram65_run : box8145_2_gram59_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_2_gram65_run0 :=
  box8145_2_gram65_run0_eq

private def box8145_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram65_run0 0 0 4 5 (63039195157742) false).map Grid.toRows)
private def box8145_2_gram65_left : Option (Grid 12) := box8145_2_gram65_leftRows.map Grid.ofRows
private theorem box8145_2_gram65_left_eq : splitChild? row8145Orientation.signs box8145_2_gram65_run0 0 0 4 5 (63039195157742) false = box8145_2_gram65_left := by decide +kernel

private def box8145_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram65_run0 0 0 4 5 (63039195157742) true).map Grid.toRows)
private def box8145_2_gram65_right : Option (Grid 12) := box8145_2_gram65_rightRows.map Grid.ofRows
private theorem box8145_2_gram65_right_eq : splitChild? row8145Orientation.signs box8145_2_gram65_run0 0 0 4 5 (63039195157742) true = box8145_2_gram65_right := by decide +kernel

private def box8145_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram65_left.bind (run row8145Orientation.signs 4 0x5410405251425041))).map Grid.toRows)
private def box8145_2_gram66_run0 : Option (Grid 12) := box8145_2_gram66_run0Rows.map Grid.ofRows
private theorem box8145_2_gram66_run0_eq : (box8145_2_gram65_left.bind (run row8145Orientation.signs 4 0x5410405251425041)) = box8145_2_gram66_run0 := by decide +kernel

private theorem box8145_2_gram66_run : box8145_2_gram65_left.bind (run row8145Orientation.signs 4 0x5410405251425041) = box8145_2_gram66_run0 :=
  box8145_2_gram66_run0_eq

def box8145_2_gram66 : Tree 12 := .close 4 0x5410405251425041
private theorem box8145_2_gram66_checked : box8145_2_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram65_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram66_run (by decide +kernel)

private def box8145_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram65_right.bind (run row8145Orientation.signs 19 0xa4b874b882a6b864a25421306320321086b9a7b8a4b8b4657564965486549254215460526542))).map Grid.toRows)
private def box8145_2_gram67_run0 : Option (Grid 12) := box8145_2_gram67_run0Rows.map Grid.ofRows
private theorem box8145_2_gram67_run0_eq : (box8145_2_gram65_right.bind (run row8145Orientation.signs 19 0xa4b874b882a6b864a25421306320321086b9a7b8a4b8b4657564965486549254215460526542)) = box8145_2_gram67_run0 := by decide +kernel

private theorem box8145_2_gram67_run : box8145_2_gram65_right.bind (run row8145Orientation.signs 19 0xa4b874b882a6b864a25421306320321086b9a7b8a4b8b4657564965486549254215460526542) = box8145_2_gram67_run0 :=
  box8145_2_gram67_run0_eq

private def box8145_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram67_run0 0 0 1 5 (166224890194741) false).map Grid.toRows)
private def box8145_2_gram67_left : Option (Grid 12) := box8145_2_gram67_leftRows.map Grid.ofRows
private theorem box8145_2_gram67_left_eq : splitChild? row8145Orientation.signs box8145_2_gram67_run0 0 0 1 5 (166224890194741) false = box8145_2_gram67_left := by decide +kernel

private def box8145_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram67_run0 0 0 1 5 (166224890194741) true).map Grid.toRows)
private def box8145_2_gram67_right : Option (Grid 12) := box8145_2_gram67_rightRows.map Grid.ofRows
private theorem box8145_2_gram67_right_eq : splitChild? row8145Orientation.signs box8145_2_gram67_run0 0 0 1 5 (166224890194741) true = box8145_2_gram67_right := by decide +kernel

private def box8145_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram67_left.bind (run row8145Orientation.signs 25 0x3120328782a672a5a265a2842184657476548192834275418241724143217130213043103210819691542154705450424051))).map Grid.toRows)
private def box8145_2_gram68_run0 : Option (Grid 12) := box8145_2_gram68_run0Rows.map Grid.ofRows
private theorem box8145_2_gram68_run0_eq : (box8145_2_gram67_left.bind (run row8145Orientation.signs 25 0x3120328782a672a5a265a2842184657476548192834275418241724143217130213043103210819691542154705450424051)) = box8145_2_gram68_run0 := by decide +kernel

private theorem box8145_2_gram68_run : box8145_2_gram67_left.bind (run row8145Orientation.signs 25 0x3120328782a672a5a265a2842184657476548192834275418241724143217130213043103210819691542154705450424051) = box8145_2_gram68_run0 :=
  box8145_2_gram68_run0_eq

def box8145_2_gram68 : Tree 12 := .close 25 0x3120328782a672a5a265a2842184657476548192834275418241724143217130213043103210819691542154705450424051
private theorem box8145_2_gram68_checked : box8145_2_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram67_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram68_run (by decide +kernel)

private def box8145_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram67_right.bind (run row8145Orientation.signs 6 0x643163104310406260525041))).map Grid.toRows)
private def box8145_2_gram69_run0 : Option (Grid 12) := box8145_2_gram69_run0Rows.map Grid.ofRows
private theorem box8145_2_gram69_run0_eq : (box8145_2_gram67_right.bind (run row8145Orientation.signs 6 0x643163104310406260525041)) = box8145_2_gram69_run0 := by decide +kernel

private theorem box8145_2_gram69_run : box8145_2_gram67_right.bind (run row8145Orientation.signs 6 0x643163104310406260525041) = box8145_2_gram69_run0 :=
  box8145_2_gram69_run0_eq

def box8145_2_gram69 : Tree 12 := .close 6 0x643163104310406260525041
private theorem box8145_2_gram69_checked : box8145_2_gram69.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram69_run (by decide +kernel)

def box8145_2_gram67 : Tree 12 := .split 19 0xa4b874b882a6b864a25421306320321086b9a7b8a4b8b4657564965486549254215460526542 1 5 (166224890194741) box8145_2_gram68 box8145_2_gram69
private theorem box8145_2_gram67_checked : box8145_2_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram65_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram67_run box8145_2_gram67_left_eq box8145_2_gram67_right_eq box8145_2_gram68_checked box8145_2_gram69_checked

def box8145_2_gram65 : Tree 12 := .split 1 0x5041 4 5 (63039195157742) box8145_2_gram66 box8145_2_gram67
private theorem box8145_2_gram65_checked : box8145_2_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram59_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram65_run box8145_2_gram65_left_eq box8145_2_gram65_right_eq box8145_2_gram66_checked box8145_2_gram67_checked

def box8145_2_gram59 : Tree 12 := .split 2 0xb4655062 1 5 (127553589530170) box8145_2_gram60 box8145_2_gram65
private theorem box8145_2_gram59_checked : box8145_2_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram59_run box8145_2_gram59_left_eq box8145_2_gram59_right_eq box8145_2_gram60_checked box8145_2_gram65_checked

def box8145_2_gram33 : Tree 12 := .split 0 0x0 5 6 (110324860391599) box8145_2_gram34 box8145_2_gram59
private theorem box8145_2_gram33_checked : box8145_2_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram32_left = true :=
  Tree.checkToFrom_split_eq box8145_2_gram33_run box8145_2_gram33_left_eq box8145_2_gram33_right_eq box8145_2_gram34_checked box8145_2_gram59_checked

private def box8145_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram32_right.bind (run row8145Orientation.signs 10 0x726482548542b4a882a6a26586a4a45265424295))).map Grid.toRows)
private def box8145_2_gram70_run0 : Option (Grid 12) := box8145_2_gram70_run0Rows.map Grid.ofRows
private theorem box8145_2_gram70_run0_eq : (box8145_2_gram32_right.bind (run row8145Orientation.signs 10 0x726482548542b4a882a6a26586a4a45265424295)) = box8145_2_gram70_run0 := by decide +kernel

private theorem box8145_2_gram70_run : box8145_2_gram32_right.bind (run row8145Orientation.signs 10 0x726482548542b4a882a6a26586a4a45265424295) = box8145_2_gram70_run0 :=
  box8145_2_gram70_run0_eq

private def box8145_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram70_run0 0 0 1 5 (127553589530170) false).map Grid.toRows)
private def box8145_2_gram70_left : Option (Grid 12) := box8145_2_gram70_leftRows.map Grid.ofRows
private theorem box8145_2_gram70_left_eq : splitChild? row8145Orientation.signs box8145_2_gram70_run0 0 0 1 5 (127553589530170) false = box8145_2_gram70_left := by decide +kernel

private def box8145_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram70_run0 0 0 1 5 (127553589530170) true).map Grid.toRows)
private def box8145_2_gram70_right : Option (Grid 12) := box8145_2_gram70_rightRows.map Grid.ofRows
private theorem box8145_2_gram70_right_eq : splitChild? row8145Orientation.signs box8145_2_gram70_run0 0 0 1 5 (127553589530170) true = box8145_2_gram70_right := by decide +kernel

private def box8145_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram70_left.bind (run row8145Orientation.signs 16 0x2173714343827432824143217230213032102184815282412130321021848165))).map Grid.toRows)
private def box8145_2_gram71_run0 : Option (Grid 12) := box8145_2_gram71_run0Rows.map Grid.ofRows
private theorem box8145_2_gram71_run0_eq : (box8145_2_gram70_left.bind (run row8145Orientation.signs 16 0x2173714343827432824143217230213032102184815282412130321021848165)) = box8145_2_gram71_run0 := by decide +kernel

private theorem box8145_2_gram71_run : box8145_2_gram70_left.bind (run row8145Orientation.signs 16 0x2173714343827432824143217230213032102184815282412130321021848165) = box8145_2_gram71_run0 :=
  box8145_2_gram71_run0_eq

def box8145_2_gram71 : Tree 12 := .close 16 0x2173714343827432824143217230213032102184815282412130321021848165
private theorem box8145_2_gram71_checked : box8145_2_gram71.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram70_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram71_run (by decide +kernel)

private theorem box8145_2_gram72_run : box8145_2_gram70_right.bind (run row8145Orientation.signs 0 0x0) = box8145_2_gram70_right :=
  run_from_zero row8145Orientation.signs 0 box8145_2_gram70_right

private def box8145_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram70_right 0 0 5 6 (69033331940555) false).map Grid.toRows)
private def box8145_2_gram72_left : Option (Grid 12) := box8145_2_gram72_leftRows.map Grid.ofRows
private theorem box8145_2_gram72_left_eq : splitChild? row8145Orientation.signs box8145_2_gram70_right 0 0 5 6 (69033331940555) false = box8145_2_gram72_left := by decide +kernel

private def box8145_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_2_gram70_right 0 0 5 6 (69033331940555) true).map Grid.toRows)
private def box8145_2_gram72_right : Option (Grid 12) := box8145_2_gram72_rightRows.map Grid.ofRows
private theorem box8145_2_gram72_right_eq : splitChild? row8145Orientation.signs box8145_2_gram70_right 0 0 5 6 (69033331940555) true = box8145_2_gram72_right := by decide +kernel

private def box8145_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram72_left.bind (run row8145Orientation.signs 32 0xa68286528532824153212130532032102184819291529142213032109285218481929152854282a6928586548254915465a25492854282a69285a2658654825465a25492854282a69285a26586a465a2a45292a5a265))).map Grid.toRows)
private def box8145_2_gram73_run0 : Option (Grid 12) := box8145_2_gram73_run0Rows.map Grid.ofRows
private theorem box8145_2_gram73_run0_eq : (box8145_2_gram72_left.bind (run row8145Orientation.signs 32 0xa68286528532824153212130532032102184819291529142213032109285218481929152854282a6928586548254915465a25492854282a69285a2658654825465a25492854282a69285a26586a465a2a45292a5a265)) = box8145_2_gram73_run0 := by decide +kernel

private def box8145_2_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram73_run0.bind (run row8145Orientation.signs 11 0xa6828652853282415321213053203210218481929152))).map Grid.toRows)
private def box8145_2_gram73_run32 : Option (Grid 12) := box8145_2_gram73_run32Rows.map Grid.ofRows
private theorem box8145_2_gram73_run32_eq : (box8145_2_gram73_run0.bind (run row8145Orientation.signs 11 0xa6828652853282415321213053203210218481929152)) = box8145_2_gram73_run32 := by decide +kernel

private theorem box8145_2_gram73_run : box8145_2_gram72_left.bind (run row8145Orientation.signs 43 0xa68286528532824153212130532032102184819291529142213032109285218481929152854282a6928586548254915465a25492854282a69285a2658654825465a25492854282a69285a26586a465a2a45292a5a265) = box8145_2_gram73_run32 :=
  run_from_eq row8145Orientation.signs 32 11 0xa68286528532824153212130532032102184819291529142213032109285218481929152854282a6928586548254915465a25492854282a69285a2658654825465a25492854282a69285a26586a465a2a45292a5a265 box8145_2_gram73_run0_eq (box8145_2_gram73_run32_eq)

def box8145_2_gram73 : Tree 12 := .close 43 0xa68286528532824153212130532032102184819291529142213032109285218481929152854282a6928586548254915465a25492854282a69285a2658654825465a25492854282a69285a26586a465a2a45292a5a265
private theorem box8145_2_gram73_checked : box8145_2_gram73.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram72_left = true :=
  Tree.checkToFrom_close_eq box8145_2_gram73_run (by decide +kernel)

private def box8145_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram72_right.bind (run row8145Orientation.signs 32 0x32b7b385327472434382536283426342634153418241432121304310321072a9a7b897b874b8b2987298219872b642b68196b285b594b86498649164965492549154854254b996b8b29882a6b4658654))).map Grid.toRows)
private def box8145_2_gram74_run0 : Option (Grid 12) := box8145_2_gram74_run0Rows.map Grid.ofRows
private theorem box8145_2_gram74_run0_eq : (box8145_2_gram72_right.bind (run row8145Orientation.signs 32 0x32b7b385327472434382536283426342634153418241432121304310321072a9a7b897b874b8b2987298219872b642b68196b285b594b86498649164965492549154854254b996b8b29882a6b4658654)) = box8145_2_gram74_run0 := by decide +kernel

private def box8145_2_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_2_gram74_run0.bind (run row8145Orientation.signs 8 0x32b7b385327472434382536283426342))).map Grid.toRows)
private def box8145_2_gram74_run32 : Option (Grid 12) := box8145_2_gram74_run32Rows.map Grid.ofRows
private theorem box8145_2_gram74_run32_eq : (box8145_2_gram74_run0.bind (run row8145Orientation.signs 8 0x32b7b385327472434382536283426342)) = box8145_2_gram74_run32 := by decide +kernel

private theorem box8145_2_gram74_run : box8145_2_gram72_right.bind (run row8145Orientation.signs 40 0x32b7b385327472434382536283426342634153418241432121304310321072a9a7b897b874b8b2987298219872b642b68196b285b594b86498649164965492549154854254b996b8b29882a6b4658654) = box8145_2_gram74_run32 :=
  run_from_eq row8145Orientation.signs 32 8 0x32b7b385327472434382536283426342634153418241432121304310321072a9a7b897b874b8b2987298219872b642b68196b285b594b86498649164965492549154854254b996b8b29882a6b4658654 box8145_2_gram74_run0_eq (box8145_2_gram74_run32_eq)

def box8145_2_gram74 : Tree 12 := .close 40 0x32b7b385327472434382536283426342634153418241432121304310321072a9a7b897b874b8b2987298219872b642b68196b285b594b86498649164965492549154854254b996b8b29882a6b4658654
private theorem box8145_2_gram74_checked : box8145_2_gram74.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box8145_2_gram74_run (by decide +kernel)

def box8145_2_gram72 : Tree 12 := .split 0 0x0 5 6 (69033331940555) box8145_2_gram73 box8145_2_gram74
private theorem box8145_2_gram72_checked : box8145_2_gram72.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram70_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram72_run box8145_2_gram72_left_eq box8145_2_gram72_right_eq box8145_2_gram73_checked box8145_2_gram74_checked

def box8145_2_gram70 : Tree 12 := .split 10 0x726482548542b4a882a6a26586a4a45265424295 1 5 (127553589530170) box8145_2_gram71 box8145_2_gram72
private theorem box8145_2_gram70_checked : box8145_2_gram70.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram32_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram70_run box8145_2_gram70_left_eq box8145_2_gram70_right_eq box8145_2_gram71_checked box8145_2_gram72_checked

def box8145_2_gram32 : Tree 12 := .split 0 0x0 4 5 (110324860391599) box8145_2_gram33 box8145_2_gram70
theorem box8145_2_gram32_checked : box8145_2_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_2_gram32_run box8145_2_gram32_left_eq box8145_2_gram32_right_eq box8145_2_gram33_checked box8145_2_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
