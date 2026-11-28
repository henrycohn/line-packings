module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27477_12_start : Option (Grid 12) := box27477_12_startRows.map Grid.ofRows
private theorem box27477_12_start_eq : (some (angleStart row27477Pattern row27477Cuts (208221114021707, 208590549928640))) = box27477_12_start := by decide +kernel

private def box27477_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_start.bind (run row27477Orientation.signs 11 0x76536052635065216021502132102165635165212150))).map Grid.toRows)
private def box27477_12_gram0_run0 : Option (Grid 12) := box27477_12_gram0_run0Rows.map Grid.ofRows
private theorem box27477_12_gram0_run0_eq : (box27477_12_start.bind (run row27477Orientation.signs 11 0x76536052635065216021502132102165635165212150)) = box27477_12_gram0_run0 := by decide +kernel

private theorem box27477_12_gram0_run : box27477_12_start.bind (run row27477Orientation.signs 11 0x76536052635065216021502132102165635165212150) = box27477_12_gram0_run0 :=
  box27477_12_gram0_run0_eq

private def box27477_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram0_run0 0 0 0 7 (104170269897173) false).map Grid.toRows)
private def box27477_12_gram0_left : Option (Grid 12) := box27477_12_gram0_leftRows.map Grid.ofRows
private theorem box27477_12_gram0_left_eq : splitChild? row27477Orientation.signs box27477_12_gram0_run0 0 0 0 7 (104170269897173) false = box27477_12_gram0_left := by decide +kernel

private def box27477_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram0_run0 0 0 0 7 (104170269897173) true).map Grid.toRows)
private def box27477_12_gram0_right : Option (Grid 12) := box27477_12_gram0_rightRows.map Grid.ofRows
private theorem box27477_12_gram0_right_eq : splitChild? row27477Orientation.signs box27477_12_gram0_run0 0 0 0 7 (104170269897173) true = box27477_12_gram0_right := by decide +kernel

private theorem box27477_12_gram1_run : box27477_12_gram0_left.bind (run row27477Orientation.signs 0 0x0) = box27477_12_gram0_left :=
  run_from_zero row27477Orientation.signs 0 box27477_12_gram0_left

private def box27477_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram0_left 0 0 1 7 (-112534333155220) false).map Grid.toRows)
private def box27477_12_gram1_left : Option (Grid 12) := box27477_12_gram1_leftRows.map Grid.ofRows
private theorem box27477_12_gram1_left_eq : splitChild? row27477Orientation.signs box27477_12_gram0_left 0 0 1 7 (-112534333155220) false = box27477_12_gram1_left := by decide +kernel

private def box27477_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram0_left 0 0 1 7 (-112534333155220) true).map Grid.toRows)
private def box27477_12_gram1_right : Option (Grid 12) := box27477_12_gram1_rightRows.map Grid.ofRows
private theorem box27477_12_gram1_right_eq : splitChild? row27477Orientation.signs box27477_12_gram0_left 0 0 1 7 (-112534333155220) true = box27477_12_gram1_right := by decide +kernel

private def box27477_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram1_left.bind (run row27477Orientation.signs 3 0x917376217321))).map Grid.toRows)
private def box27477_12_gram2_run0 : Option (Grid 12) := box27477_12_gram2_run0Rows.map Grid.ofRows
private theorem box27477_12_gram2_run0_eq : (box27477_12_gram1_left.bind (run row27477Orientation.signs 3 0x917376217321)) = box27477_12_gram2_run0 := by decide +kernel

private theorem box27477_12_gram2_run : box27477_12_gram1_left.bind (run row27477Orientation.signs 3 0x917376217321) = box27477_12_gram2_run0 :=
  box27477_12_gram2_run0_eq

private def box27477_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram2_run0 0 0 0 7 (65379215690815) false).map Grid.toRows)
private def box27477_12_gram2_left : Option (Grid 12) := box27477_12_gram2_leftRows.map Grid.ofRows
private theorem box27477_12_gram2_left_eq : splitChild? row27477Orientation.signs box27477_12_gram2_run0 0 0 0 7 (65379215690815) false = box27477_12_gram2_left := by decide +kernel

private def box27477_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram2_run0 0 0 0 7 (65379215690815) true).map Grid.toRows)
private def box27477_12_gram2_right : Option (Grid 12) := box27477_12_gram2_rightRows.map Grid.ofRows
private theorem box27477_12_gram2_right_eq : splitChild? row27477Orientation.signs box27477_12_gram2_run0 0 0 0 7 (65379215690815) true = box27477_12_gram2_right := by decide +kernel

private def box27477_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram2_left.bind (run row27477Orientation.signs 16 0x3210923153215021213032109264506195412130426560945471967032707130))).map Grid.toRows)
private def box27477_12_gram3_run0 : Option (Grid 12) := box27477_12_gram3_run0Rows.map Grid.ofRows
private theorem box27477_12_gram3_run0_eq : (box27477_12_gram2_left.bind (run row27477Orientation.signs 16 0x3210923153215021213032109264506195412130426560945471967032707130)) = box27477_12_gram3_run0 := by decide +kernel

private theorem box27477_12_gram3_run : box27477_12_gram2_left.bind (run row27477Orientation.signs 16 0x3210923153215021213032109264506195412130426560945471967032707130) = box27477_12_gram3_run0 :=
  box27477_12_gram3_run0_eq

private def box27477_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram3_run0 0 0 1 7 (-137019435952567) false).map Grid.toRows)
private def box27477_12_gram3_left : Option (Grid 12) := box27477_12_gram3_leftRows.map Grid.ofRows
private theorem box27477_12_gram3_left_eq : splitChild? row27477Orientation.signs box27477_12_gram3_run0 0 0 1 7 (-137019435952567) false = box27477_12_gram3_left := by decide +kernel

private def box27477_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram3_run0 0 0 1 7 (-137019435952567) true).map Grid.toRows)
private def box27477_12_gram3_right : Option (Grid 12) := box27477_12_gram3_rightRows.map Grid.ofRows
private theorem box27477_12_gram3_right_eq : splitChild? row27477Orientation.signs box27477_12_gram3_run0 0 0 1 7 (-137019435952567) true = box27477_12_gram3_right := by decide +kernel

private def box27477_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram3_left.bind (run row27477Orientation.signs 21 0x916363729172713292319170213032106397617497649673917321739073765363727032327176217321))).map Grid.toRows)
private def box27477_12_gram4_run0 : Option (Grid 12) := box27477_12_gram4_run0Rows.map Grid.ofRows
private theorem box27477_12_gram4_run0_eq : (box27477_12_gram3_left.bind (run row27477Orientation.signs 21 0x916363729172713292319170213032106397617497649673917321739073765363727032327176217321)) = box27477_12_gram4_run0 := by decide +kernel

private theorem box27477_12_gram4_run : box27477_12_gram3_left.bind (run row27477Orientation.signs 21 0x916363729172713292319170213032106397617497649673917321739073765363727032327176217321) = box27477_12_gram4_run0 :=
  box27477_12_gram4_run0_eq

def box27477_12_gram4 : Tree 12 := .close 21 0x916363729172713292319170213032106397617497649673917321739073765363727032327176217321
private theorem box27477_12_gram4_checked : box27477_12_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box27477_12_gram4_run (by decide +kernel)

private def box27477_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram3_right.bind (run row27477Orientation.signs 5 0x40314350426554714371))).map Grid.toRows)
private def box27477_12_gram5_run0 : Option (Grid 12) := box27477_12_gram5_run0Rows.map Grid.ofRows
private theorem box27477_12_gram5_run0_eq : (box27477_12_gram3_right.bind (run row27477Orientation.signs 5 0x40314350426554714371)) = box27477_12_gram5_run0 := by decide +kernel

private theorem box27477_12_gram5_run : box27477_12_gram3_right.bind (run row27477Orientation.signs 5 0x40314350426554714371) = box27477_12_gram5_run0 :=
  box27477_12_gram5_run0_eq

private def box27477_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram5_run0 0 0 0 7 (45983688587636) false).map Grid.toRows)
private def box27477_12_gram5_left : Option (Grid 12) := box27477_12_gram5_leftRows.map Grid.ofRows
private theorem box27477_12_gram5_left_eq : splitChild? row27477Orientation.signs box27477_12_gram5_run0 0 0 0 7 (45983688587636) false = box27477_12_gram5_left := by decide +kernel

private def box27477_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram5_run0 0 0 0 7 (45983688587636) true).map Grid.toRows)
private def box27477_12_gram5_right : Option (Grid 12) := box27477_12_gram5_rightRows.map Grid.ofRows
private theorem box27477_12_gram5_right_eq : splitChild? row27477Orientation.signs box27477_12_gram5_run0 0 0 0 7 (45983688587636) true = box27477_12_gram5_right := by decide +kernel

private def box27477_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram5_left.bind (run row27477Orientation.signs 26 0x91639162965291326132652163212130612052106395926563946094957392735273907350734071537032707350974071307320))).map Grid.toRows)
private def box27477_12_gram6_run0 : Option (Grid 12) := box27477_12_gram6_run0Rows.map Grid.ofRows
private theorem box27477_12_gram6_run0_eq : (box27477_12_gram5_left.bind (run row27477Orientation.signs 26 0x91639162965291326132652163212130612052106395926563946094957392735273907350734071537032707350974071307320)) = box27477_12_gram6_run0 := by decide +kernel

private theorem box27477_12_gram6_run : box27477_12_gram5_left.bind (run row27477Orientation.signs 26 0x91639162965291326132652163212130612052106395926563946094957392735273907350734071537032707350974071307320) = box27477_12_gram6_run0 :=
  box27477_12_gram6_run0_eq

def box27477_12_gram6 : Tree 12 := .close 26 0x91639162965291326132652163212130612052106395926563946094957392735273907350734071537032707350974071307320
private theorem box27477_12_gram6_checked : box27477_12_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27477_12_gram6_run (by decide +kernel)

private def box27477_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram5_right.bind (run row27477Orientation.signs 25 0x5021213032109764926492735073532196702130732032106094976460219670213032107653425163215321602121303270))).map Grid.toRows)
private def box27477_12_gram7_run0 : Option (Grid 12) := box27477_12_gram7_run0Rows.map Grid.ofRows
private theorem box27477_12_gram7_run0_eq : (box27477_12_gram5_right.bind (run row27477Orientation.signs 25 0x5021213032109764926492735073532196702130732032106094976460219670213032107653425163215321602121303270)) = box27477_12_gram7_run0 := by decide +kernel

private theorem box27477_12_gram7_run : box27477_12_gram5_right.bind (run row27477Orientation.signs 25 0x5021213032109764926492735073532196702130732032106094976460219670213032107653425163215321602121303270) = box27477_12_gram7_run0 :=
  box27477_12_gram7_run0_eq

private def box27477_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram7_run0 0 0 1 7 (-124776884553894) false).map Grid.toRows)
private def box27477_12_gram7_left : Option (Grid 12) := box27477_12_gram7_leftRows.map Grid.ofRows
private theorem box27477_12_gram7_left_eq : splitChild? row27477Orientation.signs box27477_12_gram7_run0 0 0 1 7 (-124776884553894) false = box27477_12_gram7_left := by decide +kernel

private def box27477_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram7_run0 0 0 1 7 (-124776884553894) true).map Grid.toRows)
private def box27477_12_gram7_right : Option (Grid 12) := box27477_12_gram7_rightRows.map Grid.ofRows
private theorem box27477_12_gram7_right_eq : splitChild? row27477Orientation.signs box27477_12_gram7_run0 0 0 1 7 (-124776884553894) true = box27477_12_gram7_right := by decide +kernel

private def box27477_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram7_left.bind (run row27477Orientation.signs 32 0x916361929162913232616321967076402130762061203210639732976094617497649264769392739073739296727632326140514031632160215021427021306120431032976394609497649264927390737653967242514051534142314031632143506174976450737653967263725471437176217321))).map Grid.toRows)
private def box27477_12_gram8_run0 : Option (Grid 12) := box27477_12_gram8_run0Rows.map Grid.ofRows
private theorem box27477_12_gram8_run0_eq : (box27477_12_gram7_left.bind (run row27477Orientation.signs 32 0x916361929162913232616321967076402130762061203210639732976094617497649264769392739073739296727632326140514031632160215021427021306120431032976394609497649264927390737653967242514051534142314031632143506174976450737653967263725471437176217321)) = box27477_12_gram8_run0 := by decide +kernel

private def box27477_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram8_run0.bind (run row27477Orientation.signs 28 0x9163619291629132326163219670764021307620612032106397329760946174976492647693927390737392967276323261405140316321))).map Grid.toRows)
private def box27477_12_gram8_run32 : Option (Grid 12) := box27477_12_gram8_run32Rows.map Grid.ofRows
private theorem box27477_12_gram8_run32_eq : (box27477_12_gram8_run0.bind (run row27477Orientation.signs 28 0x9163619291629132326163219670764021307620612032106397329760946174976492647693927390737392967276323261405140316321)) = box27477_12_gram8_run32 := by decide +kernel

private theorem box27477_12_gram8_run : box27477_12_gram7_left.bind (run row27477Orientation.signs 60 0x916361929162913232616321967076402130762061203210639732976094617497649264769392739073739296727632326140514031632160215021427021306120431032976394609497649264927390737653967242514051534142314031632143506174976450737653967263725471437176217321) = box27477_12_gram8_run32 :=
  run_from_eq row27477Orientation.signs 32 28 0x916361929162913232616321967076402130762061203210639732976094617497649264769392739073739296727632326140514031632160215021427021306120431032976394609497649264927390737653967242514051534142314031632143506174976450737653967263725471437176217321 box27477_12_gram8_run0_eq (box27477_12_gram8_run32_eq)

def box27477_12_gram8 : Tree 12 := .close 60 0x916361929162913232616321967076402130762061203210639732976094617497649264769392739073739296727632326140514031632160215021427021306120431032976394609497649264927390737653967242514051534142314031632143506174976450737653967263725471437176217321
private theorem box27477_12_gram8_checked : box27477_12_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27477_12_gram8_run (by decide +kernel)

private def box27477_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram7_right.bind (run row27477Orientation.signs 32 0x219661949174976496547693927395639163965373929132326163216120639591756094617497649264927396539053953265214270764095407620609461749764926496537653953242514051534143509540639492645471527142715071))).map Grid.toRows)
private def box27477_12_gram9_run0 : Option (Grid 12) := box27477_12_gram9_run0Rows.map Grid.ofRows
private theorem box27477_12_gram9_run0_eq : (box27477_12_gram7_right.bind (run row27477Orientation.signs 32 0x219661949174976496547693927395639163965373929132326163216120639591756094617497649264927396539053953265214270764095407620609461749764926496537653953242514051534143509540639492645471527142715071)) = box27477_12_gram9_run0 := by decide +kernel

private def box27477_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram9_run0.bind (run row27477Orientation.signs 16 0x2196619491749764965476939273956391639653739291323261632161206395))).map Grid.toRows)
private def box27477_12_gram9_run32 : Option (Grid 12) := box27477_12_gram9_run32Rows.map Grid.ofRows
private theorem box27477_12_gram9_run32_eq : (box27477_12_gram9_run0.bind (run row27477Orientation.signs 16 0x2196619491749764965476939273956391639653739291323261632161206395)) = box27477_12_gram9_run32 := by decide +kernel

private theorem box27477_12_gram9_run : box27477_12_gram7_right.bind (run row27477Orientation.signs 48 0x219661949174976496547693927395639163965373929132326163216120639591756094617497649264927396539053953265214270764095407620609461749764926496537653953242514051534143509540639492645471527142715071) = box27477_12_gram9_run32 :=
  run_from_eq row27477Orientation.signs 32 16 0x219661949174976496547693927395639163965373929132326163216120639591756094617497649264927396539053953265214270764095407620609461749764926496537653953242514051534143509540639492645471527142715071 box27477_12_gram9_run0_eq (box27477_12_gram9_run32_eq)

def box27477_12_gram9 : Tree 12 := .close 48 0x219661949174976496547693927395639163965373929132326163216120639591756094617497649264927396539053953265214270764095407620609461749764926496537653953242514051534143509540639492645471527142715071
private theorem box27477_12_gram9_checked : box27477_12_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27477_12_gram9_run (by decide +kernel)

def box27477_12_gram7 : Tree 12 := .split 25 0x5021213032109764926492735073532196702130732032106094976460219670213032107653425163215321602121303270 1 7 (-124776884553894) box27477_12_gram8 box27477_12_gram9
private theorem box27477_12_gram7_checked : box27477_12_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27477_12_gram7_run box27477_12_gram7_left_eq box27477_12_gram7_right_eq box27477_12_gram8_checked box27477_12_gram9_checked

def box27477_12_gram5 : Tree 12 := .split 5 0x40314350426554714371 0 7 (45983688587636) box27477_12_gram6 box27477_12_gram7
private theorem box27477_12_gram5_checked : box27477_12_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27477_12_gram5_run box27477_12_gram5_left_eq box27477_12_gram5_right_eq box27477_12_gram6_checked box27477_12_gram7_checked

def box27477_12_gram3 : Tree 12 := .split 16 0x3210923153215021213032109264506195412130426560945471967032707130 1 7 (-137019435952567) box27477_12_gram4 box27477_12_gram5
private theorem box27477_12_gram3_checked : box27477_12_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27477_12_gram3_run box27477_12_gram3_left_eq box27477_12_gram3_right_eq box27477_12_gram4_checked box27477_12_gram5_checked

private def box27477_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram2_right.bind (run row27477Orientation.signs 17 0x63944350954092645061425142656094957360725471437195419670547071307310))).map Grid.toRows)
private def box27477_12_gram10_run0 : Option (Grid 12) := box27477_12_gram10_run0Rows.map Grid.ofRows
private theorem box27477_12_gram10_run0_eq : (box27477_12_gram2_right.bind (run row27477Orientation.signs 17 0x63944350954092645061425142656094957360725471437195419670547071307310)) = box27477_12_gram10_run0 := by decide +kernel

private theorem box27477_12_gram10_run : box27477_12_gram2_right.bind (run row27477Orientation.signs 17 0x63944350954092645061425142656094957360725471437195419670547071307310) = box27477_12_gram10_run0 :=
  box27477_12_gram10_run0_eq

private def box27477_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram10_run0 0 0 0 7 (84774742793994) false).map Grid.toRows)
private def box27477_12_gram10_left : Option (Grid 12) := box27477_12_gram10_leftRows.map Grid.ofRows
private theorem box27477_12_gram10_left_eq : splitChild? row27477Orientation.signs box27477_12_gram10_run0 0 0 0 7 (84774742793994) false = box27477_12_gram10_left := by decide +kernel

private def box27477_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram10_run0 0 0 0 7 (84774742793994) true).map Grid.toRows)
private def box27477_12_gram10_right : Option (Grid 12) := box27477_12_gram10_rightRows.map Grid.ofRows
private theorem box27477_12_gram10_right_eq : splitChild? row27477Orientation.signs box27477_12_gram10_run0 0 0 0 7 (84774742793994) true = box27477_12_gram10_right := by decide +kernel

private def box27477_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram10_left.bind (run row27477Orientation.signs 26 0x70969073769260727690967092709764926490736072425196707640762060949764907396709764547196704270713076207310))).map Grid.toRows)
private def box27477_12_gram11_run0 : Option (Grid 12) := box27477_12_gram11_run0Rows.map Grid.ofRows
private theorem box27477_12_gram11_run0_eq : (box27477_12_gram10_left.bind (run row27477Orientation.signs 26 0x70969073769260727690967092709764926490736072425196707640762060949764907396709764547196704270713076207310)) = box27477_12_gram11_run0 := by decide +kernel

private theorem box27477_12_gram11_run : box27477_12_gram10_left.bind (run row27477Orientation.signs 26 0x70969073769260727690967092709764926490736072425196707640762060949764907396709764547196704270713076207310) = box27477_12_gram11_run0 :=
  box27477_12_gram11_run0_eq

def box27477_12_gram11 : Tree 12 := .close 26 0x70969073769260727690967092709764926490736072425196707640762060949764907396709764547196704270713076207310
private theorem box27477_12_gram11_checked : box27477_12_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27477_12_gram11_run (by decide +kernel)

private def box27477_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram10_right.bind (run row27477Orientation.signs 10 0x9463965363729532537143713270764071307310))).map Grid.toRows)
private def box27477_12_gram12_run0 : Option (Grid 12) := box27477_12_gram12_run0Rows.map Grid.ofRows
private theorem box27477_12_gram12_run0_eq : (box27477_12_gram10_right.bind (run row27477Orientation.signs 10 0x9463965363729532537143713270764071307310)) = box27477_12_gram12_run0 := by decide +kernel

private theorem box27477_12_gram12_run : box27477_12_gram10_right.bind (run row27477Orientation.signs 10 0x9463965363729532537143713270764071307310) = box27477_12_gram12_run0 :=
  box27477_12_gram12_run0_eq

def box27477_12_gram12 : Tree 12 := .close 10 0x9463965363729532537143713270764071307310
private theorem box27477_12_gram12_checked : box27477_12_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_12_gram12_run (by decide +kernel)

def box27477_12_gram10 : Tree 12 := .split 17 0x63944350954092645061425142656094957360725471437195419670547071307310 0 7 (84774742793994) box27477_12_gram11 box27477_12_gram12
private theorem box27477_12_gram10_checked : box27477_12_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_12_gram10_run box27477_12_gram10_left_eq box27477_12_gram10_right_eq box27477_12_gram11_checked box27477_12_gram12_checked

def box27477_12_gram2 : Tree 12 := .split 3 0x917376217321 0 7 (65379215690815) box27477_12_gram3 box27477_12_gram10
private theorem box27477_12_gram2_checked : box27477_12_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_12_gram2_run box27477_12_gram2_left_eq box27477_12_gram2_right_eq box27477_12_gram3_checked box27477_12_gram10_checked

private def box27477_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram1_right.bind (run row27477Orientation.signs 32 0x617492647164615254615261765142519231426521656174926461525471546152617651425195419631652163216174716461525261765121656174615252617651617461525471546152617651617461525261765163946174765143503210216560946174615296715461526176519174617471647651))).map Grid.toRows)
private def box27477_12_gram13_run0 : Option (Grid 12) := box27477_12_gram13_run0Rows.map Grid.ofRows
private theorem box27477_12_gram13_run0_eq : (box27477_12_gram1_right.bind (run row27477Orientation.signs 32 0x617492647164615254615261765142519231426521656174926461525471546152617651425195419631652163216174716461525261765121656174615252617651617461525471546152617651617461525261765163946174765143503210216560946174615296715461526176519174617471647651)) = box27477_12_gram13_run0 := by decide +kernel

private def box27477_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram13_run0.bind (run row27477Orientation.signs 28 0x6174926471646152546152617651425192314265216561749264615254715461526176514251954196316521632161747164615252617651))).map Grid.toRows)
private def box27477_12_gram13_run32 : Option (Grid 12) := box27477_12_gram13_run32Rows.map Grid.ofRows
private theorem box27477_12_gram13_run32_eq : (box27477_12_gram13_run0.bind (run row27477Orientation.signs 28 0x6174926471646152546152617651425192314265216561749264615254715461526176514251954196316521632161747164615252617651)) = box27477_12_gram13_run32 := by decide +kernel

private theorem box27477_12_gram13_run : box27477_12_gram1_right.bind (run row27477Orientation.signs 60 0x617492647164615254615261765142519231426521656174926461525471546152617651425195419631652163216174716461525261765121656174615252617651617461525471546152617651617461525261765163946174765143503210216560946174615296715461526176519174617471647651) = box27477_12_gram13_run32 :=
  run_from_eq row27477Orientation.signs 32 28 0x617492647164615254615261765142519231426521656174926461525471546152617651425195419631652163216174716461525261765121656174615252617651617461525471546152617651617461525261765163946174765143503210216560946174615296715461526176519174617471647651 box27477_12_gram13_run0_eq (box27477_12_gram13_run32_eq)

private def box27477_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram13_run32 0 0 0 7 (67059817720830) false).map Grid.toRows)
private def box27477_12_gram13_left : Option (Grid 12) := box27477_12_gram13_leftRows.map Grid.ofRows
private theorem box27477_12_gram13_left_eq : splitChild? row27477Orientation.signs box27477_12_gram13_run32 0 0 0 7 (67059817720830) false = box27477_12_gram13_left := by decide +kernel

private def box27477_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram13_run32 0 0 0 7 (67059817720830) true).map Grid.toRows)
private def box27477_12_gram13_right : Option (Grid 12) := box27477_12_gram13_rightRows.map Grid.ofRows
private theorem box27477_12_gram13_right_eq : splitChild? row27477Orientation.signs box27477_12_gram13_run32 0 0 0 7 (67059817720830) true = box27477_12_gram13_right := by decide +kernel

private def box27477_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram13_left.bind (run row27477Orientation.signs 32 0x42659764547140519631327071302130732073103210639570625471506176419541632153216021502132709170713021307320731032106094706240516021327054715061713021307320731032106094706240516021327021307310321070626152547154615261506176516021327071302130732073103210609461747651405150616094617470626152547152617651405160219670327071302130731070625471506165216021327095407130732073103210))).map Grid.toRows)
private def box27477_12_gram14_run0 : Option (Grid 12) := box27477_12_gram14_run0Rows.map Grid.ofRows
private theorem box27477_12_gram14_run0_eq : (box27477_12_gram13_left.bind (run row27477Orientation.signs 32 0x42659764547140519631327071302130732073103210639570625471506176419541632153216021502132709170713021307320731032106094706240516021327054715061713021307320731032106094706240516021327021307310321070626152547154615261506176516021327071302130732073103210609461747651405150616094617470626152547152617651405160219670327071302130731070625471506165216021327095407130732073103210)) = box27477_12_gram14_run0 := by decide +kernel

private def box27477_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram14_run0.bind (run row27477Orientation.signs 32 0x426597645471405196313270713021307320731032106395706254715061764195416321532160215021327091707130213073207310321060947062405160213270547150617130213073207310321060947062405160213270213073103210706261525471546152615061765160213270713021307320))).map Grid.toRows)
private def box27477_12_gram14_run32 : Option (Grid 12) := box27477_12_gram14_run32Rows.map Grid.ofRows
private theorem box27477_12_gram14_run32_eq : (box27477_12_gram14_run0.bind (run row27477Orientation.signs 32 0x426597645471405196313270713021307320731032106395706254715061764195416321532160215021327091707130213073207310321060947062405160213270547150617130213073207310321060947062405160213270213073103210706261525471546152615061765160213270713021307320)) = box27477_12_gram14_run32 := by decide +kernel

private def box27477_12_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram14_run32.bind (run row27477Orientation.signs 28 0x4265976454714051963132707130213073207310321063957062547150617641954163215321602150213270917071302130732073103210))).map Grid.toRows)
private def box27477_12_gram14_run64 : Option (Grid 12) := box27477_12_gram14_run64Rows.map Grid.ofRows
private theorem box27477_12_gram14_run64_eq : (box27477_12_gram14_run32.bind (run row27477Orientation.signs 28 0x4265976454714051963132707130213073207310321063957062547150617641954163215321602150213270917071302130732073103210)) = box27477_12_gram14_run64 := by decide +kernel

private theorem box27477_12_gram14_run : box27477_12_gram13_left.bind (run row27477Orientation.signs 92 0x42659764547140519631327071302130732073103210639570625471506176419541632153216021502132709170713021307320731032106094706240516021327054715061713021307320731032106094706240516021327021307310321070626152547154615261506176516021327071302130732073103210609461747651405150616094617470626152547152617651405160219670327071302130731070625471506165216021327095407130732073103210) = box27477_12_gram14_run64 :=
  run_from_eq row27477Orientation.signs 32 60 0x42659764547140519631327071302130732073103210639570625471506176419541632153216021502132709170713021307320731032106094706240516021327054715061713021307320731032106094706240516021327021307310321070626152547154615261506176516021327071302130732073103210609461747651405150616094617470626152547152617651405160219670327071302130731070625471506165216021327095407130732073103210 box27477_12_gram14_run0_eq (run_from_eq row27477Orientation.signs 32 28 0x426597645471405196313270713021307320731032106395706254715061764195416321532160215021327091707130213073207310321060947062405160213270547150617130213073207310321060947062405160213270213073103210706261525471546152615061765160213270713021307320 box27477_12_gram14_run32_eq (box27477_12_gram14_run64_eq))

private def box27477_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram14_run64 0 0 0 7 (48834511709011) false).map Grid.toRows)
private def box27477_12_gram14_left : Option (Grid 12) := box27477_12_gram14_leftRows.map Grid.ofRows
private theorem box27477_12_gram14_left_eq : splitChild? row27477Orientation.signs box27477_12_gram14_run64 0 0 0 7 (48834511709011) false = box27477_12_gram14_left := by decide +kernel

private def box27477_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_12_gram14_run64 0 0 0 7 (48834511709011) true).map Grid.toRows)
private def box27477_12_gram14_right : Option (Grid 12) := box27477_12_gram14_rightRows.map Grid.ofRows
private theorem box27477_12_gram14_right_eq : splitChild? row27477Orientation.signs box27477_12_gram14_run64 0 0 0 7 (48834511709011) true = box27477_12_gram14_right := by decide +kernel

private def box27477_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram14_left.bind (run row27477Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27477_12_gram15_run0 : Option (Grid 12) := box27477_12_gram15_run0Rows.map Grid.ofRows
private theorem box27477_12_gram15_run0_eq : (box27477_12_gram14_left.bind (run row27477Orientation.signs 2 0x73207310)) = box27477_12_gram15_run0 := by decide +kernel

private theorem box27477_12_gram15_run : box27477_12_gram14_left.bind (run row27477Orientation.signs 2 0x73207310) = box27477_12_gram15_run0 :=
  box27477_12_gram15_run0_eq

def box27477_12_gram15 : Tree 12 := .close 2 0x73207310
private theorem box27477_12_gram15_checked : box27477_12_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27477_12_gram15_run (by decide +kernel)

private def box27477_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram14_right.bind (run row27477Orientation.signs 32 0x62316321213061203210639532952165609461749264906465939053953240519541762165216321602150214270213053103210639542659264916454715071407195416521532150219670957042703270917071302130732073103210))).map Grid.toRows)
private def box27477_12_gram16_run0 : Option (Grid 12) := box27477_12_gram16_run0Rows.map Grid.ofRows
private theorem box27477_12_gram16_run0_eq : (box27477_12_gram14_right.bind (run row27477Orientation.signs 32 0x62316321213061203210639532952165609461749264906465939053953240519541762165216321602150214270213053103210639542659264916454715071407195416521532150219670957042703270917071302130732073103210)) = box27477_12_gram16_run0 := by decide +kernel

private def box27477_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram16_run0.bind (run row27477Orientation.signs 15 0x623163212130612032106395329521656094617492649064659390539532))).map Grid.toRows)
private def box27477_12_gram16_run32 : Option (Grid 12) := box27477_12_gram16_run32Rows.map Grid.ofRows
private theorem box27477_12_gram16_run32_eq : (box27477_12_gram16_run0.bind (run row27477Orientation.signs 15 0x623163212130612032106395329521656094617492649064659390539532)) = box27477_12_gram16_run32 := by decide +kernel

private theorem box27477_12_gram16_run : box27477_12_gram14_right.bind (run row27477Orientation.signs 47 0x62316321213061203210639532952165609461749264906465939053953240519541762165216321602150214270213053103210639542659264916454715071407195416521532150219670957042703270917071302130732073103210) = box27477_12_gram16_run32 :=
  run_from_eq row27477Orientation.signs 32 15 0x62316321213061203210639532952165609461749264906465939053953240519541762165216321602150214270213053103210639542659264916454715071407195416521532150219670957042703270917071302130732073103210 box27477_12_gram16_run0_eq (box27477_12_gram16_run32_eq)

def box27477_12_gram16 : Tree 12 := .close 47 0x62316321213061203210639532952165609461749264906465939053953240519541762165216321602150214270213053103210639542659264916454715071407195416521532150219670957042703270917071302130732073103210
private theorem box27477_12_gram16_checked : box27477_12_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27477_12_gram16_run (by decide +kernel)

def box27477_12_gram14 : Tree 12 := .split 92 0x42659764547140519631327071302130732073103210639570625471506176419541632153216021502132709170713021307320731032106094706240516021327054715061713021307320731032106094706240516021327021307310321070626152547154615261506176516021327071302130732073103210609461747651405150616094617470626152547152617651405160219670327071302130731070625471506165216021327095407130732073103210 0 7 (48834511709011) box27477_12_gram15 box27477_12_gram16
private theorem box27477_12_gram14_checked : box27477_12_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27477_12_gram14_run box27477_12_gram14_left_eq box27477_12_gram14_right_eq box27477_12_gram15_checked box27477_12_gram16_checked

private def box27477_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram13_right.bind (run row27477Orientation.signs 32 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210639542657165216560946174926490726152547154615261506176514251405195417640954042657165216560946174926491649072615254715461526150617651425140516521764091304265716521656094917461749764926490726152547154615261506176514251405165215021967092707640426571652165609461749764926490726152547154615261506176514251652196709270764042657165216560946174926490726072615254715461526176514251652192707640))).map Grid.toRows)
private def box27477_12_gram17_run0 : Option (Grid 12) := box27477_12_gram17_run0Rows.map Grid.ofRows
private theorem box27477_12_gram17_run0_eq : (box27477_12_gram13_right.bind (run row27477Orientation.signs 32 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210639542657165216560946174926490726152547154615261506176514251405195417640954042657165216560946174926491649072615254715461526150617651425140516521764091304265716521656094917461749764926490726152547154615261506176514251405165215021967092707640426571652165609461749764926490726152547154615261506176514251652196709270764042657165216560946174926490726072615254715461526176514251652192707640)) = box27477_12_gram17_run0 := by decide +kernel

private def box27477_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram17_run0.bind (run row27477Orientation.signs 32 0x97627690927097607620709690766094976496729072607270624051769096709270762060949764926496729072607270625471506142514051769092704265716560949764926490726072706254715461506140519631635076406395426571656094926491649072607261525471506142514051954153215021764095404265716521656094617492649164907254715461526132615061765142514051764032106395426571652165609461749264907261525471546152615061765142514051954176409540426571652165609461749264916490726152547154615261506176514251405165217640913042657165216560949174617497649264907261525471546152615061765142514051652150219670927076404265716521656094))).map Grid.toRows)
private def box27477_12_gram17_run32 : Option (Grid 12) := box27477_12_gram17_run32Rows.map Grid.ofRows
private theorem box27477_12_gram17_run32_eq : (box27477_12_gram17_run0.bind (run row27477Orientation.signs 32 0x97627690927097607620709690766094976496729072607270624051769096709270762060949764926496729072607270625471506142514051769092704265716560949764926490726072706254715461506140519631635076406395426571656094926491649072607261525471506142514051954153215021764095404265716521656094617492649164907254715461526132615061765142514051764032106395426571652165609461749264907261525471546152615061765142514051954176409540426571652165609461749264916490726152547154615261506176514251405165217640913042657165216560949174617497649264907261525471546152615061765142514051652150219670927076404265716521656094)) = box27477_12_gram17_run32 := by decide +kernel

private def box27477_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram17_run32.bind (run row27477Orientation.signs 32 0x976276909270976076207096907660949764967290726072706240517690967092707620609497649264967290726072706254715061425140517690927042657165609497649264907260727062547154615061405196316350764063954265716560949264916490726072615254715061425140519541532150217640954042657165216560946174926491649072547154615261326150617651425140517640321063954265716521656094617492649072615254715461526150617651425140519541764095404265716521656094617492649164907261525471546152615061))).map Grid.toRows)
private def box27477_12_gram17_run64 : Option (Grid 12) := box27477_12_gram17_run64Rows.map Grid.ofRows
private theorem box27477_12_gram17_run64_eq : (box27477_12_gram17_run32.bind (run row27477Orientation.signs 32 0x976276909270976076207096907660949764967290726072706240517690967092707620609497649264967290726072706254715061425140517690927042657165609497649264907260727062547154615061405196316350764063954265716560949264916490726072615254715061425140519541532150217640954042657165216560946174926491649072547154615261326150617651425140517640321063954265716521656094617492649072615254715461526150617651425140519541764095404265716521656094617492649164907261525471546152615061)) = box27477_12_gram17_run64 := by decide +kernel

private def box27477_12_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram17_run64.bind (run row27477Orientation.signs 32 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210))).map Grid.toRows)
private def box27477_12_gram17_run96 : Option (Grid 12) := box27477_12_gram17_run96Rows.map Grid.ofRows
private theorem box27477_12_gram17_run96_eq : (box27477_12_gram17_run64.bind (run row27477Orientation.signs 32 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210)) = box27477_12_gram17_run96 := by decide +kernel

private def box27477_12_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram17_run96.bind (run row27477Orientation.signs 32 0x97627690927097607620709690766094976496729072607270624051769096709270762060949764926496729072607270625471506142514051769092704265716560949764926490726072706254715461506140519631635076406395426571656094))).map Grid.toRows)
private def box27477_12_gram17_run128 : Option (Grid 12) := box27477_12_gram17_run128Rows.map Grid.ofRows
private theorem box27477_12_gram17_run128_eq : (box27477_12_gram17_run96.bind (run row27477Orientation.signs 32 0x97627690927097607620709690766094976496729072607270624051769096709270762060949764926496729072607270625471506142514051769092704265716560949764926490726072706254715461506140519631635076406395426571656094)) = box27477_12_gram17_run128 := by decide +kernel

private def box27477_12_gram17_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram17_run128.bind (run row27477Orientation.signs 18 0x976276909270976076207096907660949764967290726072706240517690967092707620))).map Grid.toRows)
private def box27477_12_gram17_run160 : Option (Grid 12) := box27477_12_gram17_run160Rows.map Grid.ofRows
private theorem box27477_12_gram17_run160_eq : (box27477_12_gram17_run128.bind (run row27477Orientation.signs 18 0x976276909270976076207096907660949764967290726072706240517690967092707620)) = box27477_12_gram17_run160 := by decide +kernel

private theorem box27477_12_gram17_run : box27477_12_gram13_right.bind (run row27477Orientation.signs 178 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210639542657165216560946174926490726152547154615261506176514251405195417640954042657165216560946174926491649072615254715461526150617651425140516521764091304265716521656094917461749764926490726152547154615261506176514251405165215021967092707640426571652165609461749764926490726152547154615261506176514251652196709270764042657165216560946174926490726072615254715461526176514251652192707640) = box27477_12_gram17_run160 :=
  run_from_eq row27477Orientation.signs 32 146 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210639542657165216560946174926490726152547154615261506176514251405195417640954042657165216560946174926491649072615254715461526150617651425140516521764091304265716521656094917461749764926490726152547154615261506176514251405165215021967092707640426571652165609461749764926490726152547154615261506176514251652196709270764042657165216560946174926490726072615254715461526176514251652192707640 box27477_12_gram17_run0_eq (run_from_eq row27477Orientation.signs 32 114 0x97627690927097607620709690766094976496729072607270624051769096709270762060949764926496729072607270625471506142514051769092704265716560949764926490726072706254715461506140519631635076406395426571656094926491649072607261525471506142514051954153215021764095404265716521656094617492649164907254715461526132615061765142514051764032106395426571652165609461749264907261525471546152615061765142514051954176409540426571652165609461749264916490726152547154615261506176514251405165217640913042657165216560949174617497649264907261525471546152615061765142514051652150219670927076404265716521656094 box27477_12_gram17_run32_eq (run_from_eq row27477Orientation.signs 32 82 0x976276909270976076207096907660949764967290726072706240517690967092707620609497649264967290726072706254715061425140517690927042657165609497649264907260727062547154615061405196316350764063954265716560949264916490726072615254715061425140519541532150217640954042657165216560946174926491649072547154615261326150617651425140517640321063954265716521656094617492649072615254715461526150617651425140519541764095404265716521656094617492649164907261525471546152615061 box27477_12_gram17_run64_eq (run_from_eq row27477Orientation.signs 32 50 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210 box27477_12_gram17_run96_eq (run_from_eq row27477Orientation.signs 32 18 0x97627690927097607620709690766094976496729072607270624051769096709270762060949764926496729072607270625471506142514051769092704265716560949764926490726072706254715461506140519631635076406395426571656094 box27477_12_gram17_run128_eq (box27477_12_gram17_run160_eq)))))

def box27477_12_gram17 : Tree 12 := .close 178 0x9762769092709760762070969076609497649672907260727062405176909670927076206094976492649672907260727062547150614251405176909270426571656094976492649072607270625471546150614051963163507640639542657165609492649164907260726152547150614251405195415321502176409540426571652165609461749264916490725471546152613261506176514251405176403210639542657165216560946174926490726152547154615261506176514251405195417640954042657165216560946174926491649072615254715461526150617651425140516521764091304265716521656094917461749764926490726152547154615261506176514251405165215021967092707640426571652165609461749764926490726152547154615261506176514251652196709270764042657165216560946174926490726072615254715461526176514251652192707640
private theorem box27477_12_gram17_checked : box27477_12_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27477_12_gram17_run (by decide +kernel)

def box27477_12_gram13 : Tree 12 := .split 60 0x617492647164615254615261765142519231426521656174926461525471546152617651425195419631652163216174716461525261765121656174615252617651617461525471546152617651617461525261765163946174765143503210216560946174615296715461526176519174617471647651 0 7 (67059817720830) box27477_12_gram14 box27477_12_gram17
private theorem box27477_12_gram13_checked : box27477_12_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27477_12_gram13_run box27477_12_gram13_left_eq box27477_12_gram13_right_eq box27477_12_gram14_checked box27477_12_gram17_checked

def box27477_12_gram1 : Tree 12 := .split 0 0x0 1 7 (-112534333155220) box27477_12_gram2 box27477_12_gram13
private theorem box27477_12_gram1_checked : box27477_12_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_12_gram1_run box27477_12_gram1_left_eq box27477_12_gram1_right_eq box27477_12_gram2_checked box27477_12_gram13_checked

private def box27477_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_12_gram0_right.bind (run row27477Orientation.signs 7 0x9064607276909670607270627640))).map Grid.toRows)
private def box27477_12_gram18_run0 : Option (Grid 12) := box27477_12_gram18_run0Rows.map Grid.ofRows
private theorem box27477_12_gram18_run0_eq : (box27477_12_gram0_right.bind (run row27477Orientation.signs 7 0x9064607276909670607270627640)) = box27477_12_gram18_run0 := by decide +kernel

private theorem box27477_12_gram18_run : box27477_12_gram0_right.bind (run row27477Orientation.signs 7 0x9064607276909670607270627640) = box27477_12_gram18_run0 :=
  box27477_12_gram18_run0_eq

def box27477_12_gram18 : Tree 12 := .close 7 0x9064607276909670607270627640
private theorem box27477_12_gram18_checked : box27477_12_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box27477_12_gram18_run (by decide +kernel)

def box27477_12_gram0 : Tree 12 := .split 11 0x76536052635065216021502132102165635165212150 0 7 (104170269897173) box27477_12_gram1 box27477_12_gram18
private theorem box27477_12_gram0_checked : box27477_12_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_12_start = true :=
  Tree.checkToFrom_split_eq box27477_12_gram0_run box27477_12_gram0_left_eq box27477_12_gram0_right_eq box27477_12_gram1_checked box27477_12_gram18_checked

def box27477_12 : CoherenceTree 12 := .box box27477_12_gram0

theorem box27477_12_checked : box27477_12.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27477_12_gram0)
    box27477_12_start_eq box27477_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
