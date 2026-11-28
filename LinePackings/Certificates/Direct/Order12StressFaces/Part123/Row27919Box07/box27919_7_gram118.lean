module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box07.Bounds

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram92_right.bind (run row27919Orientation.signs 19 0x321021303210987121303210b095917597839173504350212130321098759783975343713271))).map Grid.toRows)
private def box27919_7_gram118_run0 : Option (Grid 12) := box27919_7_gram118_run0Rows.map Grid.ofRows
private theorem box27919_7_gram118_run0_eq : (box27919_7_gram92_right.bind (run row27919Orientation.signs 19 0x321021303210987121303210b095917597839173504350212130321098759783975343713271)) = box27919_7_gram118_run0 := by decide +kernel

private theorem box27919_7_gram118_run : box27919_7_gram92_right.bind (run row27919Orientation.signs 19 0x321021303210987121303210b095917597839173504350212130321098759783975343713271) = box27919_7_gram118_run0 :=
  box27919_7_gram118_run0_eq

private def box27919_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram118_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27919_7_gram118_left : Option (Grid 12) := box27919_7_gram118_leftRows.map Grid.ofRows
private theorem box27919_7_gram118_left_eq : splitChild? row27919Orientation.signs box27919_7_gram118_run0 0 0 1 7 (-79145591760654) false = box27919_7_gram118_left := by decide +kernel

private def box27919_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram118_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27919_7_gram118_right : Option (Grid 12) := box27919_7_gram118_rightRows.map Grid.ofRows
private theorem box27919_7_gram118_right_eq : splitChild? row27919Orientation.signs box27919_7_gram118_run0 0 0 1 7 (-79145591760654) true = box27919_7_gram118_right := by decide +kernel

private def box27919_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram118_left.bind (run row27919Orientation.signs 11 0x52715321435021303210502121309175547182713271))).map Grid.toRows)
private def box27919_7_gram119_run0 : Option (Grid 12) := box27919_7_gram119_run0Rows.map Grid.ofRows
private theorem box27919_7_gram119_run0_eq : (box27919_7_gram118_left.bind (run row27919Orientation.signs 11 0x52715321435021303210502121309175547182713271)) = box27919_7_gram119_run0 := by decide +kernel

private theorem box27919_7_gram119_run : box27919_7_gram118_left.bind (run row27919Orientation.signs 11 0x52715321435021303210502121309175547182713271) = box27919_7_gram119_run0 :=
  box27919_7_gram119_run0_eq

private def box27919_7_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram119_run0 0 0 3 7 (102345187875803) false).map Grid.toRows)
private def box27919_7_gram119_left : Option (Grid 12) := box27919_7_gram119_leftRows.map Grid.ofRows
private theorem box27919_7_gram119_left_eq : splitChild? row27919Orientation.signs box27919_7_gram119_run0 0 0 3 7 (102345187875803) false = box27919_7_gram119_left := by decide +kernel

private def box27919_7_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram119_run0 0 0 3 7 (102345187875803) true).map Grid.toRows)
private def box27919_7_gram119_right : Option (Grid 12) := box27919_7_gram119_rightRows.map Grid.ofRows
private theorem box27919_7_gram119_right_eq : splitChild? row27919Orientation.signs box27919_7_gram119_run0 0 0 3 7 (102345187875803) true = box27919_7_gram119_right := by decide +kernel

private def box27919_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram119_left.bind (run row27919Orientation.signs 22 0xb397b175b753b781b397b175b753b781b397b175b753b397b7534031b7859783987385738273817353714371))).map Grid.toRows)
private def box27919_7_gram120_run0 : Option (Grid 12) := box27919_7_gram120_run0Rows.map Grid.ofRows
private theorem box27919_7_gram120_run0_eq : (box27919_7_gram119_left.bind (run row27919Orientation.signs 22 0xb397b175b753b781b397b175b753b781b397b175b753b397b7534031b7859783987385738273817353714371)) = box27919_7_gram120_run0 := by decide +kernel

private theorem box27919_7_gram120_run : box27919_7_gram119_left.bind (run row27919Orientation.signs 22 0xb397b175b753b781b397b175b753b781b397b175b753b397b7534031b7859783987385738273817353714371) = box27919_7_gram120_run0 :=
  box27919_7_gram120_run0_eq

private def box27919_7_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram120_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27919_7_gram120_left : Option (Grid 12) := box27919_7_gram120_leftRows.map Grid.ofRows
private theorem box27919_7_gram120_left_eq : splitChild? row27919Orientation.signs box27919_7_gram120_run0 0 0 1 7 (-84945490789442) false = box27919_7_gram120_left := by decide +kernel

private def box27919_7_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram120_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27919_7_gram120_right : Option (Grid 12) := box27919_7_gram120_rightRows.map Grid.ofRows
private theorem box27919_7_gram120_right_eq : splitChild? row27919Orientation.signs box27919_7_gram120_run0 0 0 1 7 (-84945490789442) true = box27919_7_gram120_right := by decide +kernel

private def box27919_7_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram120_left.bind (run row27919Orientation.signs 24 0x21b6b1756173b7536182b28121306320b39761b5b785b1756084827381738073b7536582857184718271527132717031))).map Grid.toRows)
private def box27919_7_gram121_run0 : Option (Grid 12) := box27919_7_gram121_run0Rows.map Grid.ofRows
private theorem box27919_7_gram121_run0_eq : (box27919_7_gram120_left.bind (run row27919Orientation.signs 24 0x21b6b1756173b7536182b28121306320b39761b5b785b1756084827381738073b7536582857184718271527132717031)) = box27919_7_gram121_run0 := by decide +kernel

private theorem box27919_7_gram121_run : box27919_7_gram120_left.bind (run row27919Orientation.signs 24 0x21b6b1756173b7536182b28121306320b39761b5b785b1756084827381738073b7536582857184718271527132717031) = box27919_7_gram121_run0 :=
  box27919_7_gram121_run0_eq

def box27919_7_gram121 : Tree 12 := .close 24 0x21b6b1756173b7536182b28121306320b39761b5b785b1756084827381738073b7536582857184718271527132717031
private theorem box27919_7_gram121_checked : box27919_7_gram121.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram120_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram121_run (by decide +kernel)

private def box27919_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram120_right.bind (run row27919Orientation.signs 29 0x20868673638260828062763260816371632060b5b084658261826152857184714031b47581738073b75350436582b78185715471437152717031))).map Grid.toRows)
private def box27919_7_gram122_run0 : Option (Grid 12) := box27919_7_gram122_run0Rows.map Grid.ofRows
private theorem box27919_7_gram122_run0_eq : (box27919_7_gram120_right.bind (run row27919Orientation.signs 29 0x20868673638260828062763260816371632060b5b084658261826152857184714031b47581738073b75350436582b78185715471437152717031)) = box27919_7_gram122_run0 := by decide +kernel

private theorem box27919_7_gram122_run : box27919_7_gram120_right.bind (run row27919Orientation.signs 29 0x20868673638260828062763260816371632060b5b084658261826152857184714031b47581738073b75350436582b78185715471437152717031) = box27919_7_gram122_run0 :=
  box27919_7_gram122_run0_eq

def box27919_7_gram122 : Tree 12 := .close 29 0x20868673638260828062763260816371632060b5b084658261826152857184714031b47581738073b75350436582b78185715471437152717031
private theorem box27919_7_gram122_checked : box27919_7_gram122.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram120_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram122_run (by decide +kernel)

def box27919_7_gram120 : Tree 12 := .split 22 0xb397b175b753b781b397b175b753b781b397b175b753b397b7534031b7859783987385738273817353714371 1 7 (-84945490789442) box27919_7_gram121 box27919_7_gram122
private theorem box27919_7_gram120_checked : box27919_7_gram120.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram119_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram120_run box27919_7_gram120_left_eq box27919_7_gram120_right_eq box27919_7_gram121_checked box27919_7_gram122_checked

private def box27919_7_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram119_right.bind (run row27919Orientation.signs 32 0x60b5b084b453658260828032857184715271405153215021435021303210b398b397b097b4758193978398738273917321738073b753975350437032437132717031))).map Grid.toRows)
private def box27919_7_gram123_run0 : Option (Grid 12) := box27919_7_gram123_run0Rows.map Grid.ofRows
private theorem box27919_7_gram123_run0_eq : (box27919_7_gram119_right.bind (run row27919Orientation.signs 32 0x60b5b084b453658260828032857184715271405153215021435021303210b398b397b097b4758193978398738273917321738073b753975350437032437132717031)) = box27919_7_gram123_run0 := by decide +kernel

private def box27919_7_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram123_run0.bind (run row27919Orientation.signs 1 0x60b5))).map Grid.toRows)
private def box27919_7_gram123_run32 : Option (Grid 12) := box27919_7_gram123_run32Rows.map Grid.ofRows
private theorem box27919_7_gram123_run32_eq : (box27919_7_gram123_run0.bind (run row27919Orientation.signs 1 0x60b5)) = box27919_7_gram123_run32 := by decide +kernel

private theorem box27919_7_gram123_run : box27919_7_gram119_right.bind (run row27919Orientation.signs 33 0x60b5b084b453658260828032857184715271405153215021435021303210b398b397b097b4758193978398738273917321738073b753975350437032437132717031) = box27919_7_gram123_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x60b5b084b453658260828032857184715271405153215021435021303210b398b397b097b4758193978398738273917321738073b753975350437032437132717031 box27919_7_gram123_run0_eq (box27919_7_gram123_run32_eq)

def box27919_7_gram123 : Tree 12 := .close 33 0x60b5b084b453658260828032857184715271405153215021435021303210b398b397b097b4758193978398738273917321738073b753975350437032437132717031
private theorem box27919_7_gram123_checked : box27919_7_gram123.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram119_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram123_run (by decide +kernel)

def box27919_7_gram119 : Tree 12 := .split 11 0x52715321435021303210502121309175547182713271 3 7 (102345187875803) box27919_7_gram120 box27919_7_gram123
private theorem box27919_7_gram119_checked : box27919_7_gram119.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram118_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram119_run box27919_7_gram119_left_eq box27919_7_gram119_right_eq box27919_7_gram120_checked box27919_7_gram123_checked

private def box27919_7_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram118_right.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_7_gram124_run0 : Option (Grid 12) := box27919_7_gram124_run0Rows.map Grid.ofRows
private theorem box27919_7_gram124_run0_eq : (box27919_7_gram118_right.bind (run row27919Orientation.signs 1 0x4350)) = box27919_7_gram124_run0 := by decide +kernel

private theorem box27919_7_gram124_run : box27919_7_gram118_right.bind (run row27919Orientation.signs 1 0x4350) = box27919_7_gram124_run0 :=
  box27919_7_gram124_run0_eq

private def box27919_7_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram124_run0 0 0 3 7 (102345187875803) false).map Grid.toRows)
private def box27919_7_gram124_left : Option (Grid 12) := box27919_7_gram124_leftRows.map Grid.ofRows
private theorem box27919_7_gram124_left_eq : splitChild? row27919Orientation.signs box27919_7_gram124_run0 0 0 3 7 (102345187875803) false = box27919_7_gram124_left := by decide +kernel

private def box27919_7_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram124_run0 0 0 3 7 (102345187875803) true).map Grid.toRows)
private def box27919_7_gram124_right : Option (Grid 12) := box27919_7_gram124_rightRows.map Grid.ofRows
private theorem box27919_7_gram124_right_eq : splitChild? row27919Orientation.signs box27919_7_gram124_run0 0 0 3 7 (102345187875803) true = box27919_7_gram124_right := by decide +kernel

private def box27919_7_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram124_left.bind (run row27919Orientation.signs 12 0x8273b753b397b753b7859783987385738173807353717031))).map Grid.toRows)
private def box27919_7_gram125_run0 : Option (Grid 12) := box27919_7_gram125_run0Rows.map Grid.ofRows
private theorem box27919_7_gram125_run0_eq : (box27919_7_gram124_left.bind (run row27919Orientation.signs 12 0x8273b753b397b753b7859783987385738173807353717031)) = box27919_7_gram125_run0 := by decide +kernel

private theorem box27919_7_gram125_run : box27919_7_gram124_left.bind (run row27919Orientation.signs 12 0x8273b753b397b753b7859783987385738173807353717031) = box27919_7_gram125_run0 :=
  box27919_7_gram125_run0_eq

private def box27919_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram125_run0 0 0 1 7 (-73345692731867) false).map Grid.toRows)
private def box27919_7_gram125_left : Option (Grid 12) := box27919_7_gram125_leftRows.map Grid.ofRows
private theorem box27919_7_gram125_left_eq : splitChild? row27919Orientation.signs box27919_7_gram125_run0 0 0 1 7 (-73345692731867) false = box27919_7_gram125_left := by decide +kernel

private def box27919_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram125_run0 0 0 1 7 (-73345692731867) true).map Grid.toRows)
private def box27919_7_gram125_right : Option (Grid 12) := box27919_7_gram125_rightRows.map Grid.ofRows
private theorem box27919_7_gram125_right_eq : splitChild? row27919Orientation.signs box27919_7_gram125_run0 0 0 1 7 (-73345692731867) true = box27919_7_gram125_right := by decide +kernel

private def box27919_7_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram125_left.bind (run row27919Orientation.signs 26 0x608260727681827182616180218060828062608161828271218061b5b17565828571827152712180b78561848173807385717031))).map Grid.toRows)
private def box27919_7_gram126_run0 : Option (Grid 12) := box27919_7_gram126_run0Rows.map Grid.ofRows
private theorem box27919_7_gram126_run0_eq : (box27919_7_gram125_left.bind (run row27919Orientation.signs 26 0x608260727681827182616180218060828062608161828271218061b5b17565828571827152712180b78561848173807385717031)) = box27919_7_gram126_run0 := by decide +kernel

private theorem box27919_7_gram126_run : box27919_7_gram125_left.bind (run row27919Orientation.signs 26 0x608260727681827182616180218060828062608161828271218061b5b17565828571827152712180b78561848173807385717031) = box27919_7_gram126_run0 :=
  box27919_7_gram126_run0_eq

def box27919_7_gram126 : Tree 12 := .close 26 0x608260727681827182616180218060828062608161828271218061b5b17565828571827152712180b78561848173807385717031
private theorem box27919_7_gram126_checked : box27919_7_gram126.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram125_left = true :=
  Tree.checkToFrom_close_eq box27919_7_gram126_run (by decide +kernel)

private def box27919_7_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram125_right.bind (run row27919Orientation.signs 27 0x607276816180608280628271218060b56184b08465828571847182715271403121805097b47581738073504354714371827170312180))).map Grid.toRows)
private def box27919_7_gram127_run0 : Option (Grid 12) := box27919_7_gram127_run0Rows.map Grid.ofRows
private theorem box27919_7_gram127_run0_eq : (box27919_7_gram125_right.bind (run row27919Orientation.signs 27 0x607276816180608280628271218060b56184b08465828571847182715271403121805097b47581738073504354714371827170312180)) = box27919_7_gram127_run0 := by decide +kernel

private theorem box27919_7_gram127_run : box27919_7_gram125_right.bind (run row27919Orientation.signs 27 0x607276816180608280628271218060b56184b08465828571847182715271403121805097b47581738073504354714371827170312180) = box27919_7_gram127_run0 :=
  box27919_7_gram127_run0_eq

def box27919_7_gram127 : Tree 12 := .close 27 0x607276816180608280628271218060b56184b08465828571847182715271403121805097b47581738073504354714371827170312180
private theorem box27919_7_gram127_checked : box27919_7_gram127.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram125_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram127_run (by decide +kernel)

def box27919_7_gram125 : Tree 12 := .split 12 0x8273b753b397b753b7859783987385738173807353717031 1 7 (-73345692731867) box27919_7_gram126 box27919_7_gram127
private theorem box27919_7_gram125_checked : box27919_7_gram125.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box27919_7_gram125_run box27919_7_gram125_left_eq box27919_7_gram125_right_eq box27919_7_gram126_checked box27919_7_gram127_checked

private def box27919_7_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram124_right.bind (run row27919Orientation.signs 32 0x2086867382736382608263728062763263716021632032106182615260525271213032108193917350436582857143715271213091759783987382738173807332717031))).map Grid.toRows)
private def box27919_7_gram128_run0 : Option (Grid 12) := box27919_7_gram128_run0Rows.map Grid.ofRows
private theorem box27919_7_gram128_run0_eq : (box27919_7_gram124_right.bind (run row27919Orientation.signs 32 0x2086867382736382608263728062763263716021632032106182615260525271213032108193917350436582857143715271213091759783987382738173807332717031)) = box27919_7_gram128_run0 := by decide +kernel

private def box27919_7_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram128_run0.bind (run row27919Orientation.signs 2 0x20868673))).map Grid.toRows)
private def box27919_7_gram128_run32 : Option (Grid 12) := box27919_7_gram128_run32Rows.map Grid.ofRows
private theorem box27919_7_gram128_run32_eq : (box27919_7_gram128_run0.bind (run row27919Orientation.signs 2 0x20868673)) = box27919_7_gram128_run32 := by decide +kernel

private theorem box27919_7_gram128_run : box27919_7_gram124_right.bind (run row27919Orientation.signs 34 0x2086867382736382608263728062763263716021632032106182615260525271213032108193917350436582857143715271213091759783987382738173807332717031) = box27919_7_gram128_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0x2086867382736382608263728062763263716021632032106182615260525271213032108193917350436582857143715271213091759783987382738173807332717031 box27919_7_gram128_run0_eq (box27919_7_gram128_run32_eq)

def box27919_7_gram128 : Tree 12 := .close 34 0x2086867382736382608263728062763263716021632032106182615260525271213032108193917350436582857143715271213091759783987382738173807332717031
private theorem box27919_7_gram128_checked : box27919_7_gram128.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram124_right = true :=
  Tree.checkToFrom_close_eq box27919_7_gram128_run (by decide +kernel)

def box27919_7_gram124 : Tree 12 := .split 1 0x4350 3 7 (102345187875803) box27919_7_gram125 box27919_7_gram128
private theorem box27919_7_gram124_checked : box27919_7_gram124.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram118_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram124_run box27919_7_gram124_left_eq box27919_7_gram124_right_eq box27919_7_gram125_checked box27919_7_gram128_checked

def box27919_7_gram118 : Tree 12 := .split 19 0x321021303210987121303210b095917597839173504350212130321098759783975343713271 1 7 (-79145591760654) box27919_7_gram119 box27919_7_gram124
theorem box27919_7_gram118_checked : box27919_7_gram118.checkToFrom row27919Orientation.signs (fun _ => false) box27919_7_gram92_right = true :=
  Tree.checkToFrom_split_eq box27919_7_gram118_run box27919_7_gram118_left_eq box27919_7_gram118_right_eq box27919_7_gram119_checked box27919_7_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
