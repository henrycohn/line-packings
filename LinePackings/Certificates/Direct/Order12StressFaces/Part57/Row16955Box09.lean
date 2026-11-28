module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box16955_9_start : Option (Grid 12) := box16955_9_startRows.map Grid.ofRows
private theorem box16955_9_start_eq : (some (angleStart row16955Pattern row16955Cuts (207482242207841, 207851678114774))) = box16955_9_start := by decide +kernel

private def box16955_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_start.bind (run row16955Orientation.signs 5 0x40212140a8b665425142))).map Grid.toRows)
private def box16955_9_gram0_run0 : Option (Grid 12) := box16955_9_gram0_run0Rows.map Grid.ofRows
private theorem box16955_9_gram0_run0_eq : (box16955_9_start.bind (run row16955Orientation.signs 5 0x40212140a8b665425142)) = box16955_9_gram0_run0 := by decide +kernel

private theorem box16955_9_gram0_run : box16955_9_start.bind (run row16955Orientation.signs 5 0x40212140a8b665425142) = box16955_9_gram0_run0 :=
  box16955_9_gram0_run0_eq

private def box16955_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram0_run0 0 0 0 4 (69426939212290) false).map Grid.toRows)
private def box16955_9_gram0_left : Option (Grid 12) := box16955_9_gram0_leftRows.map Grid.ofRows
private theorem box16955_9_gram0_left_eq : splitChild? row16955Orientation.signs box16955_9_gram0_run0 0 0 0 4 (69426939212290) false = box16955_9_gram0_left := by decide +kernel

private def box16955_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram0_run0 0 0 0 4 (69426939212290) true).map Grid.toRows)
private def box16955_9_gram0_right : Option (Grid 12) := box16955_9_gram0_rightRows.map Grid.ofRows
private theorem box16955_9_gram0_right_eq : splitChild? row16955Orientation.signs box16955_9_gram0_run0 0 0 0 4 (69426939212290) true = box16955_9_gram0_right := by decide +kernel

private def box16955_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064))).map Grid.toRows)
private def box16955_9_gram1_run0 : Option (Grid 12) := box16955_9_gram1_run0Rows.map Grid.ofRows
private theorem box16955_9_gram1_run0_eq : (box16955_9_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064)) = box16955_9_gram1_run0 := by decide +kernel

private theorem box16955_9_gram1_run : box16955_9_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064) = box16955_9_gram1_run0 :=
  box16955_9_gram1_run0_eq

private def box16955_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram1_run0 0 0 0 4 (46916329038270) false).map Grid.toRows)
private def box16955_9_gram1_left : Option (Grid 12) := box16955_9_gram1_leftRows.map Grid.ofRows
private theorem box16955_9_gram1_left_eq : splitChild? row16955Orientation.signs box16955_9_gram1_run0 0 0 0 4 (46916329038270) false = box16955_9_gram1_left := by decide +kernel

private def box16955_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram1_run0 0 0 0 4 (46916329038270) true).map Grid.toRows)
private def box16955_9_gram1_right : Option (Grid 12) := box16955_9_gram1_rightRows.map Grid.ofRows
private theorem box16955_9_gram1_right_eq : splitChild? row16955Orientation.signs box16955_9_gram1_run0 0 0 0 4 (46916329038270) true = box16955_9_gram1_right := by decide +kernel

private def box16955_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram1_left.bind (run row16955Orientation.signs 10 0x9460a2545497b386b0965096a08660727042a041))).map Grid.toRows)
private def box16955_9_gram2_run0 : Option (Grid 12) := box16955_9_gram2_run0Rows.map Grid.ofRows
private theorem box16955_9_gram2_run0_eq : (box16955_9_gram1_left.bind (run row16955Orientation.signs 10 0x9460a2545497b386b0965096a08660727042a041)) = box16955_9_gram2_run0 := by decide +kernel

private theorem box16955_9_gram2_run : box16955_9_gram1_left.bind (run row16955Orientation.signs 10 0x9460a2545497b386b0965096a08660727042a041) = box16955_9_gram2_run0 :=
  box16955_9_gram2_run0_eq

private def box16955_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram2_run0 0 0 0 4 (35661023951260) false).map Grid.toRows)
private def box16955_9_gram2_left : Option (Grid 12) := box16955_9_gram2_leftRows.map Grid.ofRows
private theorem box16955_9_gram2_left_eq : splitChild? row16955Orientation.signs box16955_9_gram2_run0 0 0 0 4 (35661023951260) false = box16955_9_gram2_left := by decide +kernel

private def box16955_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram2_run0 0 0 0 4 (35661023951260) true).map Grid.toRows)
private def box16955_9_gram2_right : Option (Grid 12) := box16955_9_gram2_rightRows.map Grid.ofRows
private theorem box16955_9_gram2_right_eq : splitChild? row16955Orientation.signs box16955_9_gram2_run0 0 0 0 4 (35661023951260) true = box16955_9_gram2_right := by decide +kernel

private def box16955_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram2_left.bind (run row16955Orientation.signs 32 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042b4909460a640a0b6b0a6b086b083a25390438072a0428271a32194609260b386a186a25390436072614270425432a341a340634092403240a140614021404310))).map Grid.toRows)
private def box16955_9_gram3_run0 : Option (Grid 12) := box16955_9_gram3_run0Rows.map Grid.ofRows
private theorem box16955_9_gram3_run0_eq : (box16955_9_gram2_left.bind (run row16955Orientation.signs 32 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042b4909460a640a0b6b0a6b086b083a25390438072a0428271a32194609260b386a186a25390436072614270425432a341a340634092403240a140614021404310)) = box16955_9_gram3_run0 := by decide +kernel

private def box16955_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram3_run0.bind (run row16955Orientation.signs 21 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042))).map Grid.toRows)
private def box16955_9_gram3_run32 : Option (Grid 12) := box16955_9_gram3_run32Rows.map Grid.ofRows
private theorem box16955_9_gram3_run32_eq : (box16955_9_gram3_run0.bind (run row16955Orientation.signs 21 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042)) = box16955_9_gram3_run32 := by decide +kernel

private theorem box16955_9_gram3_run : box16955_9_gram2_left.bind (run row16955Orientation.signs 53 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042b4909460a640a0b6b0a6b086b083a25390438072a0428271a32194609260b386a186a25390436072614270425432a341a340634092403240a140614021404310) = box16955_9_gram3_run32 :=
  run_from_eq row16955Orientation.signs 32 21 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042b4909460a640a0b6b0a6b086b083a25390438072a0428271a32194609260b386a186a25390436072614270425432a341a340634092403240a140614021404310 box16955_9_gram3_run0_eq (box16955_9_gram3_run32_eq)

def box16955_9_gram3 : Tree 12 := .close 53 0x905490439452435250429240542054ba50b9b5626542b042b4906540b24054bab0a6b295b594a0425042b4909460a640a0b6b0a6b086b083a25390438072a0428271a32194609260b386a186a25390436072614270425432a341a340634092403240a140614021404310
private theorem box16955_9_gram3_checked : box16955_9_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_9_gram3_run (by decide +kernel)

private def box16955_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram2_right.bind (run row16955Orientation.signs 32 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b490976094609260b295b06585a485947164b0838073b5639243904360726542734263426142704250428432543261325132827163409240324071406140214084304310))).map Grid.toRows)
private def box16955_9_gram4_run0 : Option (Grid 12) := box16955_9_gram4_run0Rows.map Grid.ofRows
private theorem box16955_9_gram4_run0_eq : (box16955_9_gram2_right.bind (run row16955Orientation.signs 32 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b490976094609260b295b06585a485947164b0838073b5639243904360726542734263426142704250428432543261325132827163409240324071406140214084304310)) = box16955_9_gram4_run0 := by decide +kernel

private def box16955_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram4_run0.bind (run row16955Orientation.signs 18 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b4909760))).map Grid.toRows)
private def box16955_9_gram4_run32 : Option (Grid 12) := box16955_9_gram4_run32Rows.map Grid.ofRows
private theorem box16955_9_gram4_run32_eq : (box16955_9_gram4_run0.bind (run row16955Orientation.signs 18 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b4909760)) = box16955_9_gram4_run32 := by decide +kernel

private theorem box16955_9_gram4_run : box16955_9_gram2_right.bind (run row16955Orientation.signs 50 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b490976094609260b295b06585a485947164b0838073b5639243904360726542734263426142704250428432543261325132827163409240324071406140214084304310) = box16955_9_gram4_run32 :=
  run_from_eq row16955Orientation.signs 32 18 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b490976094609260b295b06585a485947164b0838073b5639243904360726542734263426142704250428432543261325132827163409240324071406140214084304310 box16955_9_gram4_run0_eq (box16955_9_gram4_run32_eq)

def box16955_9_gram4 : Tree 12 := .close 50 0x543254ba53b932b8b487b387b795b295b5837562b34285328432857182716590b490976094609260b295b06585a485947164b0838073b5639243904360726542734263426142704250428432543261325132827163409240324071406140214084304310
private theorem box16955_9_gram4_checked : box16955_9_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_9_gram4_run (by decide +kernel)

def box16955_9_gram2 : Tree 12 := .split 10 0x9460a2545497b386b0965096a08660727042a041 0 4 (35661023951260) box16955_9_gram3 box16955_9_gram4
private theorem box16955_9_gram2_checked : box16955_9_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_9_gram2_run box16955_9_gram2_left_eq box16955_9_gram2_right_eq box16955_9_gram3_checked box16955_9_gram4_checked

private def box16955_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram1_right.bind (run row16955Orientation.signs 32 0x549790435043976094605497b295b493b56392439043976094609043716461428571946092607164857261726072634271426142704251328271324021404310))).map Grid.toRows)
private def box16955_9_gram5_run0 : Option (Grid 12) := box16955_9_gram5_run0Rows.map Grid.ofRows
private theorem box16955_9_gram5_run0_eq : (box16955_9_gram1_right.bind (run row16955Orientation.signs 32 0x549790435043976094605497b295b493b56392439043976094609043716461428571946092607164857261726072634271426142704251328271324021404310)) = box16955_9_gram5_run0 := by decide +kernel

private theorem box16955_9_gram5_run : box16955_9_gram1_right.bind (run row16955Orientation.signs 32 0x549790435043976094605497b295b493b56392439043976094609043716461428571946092607164857261726072634271426142704251328271324021404310) = box16955_9_gram5_run0 :=
  box16955_9_gram5_run0_eq

private def box16955_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram5_run0 0 0 0 4 (58171634125280) false).map Grid.toRows)
private def box16955_9_gram5_left : Option (Grid 12) := box16955_9_gram5_leftRows.map Grid.ofRows
private theorem box16955_9_gram5_left_eq : splitChild? row16955Orientation.signs box16955_9_gram5_run0 0 0 0 4 (58171634125280) false = box16955_9_gram5_left := by decide +kernel

private def box16955_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram5_run0 0 0 0 4 (58171634125280) true).map Grid.toRows)
private def box16955_9_gram5_right : Option (Grid 12) := box16955_9_gram5_rightRows.map Grid.ofRows
private theorem box16955_9_gram5_right_eq : splitChild? row16955Orientation.signs box16955_9_gram5_run0 0 0 0 4 (58171634125280) true = box16955_9_gram5_right := by decide +kernel

private def box16955_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram5_left.bind (run row16955Orientation.signs 31 0x543254ba53b932b8b397b487b387b586b795b295738585a4b493b563924375626542b3427342634285328432543282716590976094609260324021404310))).map Grid.toRows)
private def box16955_9_gram6_run0 : Option (Grid 12) := box16955_9_gram6_run0Rows.map Grid.ofRows
private theorem box16955_9_gram6_run0_eq : (box16955_9_gram5_left.bind (run row16955Orientation.signs 31 0x543254ba53b932b8b397b487b387b586b795b295738585a4b493b563924375626542b3427342634285328432543282716590976094609260324021404310)) = box16955_9_gram6_run0 := by decide +kernel

private theorem box16955_9_gram6_run : box16955_9_gram5_left.bind (run row16955Orientation.signs 31 0x543254ba53b932b8b397b487b387b586b795b295738585a4b493b563924375626542b3427342634285328432543282716590976094609260324021404310) = box16955_9_gram6_run0 :=
  box16955_9_gram6_run0_eq

def box16955_9_gram6 : Tree 12 := .close 31 0x543254ba53b932b8b397b487b387b586b795b295738585a4b493b563924375626542b3427342634285328432543282716590976094609260324021404310
private theorem box16955_9_gram6_checked : box16955_9_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box16955_9_gram6_run (by decide +kernel)

private def box16955_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram5_right.bind (run row16955Orientation.signs 14 0x32b8b397b386b795b295b5639243b342734263428271324021404310))).map Grid.toRows)
private def box16955_9_gram7_run0 : Option (Grid 12) := box16955_9_gram7_run0Rows.map Grid.ofRows
private theorem box16955_9_gram7_run0_eq : (box16955_9_gram5_right.bind (run row16955Orientation.signs 14 0x32b8b397b386b795b295b5639243b342734263428271324021404310)) = box16955_9_gram7_run0 := by decide +kernel

private theorem box16955_9_gram7_run : box16955_9_gram5_right.bind (run row16955Orientation.signs 14 0x32b8b397b386b795b295b5639243b342734263428271324021404310) = box16955_9_gram7_run0 :=
  box16955_9_gram7_run0_eq

def box16955_9_gram7 : Tree 12 := .close 14 0x32b8b397b386b795b295b5639243b342734263428271324021404310
private theorem box16955_9_gram7_checked : box16955_9_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box16955_9_gram7_run (by decide +kernel)

def box16955_9_gram5 : Tree 12 := .split 32 0x549790435043976094605497b295b493b56392439043976094609043716461428571946092607164857261726072634271426142704251328271324021404310 0 4 (58171634125280) box16955_9_gram6 box16955_9_gram7
private theorem box16955_9_gram5_checked : box16955_9_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_9_gram5_run box16955_9_gram5_left_eq box16955_9_gram5_right_eq box16955_9_gram6_checked box16955_9_gram7_checked

def box16955_9_gram1 : Tree 12 := .split 2 0xa1867064 0 4 (46916329038270) box16955_9_gram2 box16955_9_gram5
private theorem box16955_9_gram1_checked : box16955_9_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_9_gram1_run box16955_9_gram1_left_eq box16955_9_gram1_right_eq box16955_9_gram2_checked box16955_9_gram5_checked

private def box16955_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram0_right.bind (run row16955Orientation.signs 32 0x7164b493b28360726142704240219760946021404310b397b29573649264b5636072704282714021946063403240214043104021214065909260b397736470649254914361726042504240219460634021404310))).map Grid.toRows)
private def box16955_9_gram8_run0 : Option (Grid 12) := box16955_9_gram8_run0Rows.map Grid.ofRows
private theorem box16955_9_gram8_run0_eq : (box16955_9_gram0_right.bind (run row16955Orientation.signs 32 0x7164b493b28360726142704240219760946021404310b397b29573649264b5636072704282714021946063403240214043104021214065909260b397736470649254914361726042504240219460634021404310)) = box16955_9_gram8_run0 := by decide +kernel

private def box16955_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram8_run0.bind (run row16955Orientation.signs 10 0x7164b493b2836072614270424021976094602140))).map Grid.toRows)
private def box16955_9_gram8_run32 : Option (Grid 12) := box16955_9_gram8_run32Rows.map Grid.ofRows
private theorem box16955_9_gram8_run32_eq : (box16955_9_gram8_run0.bind (run row16955Orientation.signs 10 0x7164b493b2836072614270424021976094602140)) = box16955_9_gram8_run32 := by decide +kernel

private theorem box16955_9_gram8_run : box16955_9_gram0_right.bind (run row16955Orientation.signs 42 0x7164b493b28360726142704240219760946021404310b397b29573649264b5636072704282714021946063403240214043104021214065909260b397736470649254914361726042504240219460634021404310) = box16955_9_gram8_run32 :=
  run_from_eq row16955Orientation.signs 32 10 0x7164b493b28360726142704240219760946021404310b397b29573649264b5636072704282714021946063403240214043104021214065909260b397736470649254914361726042504240219460634021404310 box16955_9_gram8_run0_eq (box16955_9_gram8_run32_eq)

private def box16955_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram8_run32 0 0 0 4 (85810957517450) false).map Grid.toRows)
private def box16955_9_gram8_left : Option (Grid 12) := box16955_9_gram8_leftRows.map Grid.ofRows
private theorem box16955_9_gram8_left_eq : splitChild? row16955Orientation.signs box16955_9_gram8_run32 0 0 0 4 (85810957517450) false = box16955_9_gram8_left := by decide +kernel

private def box16955_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_9_gram8_run32 0 0 0 4 (85810957517450) true).map Grid.toRows)
private def box16955_9_gram8_right : Option (Grid 12) := box16955_9_gram8_rightRows.map Grid.ofRows
private theorem box16955_9_gram8_right_eq : splitChild? row16955Orientation.signs box16955_9_gram8_run32 0 0 0 4 (85810957517450) true = box16955_9_gram8_right := by decide +kernel

private def box16955_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310))).map Grid.toRows)
private def box16955_9_gram9_run0 : Option (Grid 12) := box16955_9_gram9_run0Rows.map Grid.ofRows
private theorem box16955_9_gram9_run0_eq : (box16955_9_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310)) = box16955_9_gram9_run0 := by decide +kernel

private theorem box16955_9_gram9_run : box16955_9_gram8_left.bind (run row16955Orientation.signs 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310) = box16955_9_gram9_run0 :=
  box16955_9_gram9_run0_eq

def box16955_9_gram9 : Tree 12 := .close 19 0x32b8b397b386b795b295b283b5639243b3427342634282719231946063403240914021404310
private theorem box16955_9_gram9_checked : box16955_9_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box16955_9_gram9_run (by decide +kernel)

private def box16955_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_9_gram8_right.bind (run row16955Orientation.signs 11 0x32b8b396b386b295b283924382716340324021404310))).map Grid.toRows)
private def box16955_9_gram10_run0 : Option (Grid 12) := box16955_9_gram10_run0Rows.map Grid.ofRows
private theorem box16955_9_gram10_run0_eq : (box16955_9_gram8_right.bind (run row16955Orientation.signs 11 0x32b8b396b386b295b283924382716340324021404310)) = box16955_9_gram10_run0 := by decide +kernel

private theorem box16955_9_gram10_run : box16955_9_gram8_right.bind (run row16955Orientation.signs 11 0x32b8b396b386b295b283924382716340324021404310) = box16955_9_gram10_run0 :=
  box16955_9_gram10_run0_eq

def box16955_9_gram10 : Tree 12 := .close 11 0x32b8b396b386b295b283924382716340324021404310
private theorem box16955_9_gram10_checked : box16955_9_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box16955_9_gram10_run (by decide +kernel)

def box16955_9_gram8 : Tree 12 := .split 42 0x7164b493b28360726142704240219760946021404310b397b29573649264b5636072704282714021946063403240214043104021214065909260b397736470649254914361726042504240219460634021404310 0 4 (85810957517450) box16955_9_gram9 box16955_9_gram10
private theorem box16955_9_gram8_checked : box16955_9_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_9_gram8_run box16955_9_gram8_left_eq box16955_9_gram8_right_eq box16955_9_gram9_checked box16955_9_gram10_checked

def box16955_9_gram0 : Tree 12 := .split 5 0x40212140a8b665425142 0 4 (69426939212290) box16955_9_gram1 box16955_9_gram8
private theorem box16955_9_gram0_checked : box16955_9_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_9_start = true :=
  Tree.checkToFrom_split_eq box16955_9_gram0_run box16955_9_gram0_left_eq box16955_9_gram0_right_eq box16955_9_gram1_checked box16955_9_gram8_checked

def box16955_9 : CoherenceTree 12 := .box box16955_9_gram0

theorem box16955_9_checked : box16955_9.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box16955_9_gram0)
    box16955_9_start_eq box16955_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
