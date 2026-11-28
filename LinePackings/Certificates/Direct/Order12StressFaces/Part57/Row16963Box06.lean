module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box16963_6_start : Option (Grid 12) := box16963_6_startRows.map Grid.ofRows
private theorem box16963_6_start_eq : (some (angleStart row16963Pattern row16963Cuts (208590549928640, 208959985835573))) = box16963_6_start := by decide +kernel

private def box16963_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_start.bind (run row16963Orientation.signs 6 0xa74240212140a2b56542a042))).map Grid.toRows)
private def box16963_6_gram0_run0 : Option (Grid 12) := box16963_6_gram0_run0Rows.map Grid.ofRows
private theorem box16963_6_gram0_run0_eq : (box16963_6_start.bind (run row16963Orientation.signs 6 0xa74240212140a2b56542a042)) = box16963_6_gram0_run0 := by decide +kernel

private theorem box16963_6_gram0_run : box16963_6_start.bind (run row16963Orientation.signs 6 0xa74240212140a2b56542a042) = box16963_6_gram0_run0 :=
  box16963_6_gram0_run0_eq

private def box16963_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram0_run0 0 0 0 4 (70338764446860) false).map Grid.toRows)
private def box16963_6_gram0_left : Option (Grid 12) := box16963_6_gram0_leftRows.map Grid.ofRows
private theorem box16963_6_gram0_left_eq : splitChild? row16963Orientation.signs box16963_6_gram0_run0 0 0 0 4 (70338764446860) false = box16963_6_gram0_left := by decide +kernel

private def box16963_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram0_run0 0 0 0 4 (70338764446860) true).map Grid.toRows)
private def box16963_6_gram0_right : Option (Grid 12) := box16963_6_gram0_rightRows.map Grid.ofRows
private theorem box16963_6_gram0_right_eq : splitChild? row16963Orientation.signs box16963_6_gram0_run0 0 0 0 4 (70338764446860) true = box16963_6_gram0_right := by decide +kernel

private def box16963_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram0_left.bind (run row16963Orientation.signs 1 0x7064))).map Grid.toRows)
private def box16963_6_gram1_run0 : Option (Grid 12) := box16963_6_gram1_run0Rows.map Grid.ofRows
private theorem box16963_6_gram1_run0_eq : (box16963_6_gram0_left.bind (run row16963Orientation.signs 1 0x7064)) = box16963_6_gram1_run0 := by decide +kernel

private theorem box16963_6_gram1_run : box16963_6_gram0_left.bind (run row16963Orientation.signs 1 0x7064) = box16963_6_gram1_run0 :=
  box16963_6_gram1_run0_eq

private def box16963_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram1_run0 0 0 0 4 (49010528274594) false).map Grid.toRows)
private def box16963_6_gram1_left : Option (Grid 12) := box16963_6_gram1_leftRows.map Grid.ofRows
private theorem box16963_6_gram1_left_eq : splitChild? row16963Orientation.signs box16963_6_gram1_run0 0 0 0 4 (49010528274594) false = box16963_6_gram1_left := by decide +kernel

private def box16963_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram1_run0 0 0 0 4 (49010528274594) true).map Grid.toRows)
private def box16963_6_gram1_right : Option (Grid 12) := box16963_6_gram1_rightRows.map Grid.ofRows
private theorem box16963_6_gram1_right_eq : splitChild? row16963Orientation.signs box16963_6_gram1_run0 0 0 0 4 (49010528274594) true = box16963_6_gram1_right := by decide +kernel

private def box16963_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram1_left.bind (run row16963Orientation.signs 23 0xb042b460b2a5b042b460a2b5b2a5b042a2b5b4a5b2a554a2a2b5b2a561a7b097b0a6a276a794a094946060727042))).map Grid.toRows)
private def box16963_6_gram2_run0 : Option (Grid 12) := box16963_6_gram2_run0Rows.map Grid.ofRows
private theorem box16963_6_gram2_run0_eq : (box16963_6_gram1_left.bind (run row16963Orientation.signs 23 0xb042b460b2a5b042b460a2b5b2a5b042a2b5b4a5b2a554a2a2b5b2a561a7b097b0a6a276a794a094946060727042)) = box16963_6_gram2_run0 := by decide +kernel

private theorem box16963_6_gram2_run : box16963_6_gram1_left.bind (run row16963Orientation.signs 23 0xb042b460b2a5b042b460a2b5b2a5b042a2b5b4a5b2a554a2a2b5b2a561a7b097b0a6a276a794a094946060727042) = box16963_6_gram2_run0 :=
  box16963_6_gram2_run0_eq

private def box16963_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram2_run0 0 0 0 4 (38346410188461) false).map Grid.toRows)
private def box16963_6_gram2_left : Option (Grid 12) := box16963_6_gram2_leftRows.map Grid.ofRows
private theorem box16963_6_gram2_left_eq : splitChild? row16963Orientation.signs box16963_6_gram2_run0 0 0 0 4 (38346410188461) false = box16963_6_gram2_left := by decide +kernel

private def box16963_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram2_run0 0 0 0 4 (38346410188461) true).map Grid.toRows)
private def box16963_6_gram2_right : Option (Grid 12) := box16963_6_gram2_rightRows.map Grid.ofRows
private theorem box16963_6_gram2_right_eq : splitChild? row16963Orientation.signs box16963_6_gram2_run0 0 0 0 4 (38346410188461) true = box16963_6_gram2_right := by decide +kernel

private def box16963_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram2_left.bind (run row16963Orientation.signs 31 0x942092a4a2549254a942954294609260a24054baa2b5b4a5b2a5a0949043b4909460a24054bab0a9a09490436072b0427042a041b490b460946092404310))).map Grid.toRows)
private def box16963_6_gram3_run0 : Option (Grid 12) := box16963_6_gram3_run0Rows.map Grid.ofRows
private theorem box16963_6_gram3_run0_eq : (box16963_6_gram2_left.bind (run row16963Orientation.signs 31 0x942092a4a2549254a942954294609260a24054baa2b5b4a5b2a5a0949043b4909460a24054bab0a9a09490436072b0427042a041b490b460946092404310)) = box16963_6_gram3_run0 := by decide +kernel

private theorem box16963_6_gram3_run : box16963_6_gram2_left.bind (run row16963Orientation.signs 31 0x942092a4a2549254a942954294609260a24054baa2b5b4a5b2a5a0949043b4909460a24054bab0a9a09490436072b0427042a041b490b460946092404310) = box16963_6_gram3_run0 :=
  box16963_6_gram3_run0_eq

def box16963_6_gram3 : Tree 12 := .close 31 0x942092a4a2549254a942954294609260a24054baa2b5b4a5b2a5a0949043b4909460a24054bab0a9a09490436072b0427042a041b490b460946092404310
private theorem box16963_6_gram3_checked : box16963_6_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box16963_6_gram3_run (by decide +kernel)

private def box16963_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram2_right.bind (run row16963Orientation.signs 25 0xa154546265425142a14065ba54baa094904365828271b690b4909460b0a6a0947164904360726142b0427042b46021404310))).map Grid.toRows)
private def box16963_6_gram4_run0 : Option (Grid 12) := box16963_6_gram4_run0Rows.map Grid.ofRows
private theorem box16963_6_gram4_run0_eq : (box16963_6_gram2_right.bind (run row16963Orientation.signs 25 0xa154546265425142a14065ba54baa094904365828271b690b4909460b0a6a0947164904360726142b0427042b46021404310)) = box16963_6_gram4_run0 := by decide +kernel

private theorem box16963_6_gram4_run : box16963_6_gram2_right.bind (run row16963Orientation.signs 25 0xa154546265425142a14065ba54baa094904365828271b690b4909460b0a6a0947164904360726142b0427042b46021404310) = box16963_6_gram4_run0 :=
  box16963_6_gram4_run0_eq

def box16963_6_gram4 : Tree 12 := .close 25 0xa154546265425142a14065ba54baa094904365828271b690b4909460b0a6a0947164904360726142b0427042b46021404310
private theorem box16963_6_gram4_checked : box16963_6_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box16963_6_gram4_run (by decide +kernel)

def box16963_6_gram2 : Tree 12 := .split 23 0xb042b460b2a5b042b460a2b5b2a5b042a2b5b4a5b2a554a2a2b5b2a561a7b097b0a6a276a794a094946060727042 0 4 (38346410188461) box16963_6_gram3 box16963_6_gram4
private theorem box16963_6_gram2_checked : box16963_6_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box16963_6_gram2_run box16963_6_gram2_left_eq box16963_6_gram2_right_eq box16963_6_gram3_checked box16963_6_gram4_checked

private def box16963_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram1_right.bind (run row16963Orientation.signs 30 0xa27690439460a2b5b2a5a794a09490439460a2b5b2a5a276a79490435182827197609460518771649043614294605120617260727042a34121404310))).map Grid.toRows)
private def box16963_6_gram5_run0 : Option (Grid 12) := box16963_6_gram5_run0Rows.map Grid.ofRows
private theorem box16963_6_gram5_run0_eq : (box16963_6_gram1_right.bind (run row16963Orientation.signs 30 0xa27690439460a2b5b2a5a794a09490439460a2b5b2a5a276a79490435182827197609460518771649043614294605120617260727042a34121404310)) = box16963_6_gram5_run0 := by decide +kernel

private theorem box16963_6_gram5_run : box16963_6_gram1_right.bind (run row16963Orientation.signs 30 0xa27690439460a2b5b2a5a794a09490439460a2b5b2a5a276a79490435182827197609460518771649043614294605120617260727042a34121404310) = box16963_6_gram5_run0 :=
  box16963_6_gram5_run0_eq

private def box16963_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram5_run0 0 0 0 4 (59674646360727) false).map Grid.toRows)
private def box16963_6_gram5_left : Option (Grid 12) := box16963_6_gram5_leftRows.map Grid.ofRows
private theorem box16963_6_gram5_left_eq : splitChild? row16963Orientation.signs box16963_6_gram5_run0 0 0 0 4 (59674646360727) false = box16963_6_gram5_left := by decide +kernel

private def box16963_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram5_run0 0 0 0 4 (59674646360727) true).map Grid.toRows)
private def box16963_6_gram5_right : Option (Grid 12) := box16963_6_gram5_rightRows.map Grid.ofRows
private theorem box16963_6_gram5_right_eq : splitChild? row16963Orientation.signs box16963_6_gram5_run0 0 0 0 4 (59674646360727) true = box16963_6_gram5_right := by decide +kernel

private def box16963_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram5_left.bind (run row16963Orientation.signs 21 0xa25454a3a2435432a321a140532053875086a2b5b2a5a3948073a243734253219460a340324021404310))).map Grid.toRows)
private def box16963_6_gram6_run0 : Option (Grid 12) := box16963_6_gram6_run0Rows.map Grid.ofRows
private theorem box16963_6_gram6_run0_eq : (box16963_6_gram5_left.bind (run row16963Orientation.signs 21 0xa25454a3a2435432a321a140532053875086a2b5b2a5a3948073a243734253219460a340324021404310)) = box16963_6_gram6_run0 := by decide +kernel

private theorem box16963_6_gram6_run : box16963_6_gram5_left.bind (run row16963Orientation.signs 21 0xa25454a3a2435432a321a140532053875086a2b5b2a5a3948073a243734253219460a340324021404310) = box16963_6_gram6_run0 :=
  box16963_6_gram6_run0_eq

def box16963_6_gram6 : Tree 12 := .close 21 0xa25454a3a2435432a321a140532053875086a2b5b2a5a3948073a243734253219460a340324021404310
private theorem box16963_6_gram6_checked : box16963_6_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box16963_6_gram6_run (by decide +kernel)

private def box16963_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram5_right.bind (run row16963Orientation.signs 28 0x92a4a25454a3a24392435432a32194609260a34053205387a2b5b2a5a094a174716490436072734261427042504253219460324021404310))).map Grid.toRows)
private def box16963_6_gram7_run0 : Option (Grid 12) := box16963_6_gram7_run0Rows.map Grid.ofRows
private theorem box16963_6_gram7_run0_eq : (box16963_6_gram5_right.bind (run row16963Orientation.signs 28 0x92a4a25454a3a24392435432a32194609260a34053205387a2b5b2a5a094a174716490436072734261427042504253219460324021404310)) = box16963_6_gram7_run0 := by decide +kernel

private theorem box16963_6_gram7_run : box16963_6_gram5_right.bind (run row16963Orientation.signs 28 0x92a4a25454a3a24392435432a32194609260a34053205387a2b5b2a5a094a174716490436072734261427042504253219460324021404310) = box16963_6_gram7_run0 :=
  box16963_6_gram7_run0_eq

def box16963_6_gram7 : Tree 12 := .close 28 0x92a4a25454a3a24392435432a32194609260a34053205387a2b5b2a5a094a174716490436072734261427042504253219460324021404310
private theorem box16963_6_gram7_checked : box16963_6_gram7.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box16963_6_gram7_run (by decide +kernel)

def box16963_6_gram5 : Tree 12 := .split 30 0xa27690439460a2b5b2a5a794a09490439460a2b5b2a5a276a79490435182827197609460518771649043614294605120617260727042a34121404310 0 4 (59674646360727) box16963_6_gram6 box16963_6_gram7
private theorem box16963_6_gram5_checked : box16963_6_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box16963_6_gram5_run box16963_6_gram5_left_eq box16963_6_gram5_right_eq box16963_6_gram6_checked box16963_6_gram7_checked

def box16963_6_gram1 : Tree 12 := .split 1 0x7064 0 4 (49010528274594) box16963_6_gram2 box16963_6_gram5
private theorem box16963_6_gram1_checked : box16963_6_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_6_gram1_run box16963_6_gram1_left_eq box16963_6_gram1_right_eq box16963_6_gram2_checked box16963_6_gram5_checked

private def box16963_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram0_right.bind (run row16963Orientation.signs 18 0x716461422140402165702140402121404021214070646172714270426042504240212140))).map Grid.toRows)
private def box16963_6_gram8_run0 : Option (Grid 12) := box16963_6_gram8_run0Rows.map Grid.ofRows
private theorem box16963_6_gram8_run0_eq : (box16963_6_gram0_right.bind (run row16963Orientation.signs 18 0x716461422140402165702140402121404021214070646172714270426042504240212140)) = box16963_6_gram8_run0 := by decide +kernel

private theorem box16963_6_gram8_run : box16963_6_gram0_right.bind (run row16963Orientation.signs 18 0x716461422140402165702140402121404021214070646172714270426042504240212140) = box16963_6_gram8_run0 :=
  box16963_6_gram8_run0_eq

private def box16963_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram8_run0 0 0 0 4 (85360745839256) false).map Grid.toRows)
private def box16963_6_gram8_left : Option (Grid 12) := box16963_6_gram8_leftRows.map Grid.ofRows
private theorem box16963_6_gram8_left_eq : splitChild? row16963Orientation.signs box16963_6_gram8_run0 0 0 0 4 (85360745839256) false = box16963_6_gram8_left := by decide +kernel

private def box16963_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_6_gram8_run0 0 0 0 4 (85360745839256) true).map Grid.toRows)
private def box16963_6_gram8_right : Option (Grid 12) := box16963_6_gram8_rightRows.map Grid.ofRows
private theorem box16963_6_gram8_right_eq : splitChild? row16963Orientation.signs box16963_6_gram8_run0 0 0 0 4 (85360745839256) true = box16963_6_gram8_right := by decide +kernel

private def box16963_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram8_left.bind (run row16963Orientation.signs 32 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b14275325432813282719760512054bab4a5b2a57385a254904353825432813282719460532053875386b18671649043658260727342634261427042813282719460634053403240214054204310))).map Grid.toRows)
private def box16963_6_gram9_run0 : Option (Grid 12) := box16963_6_gram9_run0Rows.map Grid.ofRows
private theorem box16963_6_gram9_run0_eq : (box16963_6_gram8_left.bind (run row16963Orientation.signs 32 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b14275325432813282719760512054bab4a5b2a57385a254904353825432813282719460532053875386b18671649043658260727342634261427042813282719460634053403240214054204310)) = box16963_6_gram9_run0 := by decide +kernel

private def box16963_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram9_run0.bind (run row16963Orientation.signs 31 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b142753254328132827197605120))).map Grid.toRows)
private def box16963_6_gram9_run32 : Option (Grid 12) := box16963_6_gram9_run32Rows.map Grid.ofRows
private theorem box16963_6_gram9_run32_eq : (box16963_6_gram9_run0.bind (run row16963Orientation.signs 31 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b142753254328132827197605120)) = box16963_6_gram9_run32 := by decide +kernel

private theorem box16963_6_gram9_run : box16963_6_gram8_left.bind (run row16963Orientation.signs 63 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b14275325432813282719760512054bab4a5b2a57385a254904353825432813282719460532053875386b18671649043658260727342634261427042813282719460634053403240214054204310) = box16963_6_gram9_run32 :=
  run_from_eq row16963Orientation.signs 32 31 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b14275325432813282719760512054bab4a5b2a57385a254904353825432813282719460532053875386b18671649043658260727342634261427042813282719460634053403240214054204310 box16963_6_gram9_run0_eq (box16963_6_gram9_run32_eq)

def box16963_6_gram9 : Tree 12 := .close 63 0xb5a4b49354a2b342b397a2b5b4a5b2a573853285a25475325432b781b2818271534054bab4a57385b175504353825182b14275325432813282719760512054bab4a5b2a57385a254904353825432813282719460532053875386b18671649043658260727342634261427042813282719460634053403240214054204310
private theorem box16963_6_gram9_checked : box16963_6_gram9.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box16963_6_gram9_run (by decide +kernel)

private def box16963_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram8_right.bind (run row16963Orientation.signs 32 0x5230532053875076327573647583658253827562734282716570634032402140532043103210538753865076736471646582634261427042813282714021534032402140542043103210))).map Grid.toRows)
private def box16963_6_gram10_run0 : Option (Grid 12) := box16963_6_gram10_run0Rows.map Grid.ofRows
private theorem box16963_6_gram10_run0_eq : (box16963_6_gram8_right.bind (run row16963Orientation.signs 32 0x5230532053875076327573647583658253827562734282716570634032402140532043103210538753865076736471646582634261427042813282714021534032402140542043103210)) = box16963_6_gram10_run0 := by decide +kernel

private def box16963_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_6_gram10_run0.bind (run row16963Orientation.signs 5 0x52305320538750763275))).map Grid.toRows)
private def box16963_6_gram10_run32 : Option (Grid 12) := box16963_6_gram10_run32Rows.map Grid.ofRows
private theorem box16963_6_gram10_run32_eq : (box16963_6_gram10_run0.bind (run row16963Orientation.signs 5 0x52305320538750763275)) = box16963_6_gram10_run32 := by decide +kernel

private theorem box16963_6_gram10_run : box16963_6_gram8_right.bind (run row16963Orientation.signs 37 0x5230532053875076327573647583658253827562734282716570634032402140532043103210538753865076736471646582634261427042813282714021534032402140542043103210) = box16963_6_gram10_run32 :=
  run_from_eq row16963Orientation.signs 32 5 0x5230532053875076327573647583658253827562734282716570634032402140532043103210538753865076736471646582634261427042813282714021534032402140542043103210 box16963_6_gram10_run0_eq (box16963_6_gram10_run32_eq)

def box16963_6_gram10 : Tree 12 := .close 37 0x5230532053875076327573647583658253827562734282716570634032402140532043103210538753865076736471646582634261427042813282714021534032402140542043103210
private theorem box16963_6_gram10_checked : box16963_6_gram10.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box16963_6_gram10_run (by decide +kernel)

def box16963_6_gram8 : Tree 12 := .split 18 0x716461422140402165702140402121404021214070646172714270426042504240212140 0 4 (85360745839256) box16963_6_gram9 box16963_6_gram10
private theorem box16963_6_gram8_checked : box16963_6_gram8.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_6_gram8_run box16963_6_gram8_left_eq box16963_6_gram8_right_eq box16963_6_gram9_checked box16963_6_gram10_checked

def box16963_6_gram0 : Tree 12 := .split 6 0xa74240212140a2b56542a042 0 4 (70338764446860) box16963_6_gram1 box16963_6_gram8
private theorem box16963_6_gram0_checked : box16963_6_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_6_start = true :=
  Tree.checkToFrom_split_eq box16963_6_gram0_run box16963_6_gram0_left_eq box16963_6_gram0_right_eq box16963_6_gram1_checked box16963_6_gram8_checked

def box16963_6 : CoherenceTree 12 := .box box16963_6_gram0

theorem box16963_6_checked : box16963_6.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box16963_6_gram0)
    box16963_6_start_eq box16963_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
