module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box20212_14_start : Option (Grid 12) := box20212_14_startRows.map Grid.ofRows
private theorem box20212_14_start_eq : (some (angleStart row20212Pattern row20212Cuts (209329421742506, 209698857649439))) = box20212_14_start := by decide +kernel

private def box20212_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_start.bind (run row20212Orientation.signs 32 0x8453425385438243659243213240213084534253605240514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130425332404321823021303210b695214021303210))).map Grid.toRows)
private def box20212_14_gram0_run0 : Option (Grid 12) := box20212_14_gram0_run0Rows.map Grid.ofRows
private theorem box20212_14_gram0_run0_eq : (box20212_14_start.bind (run row20212Orientation.signs 32 0x8453425385438243659243213240213084534253605240514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130425332404321823021303210b695214021303210)) = box20212_14_gram0_run0 := by decide +kernel

private def box20212_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram0_run0.bind (run row20212Orientation.signs 12 0x845342538543824365924321324021308453425360524051))).map Grid.toRows)
private def box20212_14_gram0_run32 : Option (Grid 12) := box20212_14_gram0_run32Rows.map Grid.ofRows
private theorem box20212_14_gram0_run32_eq : (box20212_14_gram0_run0.bind (run row20212Orientation.signs 12 0x845342538543824365924321324021308453425360524051)) = box20212_14_gram0_run32 := by decide +kernel

private theorem box20212_14_gram0_run : box20212_14_start.bind (run row20212Orientation.signs 44 0x8453425385438243659243213240213084534253605240514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130425332404321823021303210b695214021303210) = box20212_14_gram0_run32 :=
  run_from_eq row20212Orientation.signs 32 12 0x8453425385438243659243213240213084534253605240514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130425332404321823021303210b695214021303210 box20212_14_gram0_run0_eq (box20212_14_gram0_run32_eq)

private def box20212_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram0_run32 0 0 5 6 (85810736180013) false).map Grid.toRows)
private def box20212_14_gram0_left : Option (Grid 12) := box20212_14_gram0_leftRows.map Grid.ofRows
private theorem box20212_14_gram0_left_eq : splitChild? row20212Orientation.signs box20212_14_gram0_run32 0 0 5 6 (85810736180013) false = box20212_14_gram0_left := by decide +kernel

private def box20212_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram0_run32 0 0 5 6 (85810736180013) true).map Grid.toRows)
private def box20212_14_gram0_right : Option (Grid 12) := box20212_14_gram0_rightRows.map Grid.ofRows
private theorem box20212_14_gram0_right_eq : splitChild? row20212Orientation.signs box20212_14_gram0_run32 0 0 5 6 (85810736180013) true = box20212_14_gram0_right := by decide +kernel

private def box20212_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram0_left.bind (run row20212Orientation.signs 6 0x324042534321324021402130))).map Grid.toRows)
private def box20212_14_gram1_run0 : Option (Grid 12) := box20212_14_gram1_run0Rows.map Grid.ofRows
private theorem box20212_14_gram1_run0_eq : (box20212_14_gram0_left.bind (run row20212Orientation.signs 6 0x324042534321324021402130)) = box20212_14_gram1_run0 := by decide +kernel

private theorem box20212_14_gram1_run : box20212_14_gram0_left.bind (run row20212Orientation.signs 6 0x324042534321324021402130) = box20212_14_gram1_run0 :=
  box20212_14_gram1_run0_eq

private def box20212_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram1_run0 0 0 5 6 (57843554066807) false).map Grid.toRows)
private def box20212_14_gram1_left : Option (Grid 12) := box20212_14_gram1_leftRows.map Grid.ofRows
private theorem box20212_14_gram1_left_eq : splitChild? row20212Orientation.signs box20212_14_gram1_run0 0 0 5 6 (57843554066807) false = box20212_14_gram1_left := by decide +kernel

private def box20212_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram1_run0 0 0 5 6 (57843554066807) true).map Grid.toRows)
private def box20212_14_gram1_right : Option (Grid 12) := box20212_14_gram1_rightRows.map Grid.ofRows
private theorem box20212_14_gram1_right_eq : splitChild? row20212Orientation.signs box20212_14_gram1_run0 0 0 5 6 (57843554066807) true = box20212_14_gram1_right := by decide +kernel

private def box20212_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram1_left.bind (run row20212Orientation.signs 1 0x9265))).map Grid.toRows)
private def box20212_14_gram2_run0 : Option (Grid 12) := box20212_14_gram2_run0Rows.map Grid.ofRows
private theorem box20212_14_gram2_run0_eq : (box20212_14_gram1_left.bind (run row20212Orientation.signs 1 0x9265)) = box20212_14_gram2_run0 := by decide +kernel

private theorem box20212_14_gram2_run : box20212_14_gram1_left.bind (run row20212Orientation.signs 1 0x9265) = box20212_14_gram2_run0 :=
  box20212_14_gram2_run0_eq

private def box20212_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram2_run0 0 0 1 2 (84673913603730) false).map Grid.toRows)
private def box20212_14_gram2_left : Option (Grid 12) := box20212_14_gram2_leftRows.map Grid.ofRows
private theorem box20212_14_gram2_left_eq : splitChild? row20212Orientation.signs box20212_14_gram2_run0 0 0 1 2 (84673913603730) false = box20212_14_gram2_left := by decide +kernel

private def box20212_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram2_run0 0 0 1 2 (84673913603730) true).map Grid.toRows)
private def box20212_14_gram2_right : Option (Grid 12) := box20212_14_gram2_rightRows.map Grid.ofRows
private theorem box20212_14_gram2_right_eq : splitChild? row20212Orientation.signs box20212_14_gram2_run0 0 0 1 2 (84673913603730) true = box20212_14_gram2_right := by decide +kernel

private def box20212_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram2_left.bind (run row20212Orientation.signs 29 0x96429241649064306395906560949154905495626052904264329241502121406320639886959354425385439143904393424051532143215021))).map Grid.toRows)
private def box20212_14_gram3_run0 : Option (Grid 12) := box20212_14_gram3_run0Rows.map Grid.ofRows
private theorem box20212_14_gram3_run0_eq : (box20212_14_gram2_left.bind (run row20212Orientation.signs 29 0x96429241649064306395906560949154905495626052904264329241502121406320639886959354425385439143904393424051532143215021)) = box20212_14_gram3_run0 := by decide +kernel

private theorem box20212_14_gram3_run : box20212_14_gram2_left.bind (run row20212Orientation.signs 29 0x96429241649064306395906560949154905495626052904264329241502121406320639886959354425385439143904393424051532143215021) = box20212_14_gram3_run0 :=
  box20212_14_gram3_run0_eq

def box20212_14_gram3 : Tree 12 := .close 29 0x96429241649064306395906560949154905495626052904264329241502121406320639886959354425385439143904393424051532143215021
private theorem box20212_14_gram3_checked : box20212_14_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_14_gram3_run (by decide +kernel)

private def box20212_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram2_right.bind (run row20212Orientation.signs 13 0x9143934232404051934143215021213032404253405143215021))).map Grid.toRows)
private def box20212_14_gram4_run0 : Option (Grid 12) := box20212_14_gram4_run0Rows.map Grid.ofRows
private theorem box20212_14_gram4_run0_eq : (box20212_14_gram2_right.bind (run row20212Orientation.signs 13 0x9143934232404051934143215021213032404253405143215021)) = box20212_14_gram4_run0 := by decide +kernel

private theorem box20212_14_gram4_run : box20212_14_gram2_right.bind (run row20212Orientation.signs 13 0x9143934232404051934143215021213032404253405143215021) = box20212_14_gram4_run0 :=
  box20212_14_gram4_run0_eq

private def box20212_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram4_run0 0 0 5 6 (43859963010204) false).map Grid.toRows)
private def box20212_14_gram4_left : Option (Grid 12) := box20212_14_gram4_leftRows.map Grid.ofRows
private theorem box20212_14_gram4_left_eq : splitChild? row20212Orientation.signs box20212_14_gram4_run0 0 0 5 6 (43859963010204) false = box20212_14_gram4_left := by decide +kernel

private def box20212_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram4_run0 0 0 5 6 (43859963010204) true).map Grid.toRows)
private def box20212_14_gram4_right : Option (Grid 12) := box20212_14_gram4_rightRows.map Grid.ofRows
private theorem box20212_14_gram4_right_eq : splitChild? row20212Orientation.signs box20212_14_gram4_run0 0 0 5 6 (43859963010204) true = box20212_14_gram4_right := by decide +kernel

private def box20212_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram4_left.bind (run row20212Orientation.signs 30 0x849090659062605161949042643292416395936591656194643263958243914393426321926584537253425363526152605293415321432150212130))).map Grid.toRows)
private def box20212_14_gram5_run0 : Option (Grid 12) := box20212_14_gram5_run0Rows.map Grid.ofRows
private theorem box20212_14_gram5_run0_eq : (box20212_14_gram4_left.bind (run row20212Orientation.signs 30 0x849090659062605161949042643292416395936591656194643263958243914393426321926584537253425363526152605293415321432150212130)) = box20212_14_gram5_run0 := by decide +kernel

private theorem box20212_14_gram5_run : box20212_14_gram4_left.bind (run row20212Orientation.signs 30 0x849090659062605161949042643292416395936591656194643263958243914393426321926584537253425363526152605293415321432150212130) = box20212_14_gram5_run0 :=
  box20212_14_gram5_run0_eq

private def box20212_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram5_run0 0 0 1 2 (96593635306907) false).map Grid.toRows)
private def box20212_14_gram5_left : Option (Grid 12) := box20212_14_gram5_leftRows.map Grid.ofRows
private theorem box20212_14_gram5_left_eq : splitChild? row20212Orientation.signs box20212_14_gram5_run0 0 0 1 2 (96593635306907) false = box20212_14_gram5_left := by decide +kernel

private def box20212_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_14_gram5_run0 0 0 1 2 (96593635306907) true).map Grid.toRows)
private def box20212_14_gram5_right : Option (Grid 12) := box20212_14_gram5_rightRows.map Grid.ofRows
private theorem box20212_14_gram5_right_eq : splitChild? row20212Orientation.signs box20212_14_gram5_run0 0 0 1 2 (96593635306907) true = box20212_14_gram5_right := by decide +kernel

private def box20212_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram5_left.bind (run row20212Orientation.signs 32 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a261632160218490a1946194a964916480439062a94264329241904163216021849063959365906561949354615260529142643242516051405163215321432150213210))).map Grid.toRows)
private def box20212_14_gram6_run0 : Option (Grid 12) := box20212_14_gram6_run0Rows.map Grid.ofRows
private theorem box20212_14_gram6_run0_eq : (box20212_14_gram5_left.bind (run row20212Orientation.signs 32 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a261632160218490a1946194a964916480439062a94264329241904163216021849063959365906561949354615260529142643242516051405163215321432150213210)) = box20212_14_gram6_run0 := by decide +kernel

private def box20212_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram6_run0.bind (run row20212Orientation.signs 32 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a2616321))).map Grid.toRows)
private def box20212_14_gram6_run32 : Option (Grid 12) := box20212_14_gram6_run32Rows.map Grid.ofRows
private theorem box20212_14_gram6_run32_eq : (box20212_14_gram6_run0.bind (run row20212Orientation.signs 32 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a2616321)) = box20212_14_gram6_run32 := by decide +kernel

private def box20212_14_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram6_run32.bind (run row20212Orientation.signs 1 0x76b5))).map Grid.toRows)
private def box20212_14_gram6_run64 : Option (Grid 12) := box20212_14_gram6_run64Rows.map Grid.ofRows
private theorem box20212_14_gram6_run64_eq : (box20212_14_gram6_run32.bind (run row20212Orientation.signs 1 0x76b5)) = box20212_14_gram6_run64 := by decide +kernel

private theorem box20212_14_gram6_run : box20212_14_gram5_left.bind (run row20212Orientation.signs 65 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a261632160218490a1946194a964916480439062a94264329241904163216021849063959365906561949354615260529142643242516051405163215321432150213210) = box20212_14_gram6_run64 :=
  run_from_eq row20212Orientation.signs 32 33 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a261632160218490a1946194a964916480439062a94264329241904163216021849063959365906561949354615260529142643242516051405163215321432150213210 box20212_14_gram6_run0_eq (run_from_eq row20212Orientation.signs 32 1 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a2616321 box20212_14_gram6_run32_eq (box20212_14_gram6_run64_eq))

def box20212_14_gram6 : Tree 12 := .close 65 0x76b5b695b673756395625362b352653276a1635192416321b980b065a1946194916471634253804353629062b052a9426432b6a176a1b2a1ba71a9617561a261632160218490a1946194a964916480439062a94264329241904163216021849063959365906561949354615260529142643242516051405163215321432150213210
private theorem box20212_14_gram6_checked : box20212_14_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box20212_14_gram6_run (by decide +kernel)

private def box20212_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram5_right.bind (run row20212Orientation.signs 32 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a94264324251405192419041632153214321602150218490324021303210a29663959365906576a461946094935490548043849261526052a9429142743264327261425140519241632153214321502121303210))).map Grid.toRows)
private def box20212_14_gram7_run0 : Option (Grid 12) := box20212_14_gram7_run0Rows.map Grid.ofRows
private theorem box20212_14_gram7_run0_eq : (box20212_14_gram5_right.bind (run row20212Orientation.signs 32 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a94264324251405192419041632153214321602150218490324021303210a29663959365906576a461946094935490548043849261526052a9429142743264327261425140519241632153214321502121303210)) = box20212_14_gram7_run0 := by decide +kernel

private def box20212_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram7_run0.bind (run row20212Orientation.signs 32 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a942643242514051924190416321532143216021))).map Grid.toRows)
private def box20212_14_gram7_run32 : Option (Grid 12) := box20212_14_gram7_run32Rows.map Grid.ofRows
private theorem box20212_14_gram7_run32_eq : (box20212_14_gram7_run0.bind (run row20212Orientation.signs 32 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a942643242514051924190416321532143216021)) = box20212_14_gram7_run32 := by decide +kernel

private def box20212_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram7_run32.bind (run row20212Orientation.signs 32 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a261))).map Grid.toRows)
private def box20212_14_gram7_run64 : Option (Grid 12) := box20212_14_gram7_run64Rows.map Grid.ofRows
private theorem box20212_14_gram7_run64_eq : (box20212_14_gram7_run32.bind (run row20212Orientation.signs 32 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a261)) = box20212_14_gram7_run64 := by decide +kernel

private def box20212_14_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram7_run64.bind (run row20212Orientation.signs 15 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a1))).map Grid.toRows)
private def box20212_14_gram7_run96 : Option (Grid 12) := box20212_14_gram7_run96Rows.map Grid.ofRows
private theorem box20212_14_gram7_run96_eq : (box20212_14_gram7_run64.bind (run row20212Orientation.signs 15 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a1)) = box20212_14_gram7_run96 := by decide +kernel

private theorem box20212_14_gram7_run : box20212_14_gram5_right.bind (run row20212Orientation.signs 111 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a94264324251405192419041632153214321602150218490324021303210a29663959365906576a461946094935490548043849261526052a9429142743264327261425140519241632153214321502121303210) = box20212_14_gram7_run96 :=
  run_from_eq row20212Orientation.signs 32 79 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a94264324251405192419041632153214321602150218490324021303210a29663959365906576a461946094935490548043849261526052a9429142743264327261425140519241632153214321502121303210 box20212_14_gram7_run0_eq (run_from_eq row20212Orientation.signs 32 47 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a942643242514051924190416321532143216021 box20212_14_gram7_run32_eq (run_from_eq row20212Orientation.signs 32 15 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a261 box20212_14_gram7_run64_eq (box20212_14_gram7_run96_eq)))

def box20212_14_gram7 : Tree 12 := .close 111 0x72537243536263a775b674a676b5b69574837563a342873265326432b6a176a1ba717561a26142516321532143218490b98032402130b065a19461946094a964726371638243804390626152b0526052a94265326432b6a176a1ba71a26142514051924190416321532143215021849032402130b285a19461946094a964854382438043906261526052a94264324251405192419041632153214321602150218490324021303210a29663959365906576a461946094935490548043849261526052a9429142743264327261425140519241632153214321502121303210
private theorem box20212_14_gram7_checked : box20212_14_gram7.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box20212_14_gram7_run (by decide +kernel)

def box20212_14_gram5 : Tree 12 := .split 30 0x849090659062605161949042643292416395936591656194643263958243914393426321926584537253425363526152605293415321432150212130 1 2 (96593635306907) box20212_14_gram6 box20212_14_gram7
private theorem box20212_14_gram5_checked : box20212_14_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box20212_14_gram5_run box20212_14_gram5_left_eq box20212_14_gram5_right_eq box20212_14_gram6_checked box20212_14_gram7_checked

private def box20212_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram4_right.bind (run row20212Orientation.signs 12 0x956295329341924191a692659154425395626152a9429241))).map Grid.toRows)
private def box20212_14_gram8_run0 : Option (Grid 12) := box20212_14_gram8_run0Rows.map Grid.ofRows
private theorem box20212_14_gram8_run0_eq : (box20212_14_gram4_right.bind (run row20212Orientation.signs 12 0x956295329341924191a692659154425395626152a9429241)) = box20212_14_gram8_run0 := by decide +kernel

private theorem box20212_14_gram8_run : box20212_14_gram4_right.bind (run row20212Orientation.signs 12 0x956295329341924191a692659154425395626152a9429241) = box20212_14_gram8_run0 :=
  box20212_14_gram8_run0_eq

def box20212_14_gram8 : Tree 12 := .close 12 0x956295329341924191a692659154425395626152a9429241
private theorem box20212_14_gram8_checked : box20212_14_gram8.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box20212_14_gram8_run (by decide +kernel)

def box20212_14_gram4 : Tree 12 := .split 13 0x9143934232404051934143215021213032404253405143215021 5 6 (43859963010204) box20212_14_gram5 box20212_14_gram8
private theorem box20212_14_gram4_checked : box20212_14_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box20212_14_gram4_run box20212_14_gram4_left_eq box20212_14_gram4_right_eq box20212_14_gram5_checked box20212_14_gram8_checked

def box20212_14_gram2 : Tree 12 := .split 1 0x9265 1 2 (84673913603730) box20212_14_gram3 box20212_14_gram4
private theorem box20212_14_gram2_checked : box20212_14_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_14_gram2_run box20212_14_gram2_left_eq box20212_14_gram2_right_eq box20212_14_gram3_checked box20212_14_gram4_checked

private def box20212_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram1_right.bind (run row20212Orientation.signs 8 0x95629241219491439342926593412130))).map Grid.toRows)
private def box20212_14_gram9_run0 : Option (Grid 12) := box20212_14_gram9_run0Rows.map Grid.ofRows
private theorem box20212_14_gram9_run0_eq : (box20212_14_gram1_right.bind (run row20212Orientation.signs 8 0x95629241219491439342926593412130)) = box20212_14_gram9_run0 := by decide +kernel

private theorem box20212_14_gram9_run : box20212_14_gram1_right.bind (run row20212Orientation.signs 8 0x95629241219491439342926593412130) = box20212_14_gram9_run0 :=
  box20212_14_gram9_run0_eq

def box20212_14_gram9 : Tree 12 := .close 8 0x95629241219491439342926593412130
private theorem box20212_14_gram9_checked : box20212_14_gram9.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_14_gram9_run (by decide +kernel)

def box20212_14_gram1 : Tree 12 := .split 6 0x324042534321324021402130 5 6 (57843554066807) box20212_14_gram2 box20212_14_gram9
private theorem box20212_14_gram1_checked : box20212_14_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_14_gram1_run box20212_14_gram1_left_eq box20212_14_gram1_right_eq box20212_14_gram2_checked box20212_14_gram9_checked

private def box20212_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_14_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320))).map Grid.toRows)
private def box20212_14_gram10_run0 : Option (Grid 12) := box20212_14_gram10_run0Rows.map Grid.ofRows
private theorem box20212_14_gram10_run0_eq : (box20212_14_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320)) = box20212_14_gram10_run0 := by decide +kernel

private theorem box20212_14_gram10_run : box20212_14_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320) = box20212_14_gram10_run0 :=
  box20212_14_gram10_run0_eq

def box20212_14_gram10 : Tree 12 := .close 13 0x6483845364538643856286526452635243213240214021306320
private theorem box20212_14_gram10_checked : box20212_14_gram10.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_14_gram10_run (by decide +kernel)

def box20212_14_gram0 : Tree 12 := .split 44 0x8453425385438243659243213240213084534253605240514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130425332404321823021303210b695214021303210 5 6 (85810736180013) box20212_14_gram1 box20212_14_gram10
private theorem box20212_14_gram0_checked : box20212_14_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_14_start = true :=
  Tree.checkToFrom_split_eq box20212_14_gram0_run box20212_14_gram0_left_eq box20212_14_gram0_right_eq box20212_14_gram1_checked box20212_14_gram10_checked

def box20212_14 : CoherenceTree 12 := .box box20212_14_gram0

theorem box20212_14_checked : box20212_14.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box20212_14_gram0)
    box20212_14_start_eq box20212_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
