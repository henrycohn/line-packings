module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box20212_13_start : Option (Grid 12) := box20212_13_startRows.map Grid.ofRows
private theorem box20212_13_start_eq : (some (angleStart row20212Pattern row20212Cuts (208959985835573, 209329421742506))) = box20212_13_start := by decide +kernel

private def box20212_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_start.bind (run row20212Orientation.signs 32 0x4253854382434051432150213240213084534253432132402130432132402140213042536052405143215021324021304321324021404253405143215021213032404321823021303210b6956592ba71214021303210))).map Grid.toRows)
private def box20212_13_gram0_run0 : Option (Grid 12) := box20212_13_gram0_run0Rows.map Grid.ofRows
private theorem box20212_13_gram0_run0_eq : (box20212_13_start.bind (run row20212Orientation.signs 32 0x4253854382434051432150213240213084534253432132402130432132402140213042536052405143215021324021304321324021404253405143215021213032404321823021303210b6956592ba71214021303210)) = box20212_13_gram0_run0 := by decide +kernel

private def box20212_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram0_run0.bind (run row20212Orientation.signs 11 0x42538543824340514321502132402130845342534321))).map Grid.toRows)
private def box20212_13_gram0_run32 : Option (Grid 12) := box20212_13_gram0_run32Rows.map Grid.ofRows
private theorem box20212_13_gram0_run32_eq : (box20212_13_gram0_run0.bind (run row20212Orientation.signs 11 0x42538543824340514321502132402130845342534321)) = box20212_13_gram0_run32 := by decide +kernel

private theorem box20212_13_gram0_run : box20212_13_start.bind (run row20212Orientation.signs 43 0x4253854382434051432150213240213084534253432132402130432132402140213042536052405143215021324021304321324021404253405143215021213032404321823021303210b6956592ba71214021303210) = box20212_13_gram0_run32 :=
  run_from_eq row20212Orientation.signs 32 11 0x4253854382434051432150213240213084534253432132402130432132402140213042536052405143215021324021304321324021404253405143215021213032404321823021303210b6956592ba71214021303210 box20212_13_gram0_run0_eq (box20212_13_gram0_run32_eq)

private def box20212_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram0_run32 0 0 5 6 (85359315106576) false).map Grid.toRows)
private def box20212_13_gram0_left : Option (Grid 12) := box20212_13_gram0_leftRows.map Grid.ofRows
private theorem box20212_13_gram0_left_eq : splitChild? row20212Orientation.signs box20212_13_gram0_run32 0 0 5 6 (85359315106576) false = box20212_13_gram0_left := by decide +kernel

private def box20212_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram0_run32 0 0 5 6 (85359315106576) true).map Grid.toRows)
private def box20212_13_gram0_right : Option (Grid 12) := box20212_13_gram0_rightRows.map Grid.ofRows
private theorem box20212_13_gram0_right_eq : splitChild? row20212Orientation.signs box20212_13_gram0_run32 0 0 5 6 (85359315106576) true = box20212_13_gram0_right := by decide +kernel

private def box20212_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram0_left.bind (run row20212Orientation.signs 6 0x425340514321502132402130))).map Grid.toRows)
private def box20212_13_gram1_run0 : Option (Grid 12) := box20212_13_gram1_run0Rows.map Grid.ofRows
private theorem box20212_13_gram1_run0_eq : (box20212_13_gram0_left.bind (run row20212Orientation.signs 6 0x425340514321502132402130)) = box20212_13_gram1_run0 := by decide +kernel

private theorem box20212_13_gram1_run : box20212_13_gram0_left.bind (run row20212Orientation.signs 6 0x425340514321502132402130) = box20212_13_gram1_run0 :=
  box20212_13_gram1_run0_eq

private def box20212_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram1_run0 0 0 5 6 (57068838682643) false).map Grid.toRows)
private def box20212_13_gram1_left : Option (Grid 12) := box20212_13_gram1_leftRows.map Grid.ofRows
private theorem box20212_13_gram1_left_eq : splitChild? row20212Orientation.signs box20212_13_gram1_run0 0 0 5 6 (57068838682643) false = box20212_13_gram1_left := by decide +kernel

private def box20212_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram1_run0 0 0 5 6 (57068838682643) true).map Grid.toRows)
private def box20212_13_gram1_right : Option (Grid 12) := box20212_13_gram1_rightRows.map Grid.ofRows
private theorem box20212_13_gram1_right_eq : splitChild? row20212Orientation.signs box20212_13_gram1_run0 0 0 5 6 (57068838682643) true = box20212_13_gram1_right := by decide +kernel

private def box20212_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram1_left.bind (run row20212Orientation.signs 10 0x9143934292654051934143215021324021402130))).map Grid.toRows)
private def box20212_13_gram2_run0 : Option (Grid 12) := box20212_13_gram2_run0Rows.map Grid.ofRows
private theorem box20212_13_gram2_run0_eq : (box20212_13_gram1_left.bind (run row20212Orientation.signs 10 0x9143934292654051934143215021324021402130)) = box20212_13_gram2_run0 := by decide +kernel

private theorem box20212_13_gram2_run : box20212_13_gram1_left.bind (run row20212Orientation.signs 10 0x9143934292654051934143215021324021402130) = box20212_13_gram2_run0 :=
  box20212_13_gram2_run0_eq

private def box20212_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram2_run0 0 0 1 2 (83797566823147) false).map Grid.toRows)
private def box20212_13_gram2_left : Option (Grid 12) := box20212_13_gram2_leftRows.map Grid.ofRows
private theorem box20212_13_gram2_left_eq : splitChild? row20212Orientation.signs box20212_13_gram2_run0 0 0 1 2 (83797566823147) false = box20212_13_gram2_left := by decide +kernel

private def box20212_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram2_run0 0 0 1 2 (83797566823147) true).map Grid.toRows)
private def box20212_13_gram2_right : Option (Grid 12) := box20212_13_gram2_rightRows.map Grid.ofRows
private theorem box20212_13_gram2_right_eq : splitChild? row20212Orientation.signs box20212_13_gram2_run0 0 0 1 2 (83797566823147) true = box20212_13_gram2_right := by decide +kernel

private def box20212_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram2_left.bind (run row20212Orientation.signs 32 0x946164516490914090656194609491549054956260529042643263514051924143215021324021406398869593544253854391436152905293424051924153214321502132404210))).map Grid.toRows)
private def box20212_13_gram3_run0 : Option (Grid 12) := box20212_13_gram3_run0Rows.map Grid.ofRows
private theorem box20212_13_gram3_run0_eq : (box20212_13_gram2_left.bind (run row20212Orientation.signs 32 0x946164516490914090656194609491549054956260529042643263514051924143215021324021406398869593544253854391436152905293424051924153214321502132404210)) = box20212_13_gram3_run0 := by decide +kernel

private def box20212_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram3_run0.bind (run row20212Orientation.signs 4 0x9461645164909140))).map Grid.toRows)
private def box20212_13_gram3_run32 : Option (Grid 12) := box20212_13_gram3_run32Rows.map Grid.ofRows
private theorem box20212_13_gram3_run32_eq : (box20212_13_gram3_run0.bind (run row20212Orientation.signs 4 0x9461645164909140)) = box20212_13_gram3_run32 := by decide +kernel

private theorem box20212_13_gram3_run : box20212_13_gram2_left.bind (run row20212Orientation.signs 36 0x946164516490914090656194609491549054956260529042643263514051924143215021324021406398869593544253854391436152905293424051924153214321502132404210) = box20212_13_gram3_run32 :=
  run_from_eq row20212Orientation.signs 32 4 0x946164516490914090656194609491549054956260529042643263514051924143215021324021406398869593544253854391436152905293424051924153214321502132404210 box20212_13_gram3_run0_eq (box20212_13_gram3_run32_eq)

def box20212_13_gram3 : Tree 12 := .close 36 0x946164516490914090656194609491549054956260529042643263514051924143215021324021406398869593544253854391436152905293424051924153214321502132404210
private theorem box20212_13_gram3_checked : box20212_13_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_13_gram3_run (by decide +kernel)

private def box20212_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram2_right.bind (run row20212Orientation.signs 14 0x91439342324042534051934153214321502121303240405143215021))).map Grid.toRows)
private def box20212_13_gram4_run0 : Option (Grid 12) := box20212_13_gram4_run0Rows.map Grid.ofRows
private theorem box20212_13_gram4_run0_eq : (box20212_13_gram2_right.bind (run row20212Orientation.signs 14 0x91439342324042534051934153214321502121303240405143215021)) = box20212_13_gram4_run0 := by decide +kernel

private theorem box20212_13_gram4_run : box20212_13_gram2_right.bind (run row20212Orientation.signs 14 0x91439342324042534051934153214321502121303240405143215021) = box20212_13_gram4_run0 :=
  box20212_13_gram4_run0_eq

private def box20212_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram4_run0 0 0 5 6 (42923600470676) false).map Grid.toRows)
private def box20212_13_gram4_left : Option (Grid 12) := box20212_13_gram4_leftRows.map Grid.ofRows
private theorem box20212_13_gram4_left_eq : splitChild? row20212Orientation.signs box20212_13_gram4_run0 0 0 5 6 (42923600470676) false = box20212_13_gram4_left := by decide +kernel

private def box20212_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram4_run0 0 0 5 6 (42923600470676) true).map Grid.toRows)
private def box20212_13_gram4_right : Option (Grid 12) := box20212_13_gram4_rightRows.map Grid.ofRows
private theorem box20212_13_gram4_right_eq : splitChild? row20212Orientation.signs box20212_13_gram4_run0 0 0 5 6 (42923600470676) true = box20212_13_gram4_right := by decide +kernel

private def box20212_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram4_left.bind (run row20212Orientation.signs 32 0x8243849080438490a296906561949062904264326051924163959365916561946432632191a6639592656194725342536452635261526052a942934192415321432150212130))).map Grid.toRows)
private def box20212_13_gram5_run0 : Option (Grid 12) := box20212_13_gram5_run0Rows.map Grid.ofRows
private theorem box20212_13_gram5_run0_eq : (box20212_13_gram4_left.bind (run row20212Orientation.signs 32 0x8243849080438490a296906561949062904264326051924163959365916561946432632191a6639592656194725342536452635261526052a942934192415321432150212130)) = box20212_13_gram5_run0 := by decide +kernel

private def box20212_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram5_run0.bind (run row20212Orientation.signs 3 0x824384908043))).map Grid.toRows)
private def box20212_13_gram5_run32 : Option (Grid 12) := box20212_13_gram5_run32Rows.map Grid.ofRows
private theorem box20212_13_gram5_run32_eq : (box20212_13_gram5_run0.bind (run row20212Orientation.signs 3 0x824384908043)) = box20212_13_gram5_run32 := by decide +kernel

private theorem box20212_13_gram5_run : box20212_13_gram4_left.bind (run row20212Orientation.signs 35 0x8243849080438490a296906561949062904264326051924163959365916561946432632191a6639592656194725342536452635261526052a942934192415321432150212130) = box20212_13_gram5_run32 :=
  run_from_eq row20212Orientation.signs 32 3 0x8243849080438490a296906561949062904264326051924163959365916561946432632191a6639592656194725342536452635261526052a942934192415321432150212130 box20212_13_gram5_run0_eq (box20212_13_gram5_run32_eq)

private def box20212_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram5_run32 0 0 1 2 (95787418687110) false).map Grid.toRows)
private def box20212_13_gram5_left : Option (Grid 12) := box20212_13_gram5_leftRows.map Grid.ofRows
private theorem box20212_13_gram5_left_eq : splitChild? row20212Orientation.signs box20212_13_gram5_run32 0 0 1 2 (95787418687110) false = box20212_13_gram5_left := by decide +kernel

private def box20212_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_13_gram5_run32 0 0 1 2 (95787418687110) true).map Grid.toRows)
private def box20212_13_gram5_right : Option (Grid 12) := box20212_13_gram5_rightRows.map Grid.ofRows
private theorem box20212_13_gram5_right_eq : splitChild? row20212Orientation.signs box20212_13_gram5_run32 0 0 1 2 (95787418687110) true = box20212_13_gram5_right := by decide +kernel

private def box20212_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram5_left.bind (run row20212Orientation.signs 32 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a176a1b2a172a1a26192419041762163216021849063959365906561949354804384926152605291429042643272a1a26142514051924163215321432150213210))).map Grid.toRows)
private def box20212_13_gram6_run0 : Option (Grid 12) := box20212_13_gram6_run0Rows.map Grid.ofRows
private theorem box20212_13_gram6_run0_eq : (box20212_13_gram5_left.bind (run row20212Orientation.signs 32 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a176a1b2a172a1a26192419041762163216021849063959365906561949354804384926152605291429042643272a1a26142514051924163215321432150213210)) = box20212_13_gram6_run0 := by decide +kernel

private def box20212_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram6_run0.bind (run row20212Orientation.signs 32 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a1))).map Grid.toRows)
private def box20212_13_gram6_run32 : Option (Grid 12) := box20212_13_gram6_run32Rows.map Grid.ofRows
private theorem box20212_13_gram6_run32_eq : (box20212_13_gram6_run0.bind (run row20212Orientation.signs 32 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a1)) = box20212_13_gram6_run32 := by decide +kernel

private def box20212_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram6_run32.bind (run row20212Orientation.signs 10 0x729897a687b576b5b69572a47483756342538543))).map Grid.toRows)
private def box20212_13_gram6_run64 : Option (Grid 12) := box20212_13_gram6_run64Rows.map Grid.ofRows
private theorem box20212_13_gram6_run64_eq : (box20212_13_gram6_run32.bind (run row20212Orientation.signs 10 0x729897a687b576b5b69572a47483756342538543)) = box20212_13_gram6_run64 := by decide +kernel

private theorem box20212_13_gram6_run : box20212_13_gram5_left.bind (run row20212Orientation.signs 74 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a176a1b2a172a1a26192419041762163216021849063959365906561949354804384926152605291429042643272a1a26142514051924163215321432150213210) = box20212_13_gram6_run64 :=
  run_from_eq row20212Orientation.signs 32 42 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a176a1b2a172a1a26192419041762163216021849063959365906561949354804384926152605291429042643272a1a26142514051924163215321432150213210 box20212_13_gram6_run0_eq (run_from_eq row20212Orientation.signs 32 10 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a1 box20212_13_gram6_run32_eq (box20212_13_gram6_run64_eq))

def box20212_13_gram6 : Tree 12 := .close 74 0x729897a687b576b5b69572a474837563425385435362a9428742653272b176a1b2a172a1ba71a9617561a261742163218490b980b940b065a19461946094a964916471638243804395629062b052a9426432b6a176a1b2a172a1a26192419041762163216021849063959365906561949354804384926152605291429042643272a1a26142514051924163215321432150213210
private theorem box20212_13_gram6_checked : box20212_13_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box20212_13_gram6_run (by decide +kernel)

private def box20212_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram5_right.bind (run row20212Orientation.signs 32 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a96491648043906261526052a94264329241632143216021502184903240213032106395936590656194609493549042643242514051632153214321502121303210))).map Grid.toRows)
private def box20212_13_gram7_run0 : Option (Grid 12) := box20212_13_gram7_run0Rows.map Grid.ofRows
private theorem box20212_13_gram7_run0_eq : (box20212_13_gram5_right.bind (run row20212Orientation.signs 32 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a96491648043906261526052a94264329241632143216021502184903240213032106395936590656194609493549042643242514051632153214321502121303210)) = box20212_13_gram7_run0 := by decide +kernel

private def box20212_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram7_run0.bind (run row20212Orientation.signs 32 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a964))).map Grid.toRows)
private def box20212_13_gram7_run32 : Option (Grid 12) := box20212_13_gram7_run32Rows.map Grid.ofRows
private theorem box20212_13_gram7_run32_eq : (box20212_13_gram7_run0.bind (run row20212Orientation.signs 32 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a964)) = box20212_13_gram7_run32 := by decide +kernel

private def box20212_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram7_run32.bind (run row20212Orientation.signs 14 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a194))).map Grid.toRows)
private def box20212_13_gram7_run64 : Option (Grid 12) := box20212_13_gram7_run64Rows.map Grid.ofRows
private theorem box20212_13_gram7_run64_eq : (box20212_13_gram7_run32.bind (run row20212Orientation.signs 14 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a194)) = box20212_13_gram7_run64 := by decide +kernel

private theorem box20212_13_gram7_run : box20212_13_gram5_right.bind (run row20212Orientation.signs 78 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a96491648043906261526052a94264329241632143216021502184903240213032106395936590656194609493549042643242514051632153214321502121303210) = box20212_13_gram7_run64 :=
  run_from_eq row20212Orientation.signs 32 46 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a96491648043906261526052a94264329241632143216021502184903240213032106395936590656194609493549042643242514051632153214321502121303210 box20212_13_gram7_run0_eq (run_from_eq row20212Orientation.signs 32 14 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a964 box20212_13_gram7_run32_eq (box20212_13_gram7_run64_eq))

def box20212_13_gram7 : Tree 12 := .close 78 0x76b5b69575636532b6a176a1ba7163215321b98032402130b065a19461946094a96491647163804390626152b0526052a94265326432b6a176a1b2a1ba71a26142514051924190416321532143215021849032402130a1946194a96491648043906261526052a94264329241632143216021502184903240213032106395936590656194609493549042643242514051632153214321502121303210
private theorem box20212_13_gram7_checked : box20212_13_gram7.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box20212_13_gram7_run (by decide +kernel)

def box20212_13_gram5 : Tree 12 := .split 35 0x8243849080438490a296906561949062904264326051924163959365916561946432632191a6639592656194725342536452635261526052a942934192415321432150212130 1 2 (95787418687110) box20212_13_gram6 box20212_13_gram7
private theorem box20212_13_gram5_checked : box20212_13_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box20212_13_gram5_run box20212_13_gram5_left_eq box20212_13_gram5_right_eq box20212_13_gram6_checked box20212_13_gram7_checked

private def box20212_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram4_right.bind (run row20212Orientation.signs 6 0x312032959265935495629241))).map Grid.toRows)
private def box20212_13_gram8_run0 : Option (Grid 12) := box20212_13_gram8_run0Rows.map Grid.ofRows
private theorem box20212_13_gram8_run0_eq : (box20212_13_gram4_right.bind (run row20212Orientation.signs 6 0x312032959265935495629241)) = box20212_13_gram8_run0 := by decide +kernel

private theorem box20212_13_gram8_run : box20212_13_gram4_right.bind (run row20212Orientation.signs 6 0x312032959265935495629241) = box20212_13_gram8_run0 :=
  box20212_13_gram8_run0_eq

def box20212_13_gram8 : Tree 12 := .close 6 0x312032959265935495629241
private theorem box20212_13_gram8_checked : box20212_13_gram8.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box20212_13_gram8_run (by decide +kernel)

def box20212_13_gram4 : Tree 12 := .split 14 0x91439342324042534051934153214321502121303240405143215021 5 6 (42923600470676) box20212_13_gram5 box20212_13_gram8
private theorem box20212_13_gram4_checked : box20212_13_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box20212_13_gram4_run box20212_13_gram4_left_eq box20212_13_gram4_right_eq box20212_13_gram5_checked box20212_13_gram8_checked

def box20212_13_gram2 : Tree 12 := .split 10 0x9143934292654051934143215021324021402130 1 2 (83797566823147) box20212_13_gram3 box20212_13_gram4
private theorem box20212_13_gram2_checked : box20212_13_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_13_gram2_run box20212_13_gram2_left_eq box20212_13_gram2_right_eq box20212_13_gram3_checked box20212_13_gram4_checked

private def box20212_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram1_right.bind (run row20212Orientation.signs 6 0x956292412194914393429265))).map Grid.toRows)
private def box20212_13_gram9_run0 : Option (Grid 12) := box20212_13_gram9_run0Rows.map Grid.ofRows
private theorem box20212_13_gram9_run0_eq : (box20212_13_gram1_right.bind (run row20212Orientation.signs 6 0x956292412194914393429265)) = box20212_13_gram9_run0 := by decide +kernel

private theorem box20212_13_gram9_run : box20212_13_gram1_right.bind (run row20212Orientation.signs 6 0x956292412194914393429265) = box20212_13_gram9_run0 :=
  box20212_13_gram9_run0_eq

def box20212_13_gram9 : Tree 12 := .close 6 0x956292412194914393429265
private theorem box20212_13_gram9_checked : box20212_13_gram9.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_13_gram9_run (by decide +kernel)

def box20212_13_gram1 : Tree 12 := .split 6 0x425340514321502132402130 5 6 (57068838682643) box20212_13_gram2 box20212_13_gram9
private theorem box20212_13_gram1_checked : box20212_13_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_13_gram1_run box20212_13_gram1_left_eq box20212_13_gram1_right_eq box20212_13_gram2_checked box20212_13_gram9_checked

private def box20212_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_13_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320))).map Grid.toRows)
private def box20212_13_gram10_run0 : Option (Grid 12) := box20212_13_gram10_run0Rows.map Grid.ofRows
private theorem box20212_13_gram10_run0_eq : (box20212_13_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320)) = box20212_13_gram10_run0 := by decide +kernel

private theorem box20212_13_gram10_run : box20212_13_gram0_right.bind (run row20212Orientation.signs 13 0x6483845364538643856286526452635243213240214021306320) = box20212_13_gram10_run0 :=
  box20212_13_gram10_run0_eq

def box20212_13_gram10 : Tree 12 := .close 13 0x6483845364538643856286526452635243213240214021306320
private theorem box20212_13_gram10_checked : box20212_13_gram10.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_13_gram10_run (by decide +kernel)

def box20212_13_gram0 : Tree 12 := .split 43 0x4253854382434051432150213240213084534253432132402130432132402140213042536052405143215021324021304321324021404253405143215021213032404321823021303210b6956592ba71214021303210 5 6 (85359315106576) box20212_13_gram1 box20212_13_gram10
private theorem box20212_13_gram0_checked : box20212_13_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_13_start = true :=
  Tree.checkToFrom_split_eq box20212_13_gram0_run box20212_13_gram0_left_eq box20212_13_gram0_right_eq box20212_13_gram1_checked box20212_13_gram10_checked

def box20212_13 : CoherenceTree 12 := .box box20212_13_gram0

theorem box20212_13_checked : box20212_13.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box20212_13_gram0)
    box20212_13_start_eq box20212_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
