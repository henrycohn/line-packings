module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box218.Bounds

/-! # Motion replay on coherence interval 218
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box218_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram49_right.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351))).map Grid.toRows)
private def box218_gram61_run0 : Option (Grid 12) := box218_gram61_run0Rows.map Grid.ofRows
private theorem box218_gram61_run0_eq : (box218_gram49_right.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351)) = box218_gram61_run0 := by decide +kernel

private def box218_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram61_run0.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183))).map Grid.toRows)
private def box218_gram61_run8 : Option (Grid 12) := box218_gram61_run8Rows.map Grid.ofRows
private theorem box218_gram61_run8_eq : (box218_gram61_run0.bind (run (encodedSigns sides) 8 0x71546381753175908195918390838053819580959183)) = box218_gram61_run8 := by decide +kernel

private def box218_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram61_run8.bind (run (encodedSigns sides) 3 0x715463817531))).map Grid.toRows)
private def box218_gram61_run16 : Option (Grid 12) := box218_gram61_run16Rows.map Grid.ofRows
private theorem box218_gram61_run16_eq : (box218_gram61_run8.bind (run (encodedSigns sides) 3 0x715463817531)) = box218_gram61_run16 := by decide +kernel

private theorem box218_gram61_run : box218_gram49_right.bind (run (encodedSigns sides) 19 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351) = box218_gram61_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351 box218_gram61_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x71546381753175908195918390838053819580959183 box218_gram61_run8_eq (box218_gram61_run16_eq))

private def box218_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram61_run16 0 0 1 3 (49288809531448) false).map Grid.toRows)
private def box218_gram61_left : Option (Grid 12) := box218_gram61_leftRows.map Grid.ofRows
private theorem box218_gram61_left_eq : splitChild? (encodedSigns sides) box218_gram61_run16 0 0 1 3 (49288809531448) false = box218_gram61_left := by decide +kernel

private def box218_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram61_run16 0 0 1 3 (49288809531448) true).map Grid.toRows)
private def box218_gram61_right : Option (Grid 12) := box218_gram61_rightRows.map Grid.ofRows
private theorem box218_gram61_right_eq : splitChild? (encodedSigns sides) box218_gram61_run16 0 0 1 3 (49288809531448) true = box218_gram61_right := by decide +kernel

private def box218_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram61_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310))).map Grid.toRows)
private def box218_gram62_run0 : Option (Grid 12) := box218_gram62_run0Rows.map Grid.ofRows
private theorem box218_gram62_run0_eq : (box218_gram61_left.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310)) = box218_gram62_run0 := by decide +kernel

private def box218_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram62_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351))).map Grid.toRows)
private def box218_gram62_run8 : Option (Grid 12) := box218_gram62_run8Rows.map Grid.ofRows
private theorem box218_gram62_run8_eq : (box218_gram62_run0.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351)) = box218_gram62_run8 := by decide +kernel

private def box218_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram62_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154))).map Grid.toRows)
private def box218_gram62_run16 : Option (Grid 12) := box218_gram62_run16Rows.map Grid.ofRows
private theorem box218_gram62_run16_eq : (box218_gram62_run8.bind (run (encodedSigns sides) 8 0x8762863176313170731063a581957394a5747154)) = box218_gram62_run16 := by decide +kernel

private def box218_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram62_run16.bind (run (encodedSigns sides) 2 0x87628631))).map Grid.toRows)
private def box218_gram62_run24 : Option (Grid 12) := box218_gram62_run24Rows.map Grid.ofRows
private theorem box218_gram62_run24_eq : (box218_gram62_run16.bind (run (encodedSigns sides) 2 0x87628631)) = box218_gram62_run24 := by decide +kernel

private theorem box218_gram62_run : box218_gram61_left.bind (run (encodedSigns sides) 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310) = box218_gram62_run24 :=
  run_from_eq (encodedSigns sides) 8 18 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310 box218_gram62_run0_eq (run_from_eq (encodedSigns sides) 8 10 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351 box218_gram62_run8_eq (run_from_eq (encodedSigns sides) 8 2 0x8762863176313170731063a581957394a5747154 box218_gram62_run16_eq (box218_gram62_run24_eq)))

def box218_gram62 : Tree 12 := .close 26 0x8762863176313170731063a581957394a5747154879394739153a7437082638173514351a7318731753165318031a13073104310
private theorem box218_gram62_checked : box218_gram62.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram61_left = true :=
  Tree.checkToFrom_close_eq box218_gram62_run (by decide +kernel)

private def box218_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram61_right.bind (run (encodedSigns sides) 8 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a1868195739490839153a05380536081435150414031))).map Grid.toRows)
private def box218_gram63_run0 : Option (Grid 12) := box218_gram63_run0Rows.map Grid.ofRows
private theorem box218_gram63_run0_eq : (box218_gram61_right.bind (run (encodedSigns sides) 8 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a1868195739490839153a05380536081435150414031)) = box218_gram63_run0 := by decide +kernel

private def box218_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram63_run0.bind (run (encodedSigns sides) 8 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a18681957394))).map Grid.toRows)
private def box218_gram63_run8 : Option (Grid 12) := box218_gram63_run8Rows.map Grid.ofRows
private theorem box218_gram63_run8_eq : (box218_gram63_run0.bind (run (encodedSigns sides) 8 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a18681957394)) = box218_gram63_run8 := by decide +kernel

private def box218_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram63_run8.bind (run (encodedSigns sides) 8 0x7154a731a153a143753143a673a4715475317590a9506310))).map Grid.toRows)
private def box218_gram63_run16 : Option (Grid 12) := box218_gram63_run16Rows.map Grid.ofRows
private theorem box218_gram63_run16_eq : (box218_gram63_run8.bind (run (encodedSigns sides) 8 0x7154a731a153a143753143a673a4715475317590a9506310)) = box218_gram63_run16 := by decide +kernel

private def box218_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram63_run16.bind (run (encodedSigns sides) 4 0x7154a731a153a143))).map Grid.toRows)
private def box218_gram63_run24 : Option (Grid 12) := box218_gram63_run24Rows.map Grid.ofRows
private theorem box218_gram63_run24_eq : (box218_gram63_run16.bind (run (encodedSigns sides) 4 0x7154a731a153a143)) = box218_gram63_run24 := by decide +kernel

private theorem box218_gram63_run : box218_gram61_right.bind (run (encodedSigns sides) 28 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a1868195739490839153a05380536081435150414031) = box218_gram63_run24 :=
  run_from_eq (encodedSigns sides) 8 20 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a1868195739490839153a05380536081435150414031 box218_gram63_run0_eq (run_from_eq (encodedSigns sides) 8 12 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a18681957394 box218_gram63_run8_eq (run_from_eq (encodedSigns sides) 8 4 0x7154a731a153a143753143a673a4715475317590a9506310 box218_gram63_run16_eq (box218_gram63_run24_eq)))

private def box218_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram63_run24 0 0 3 5 (-81763459692069) false).map Grid.toRows)
private def box218_gram63_left : Option (Grid 12) := box218_gram63_leftRows.map Grid.ofRows
private theorem box218_gram63_left_eq : splitChild? (encodedSigns sides) box218_gram63_run24 0 0 3 5 (-81763459692069) false = box218_gram63_left := by decide +kernel

private def box218_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram63_run24 0 0 3 5 (-81763459692069) true).map Grid.toRows)
private def box218_gram63_right : Option (Grid 12) := box218_gram63_rightRows.map Grid.ofRows
private theorem box218_gram63_right_eq : splitChild? (encodedSigns sides) box218_gram63_run24 0 0 3 5 (-81763459692069) true = box218_gram63_right := by decide +kernel

private def box218_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram63_left.bind (run (encodedSigns sides) 8 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590819573a49083a8539853915380534351))).map Grid.toRows)
private def box218_gram64_run0 : Option (Grid 12) := box218_gram64_run0Rows.map Grid.ofRows
private theorem box218_gram64_run0_eq : (box218_gram63_left.bind (run (encodedSigns sides) 8 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590819573a49083a8539853915380534351)) = box218_gram64_run0 := by decide +kernel

private def box218_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram64_run0.bind (run (encodedSigns sides) 8 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590))).map Grid.toRows)
private def box218_gram64_run8 : Option (Grid 12) := box218_gram64_run8Rows.map Grid.ofRows
private theorem box218_gram64_run8_eq : (box218_gram64_run0.bind (run (encodedSigns sides) 8 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590)) = box218_gram64_run8 := by decide +kernel

private def box218_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram64_run8.bind (run (encodedSigns sides) 8 0xa57471548793708263816081a73187317531a1868195))).map Grid.toRows)
private def box218_gram64_run16 : Option (Grid 12) := box218_gram64_run16Rows.map Grid.ofRows
private theorem box218_gram64_run16_eq : (box218_gram64_run8.bind (run (encodedSigns sides) 8 0xa57471548793708263816081a73187317531a1868195)) = box218_gram64_run16 := by decide +kernel

private def box218_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram64_run16.bind (run (encodedSigns sides) 3 0xa57471548793))).map Grid.toRows)
private def box218_gram64_run24 : Option (Grid 12) := box218_gram64_run24Rows.map Grid.ofRows
private theorem box218_gram64_run24_eq : (box218_gram64_run16.bind (run (encodedSigns sides) 3 0xa57471548793)) = box218_gram64_run24 := by decide +kernel

private theorem box218_gram64_run : box218_gram63_left.bind (run (encodedSigns sides) 27 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590819573a49083a8539853915380534351) = box218_gram64_run24 :=
  run_from_eq (encodedSigns sides) 8 19 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590819573a49083a8539853915380534351 box218_gram64_run0_eq (run_from_eq (encodedSigns sides) 8 11 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590 box218_gram64_run8_eq (run_from_eq (encodedSigns sides) 8 3 0xa57471548793708263816081a73187317531a1868195 box218_gram64_run16_eq (box218_gram64_run24_eq)))

private def box218_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram64_run24 0 0 1 3 (59920026529482) false).map Grid.toRows)
private def box218_gram64_left : Option (Grid 12) := box218_gram64_leftRows.map Grid.ofRows
private theorem box218_gram64_left_eq : splitChild? (encodedSigns sides) box218_gram64_run24 0 0 1 3 (59920026529482) false = box218_gram64_left := by decide +kernel

private def box218_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box218_gram64_run24 0 0 1 3 (59920026529482) true).map Grid.toRows)
private def box218_gram64_right : Option (Grid 12) := box218_gram64_rightRows.map Grid.ofRows
private theorem box218_gram64_right_eq : splitChild? (encodedSigns sides) box218_gram64_run24 0 0 1 3 (59920026529482) true = box218_gram64_right := by decide +kernel

private def box218_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram64_left.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310))).map Grid.toRows)
private def box218_gram65_run0 : Option (Grid 12) := box218_gram65_run0Rows.map Grid.ofRows
private theorem box218_gram65_run0_eq : (box218_gram64_left.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310)) = box218_gram65_run0 := by decide +kernel

private def box218_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram65_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a9539153))).map Grid.toRows)
private def box218_gram65_run8 : Option (Grid 12) := box218_gram65_run8Rows.map Grid.ofRows
private theorem box218_gram65_run8_eq : (box218_gram65_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a186819563a4a893a9539153)) = box218_gram65_run8 := by decide +kernel

private def box218_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram65_run8.bind (run (encodedSigns sides) 3 0x51a4a563a143))).map Grid.toRows)
private def box218_gram65_run16 : Option (Grid 12) := box218_gram65_run16Rows.map Grid.ofRows
private theorem box218_gram65_run16_eq : (box218_gram65_run8.bind (run (encodedSigns sides) 3 0x51a4a563a143)) = box218_gram65_run16 := by decide +kernel

private theorem box218_gram65_run : box218_gram64_left.bind (run (encodedSigns sides) 19 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310) = box218_gram65_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310 box218_gram65_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x51a4a563a14363816531a186819563a4a893a9539153 box218_gram65_run8_eq (box218_gram65_run16_eq))

def box218_gram65 : Tree 12 := .close 19 0x51a4a563a14363816531a186819563a4a893a953915386724351873176316431917073106310
private theorem box218_gram65_checked : box218_gram65.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram64_left = true :=
  Tree.checkToFrom_close_eq box218_gram65_run (by decide +kernel)

private def box218_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram64_right.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a5747154a893a95391534351753164316310))).map Grid.toRows)
private def box218_gram66_run0 : Option (Grid 12) := box218_gram66_run0Rows.map Grid.ofRows
private theorem box218_gram66_run0_eq : (box218_gram64_right.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a5747154a893a95391534351753164316310)) = box218_gram66_run0 := by decide +kernel

private def box218_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram66_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a574))).map Grid.toRows)
private def box218_gram66_run8 : Option (Grid 12) := box218_gram66_run8Rows.map Grid.ofRows
private theorem box218_gram66_run8_eq : (box218_gram66_run0.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a574)) = box218_gram66_run8 := by decide +kernel

private def box218_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram66_run8.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a18663a486728731))).map Grid.toRows)
private def box218_gram66_run16 : Option (Grid 12) := box218_gram66_run16Rows.map Grid.ofRows
private theorem box218_gram66_run16_eq : (box218_gram66_run8.bind (run (encodedSigns sides) 8 0x51a4a563a14363816531a18663a486728731)) = box218_gram66_run16 := by decide +kernel

private def box218_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram66_run16.bind (run (encodedSigns sides) 1 0x51a4))).map Grid.toRows)
private def box218_gram66_run24 : Option (Grid 12) := box218_gram66_run24Rows.map Grid.ofRows
private theorem box218_gram66_run24_eq : (box218_gram66_run16.bind (run (encodedSigns sides) 1 0x51a4)) = box218_gram66_run24 := by decide +kernel

private theorem box218_gram66_run : box218_gram64_right.bind (run (encodedSigns sides) 25 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a5747154a893a95391534351753164316310) = box218_gram66_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a5747154a893a95391534351753164316310 box218_gram66_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a574 box218_gram66_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x51a4a563a14363816531a18663a486728731 box218_gram66_run16_eq (box218_gram66_run24_eq)))

def box218_gram66 : Tree 12 := .close 25 0x51a4a563a14363816531a18663a4867287317631643143a6819573a463a47394a5747154a893a95391534351753164316310
private theorem box218_gram66_checked : box218_gram66.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram64_right = true :=
  Tree.checkToFrom_close_eq box218_gram66_run (by decide +kernel)

def box218_gram64 : Tree 12 := .split 27 0xa57471548793708263816081a73187317531a186819573947154945175319170708287317590819573a49083a8539853915380534351 1 3 (59920026529482) box218_gram65 box218_gram66
private theorem box218_gram64_checked : box218_gram64.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram63_left = true :=
  Tree.checkToFrom_split_eq box218_gram64_run box218_gram64_left_eq box218_gram64_right_eq box218_gram65_checked box218_gram66_checked

private def box218_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram63_right.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531))).map Grid.toRows)
private def box218_gram67_run0 : Option (Grid 12) := box218_gram67_run0Rows.map Grid.ofRows
private theorem box218_gram67_run0_eq : (box218_gram63_right.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531)) = box218_gram67_run0 := by decide +kernel

private def box218_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram67_run0.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394))).map Grid.toRows)
private def box218_gram67_run8 : Option (Grid 12) := box218_gram67_run8Rows.map Grid.ofRows
private theorem box218_gram67_run8_eq : (box218_gram67_run0.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394)) = box218_gram67_run8 := by decide +kernel

private def box218_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram67_run8.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574a893a7939173a9538672873176317531))).map Grid.toRows)
private def box218_gram67_run16 : Option (Grid 12) := box218_gram67_run16Rows.map Grid.ofRows
private theorem box218_gram67_run16_eq : (box218_gram67_run8.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574a893a7939173a9538672873176317531)) = box218_gram67_run16 := by decide +kernel

private def box218_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram67_run16.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574))).map Grid.toRows)
private def box218_gram67_run24 : Option (Grid 12) := box218_gram67_run24Rows.map Grid.ofRows
private theorem box218_gram67_run24_eq : (box218_gram67_run16.bind (run (encodedSigns sides) 8 0xa154a5636351653165a8a18663a58195a574)) = box218_gram67_run24 := by decide +kernel

private def box218_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box218_gram67_run24.bind (run (encodedSigns sides) 1 0xa154))).map Grid.toRows)
private def box218_gram67_run32 : Option (Grid 12) := box218_gram67_run32Rows.map Grid.ofRows
private theorem box218_gram67_run32_eq : (box218_gram67_run24.bind (run (encodedSigns sides) 1 0xa154)) = box218_gram67_run32 := by decide +kernel

private theorem box218_gram67_run : box218_gram63_right.bind (run (encodedSigns sides) 33 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531) = box218_gram67_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531 box218_gram67_run0_eq (run_from_eq (encodedSigns sides) 8 17 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394 box218_gram67_run8_eq (run_from_eq (encodedSigns sides) 8 9 0xa154a5636351653165a8a18663a58195a574a893a7939173a9538672873176317531 box218_gram67_run16_eq (run_from_eq (encodedSigns sides) 8 1 0xa154a5636351653165a8a18663a58195a574 box218_gram67_run24_eq (box218_gram67_run32_eq))))

def box218_gram67 : Tree 12 := .close 33 0xa154a5636351653165a8a18663a58195a574a893a7939173a953867287317631753165317590631063a560a5819573a47394a5747154908391538053435175316531
private theorem box218_gram67_checked : box218_gram67.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram63_right = true :=
  Tree.checkToFrom_close_eq box218_gram67_run (by decide +kernel)

def box218_gram63 : Tree 12 := .split 28 0x7154a731a153a143753143a673a4715475317590a950631043a663816081a7316310a1868195739490839153a05380536081435150414031 3 5 (-81763459692069) box218_gram64 box218_gram67
private theorem box218_gram63_checked : box218_gram63.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram61_right = true :=
  Tree.checkToFrom_split_eq box218_gram63_run box218_gram63_left_eq box218_gram63_right_eq box218_gram64_checked box218_gram67_checked

def box218_gram61 : Tree 12 := .split 19 0x71546381753175908195918390838053819580959183a0535041403181957394918398534351 1 3 (49288809531448) box218_gram62 box218_gram63
theorem box218_gram61_checked : box218_gram61.checkToFrom (encodedSigns sides) (finish box218Bounds) box218_gram49_right = true :=
  Tree.checkToFrom_split_eq box218_gram61_run box218_gram61_left_eq box218_gram61_right_eq box218_gram62_checked box218_gram63_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
