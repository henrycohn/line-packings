module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box11.Bounds

/-! # Gram checks for row 21891 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram11_right.bind (run row21891Orientation.signs 28 0x732150217532813270325371827121303210813271328271a051823173215021213032108132827182312130321021303210a14221303210))).map Grid.toRows)
private def box21891_11_gram31_run0 : Option (Grid 12) := box21891_11_gram31_run0Rows.map Grid.ofRows
private theorem box21891_11_gram31_run0_eq : (box21891_11_gram11_right.bind (run row21891Orientation.signs 28 0x732150217532813270325371827121303210813271328271a051823173215021213032108132827182312130321021303210a14221303210)) = box21891_11_gram31_run0 := by decide +kernel

private theorem box21891_11_gram31_run : box21891_11_gram11_right.bind (run row21891Orientation.signs 28 0x732150217532813270325371827121303210813271328271a051823173215021213032108132827182312130321021303210a14221303210) = box21891_11_gram31_run0 :=
  box21891_11_gram31_run0_eq

private def box21891_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram31_run0 0 0 2 4 (-86318618300132) false).map Grid.toRows)
private def box21891_11_gram31_left : Option (Grid 12) := box21891_11_gram31_leftRows.map Grid.ofRows
private theorem box21891_11_gram31_left_eq : splitChild? row21891Orientation.signs box21891_11_gram31_run0 0 0 2 4 (-86318618300132) false = box21891_11_gram31_left := by decide +kernel

private def box21891_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram31_run0 0 0 2 4 (-86318618300132) true).map Grid.toRows)
private def box21891_11_gram31_right : Option (Grid 12) := box21891_11_gram31_rightRows.map Grid.ofRows
private theorem box21891_11_gram31_right_eq : splitChild? row21891Orientation.signs box21891_11_gram31_run0 0 0 2 4 (-86318618300132) true = box21891_11_gram31_right := by decide +kernel

private def box21891_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram31_left.bind (run row21891Orientation.signs 19 0xb6a9a940a960946060727042a0514031a321a25343727642a342a142a04280328271a3414321))).map Grid.toRows)
private def box21891_11_gram32_run0 : Option (Grid 12) := box21891_11_gram32_run0Rows.map Grid.ofRows
private theorem box21891_11_gram32_run0_eq : (box21891_11_gram31_left.bind (run row21891Orientation.signs 19 0xb6a9a940a960946060727042a0514031a321a25343727642a342a142a04280328271a3414321)) = box21891_11_gram32_run0 := by decide +kernel

private theorem box21891_11_gram32_run : box21891_11_gram31_left.bind (run row21891Orientation.signs 19 0xb6a9a940a960946060727042a0514031a321a25343727642a342a142a04280328271a3414321) = box21891_11_gram32_run0 :=
  box21891_11_gram32_run0_eq

private def box21891_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram32_run0 0 0 2 4 (-96455726282638) false).map Grid.toRows)
private def box21891_11_gram32_left : Option (Grid 12) := box21891_11_gram32_leftRows.map Grid.ofRows
private theorem box21891_11_gram32_left_eq : splitChild? row21891Orientation.signs box21891_11_gram32_run0 0 0 2 4 (-96455726282638) false = box21891_11_gram32_left := by decide +kernel

private def box21891_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram32_run0 0 0 2 4 (-96455726282638) true).map Grid.toRows)
private def box21891_11_gram32_right : Option (Grid 12) := box21891_11_gram32_rightRows.map Grid.ofRows
private theorem box21891_11_gram32_right_eq : splitChild? row21891Orientation.signs box21891_11_gram32_run0 0 0 2 4 (-96455726282638) true = box21891_11_gram32_right := by decide +kernel

private def box21891_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram32_left.bind (run row21891Orientation.signs 32 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4a6749163a25397627042a732a051a34140316190a960926091609210a6749163a753a25386726372437260727642a342a1426142a0427042a732a34140314321))).map Grid.toRows)
private def box21891_11_gram33_run0 : Option (Grid 12) := box21891_11_gram33_run0Rows.map Grid.ofRows
private theorem box21891_11_gram33_run0_eq : (box21891_11_gram32_left.bind (run row21891Orientation.signs 32 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4a6749163a25397627042a732a051a34140316190a960926091609210a6749163a753a25386726372437260727642a342a1426142a0427042a732a34140314321)) = box21891_11_gram33_run0 := by decide +kernel

private def box21891_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram33_run0.bind (run row21891Orientation.signs 29 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4))).map Grid.toRows)
private def box21891_11_gram33_run32 : Option (Grid 12) := box21891_11_gram33_run32Rows.map Grid.ofRows
private theorem box21891_11_gram33_run32_eq : (box21891_11_gram33_run0.bind (run row21891Orientation.signs 29 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4)) = box21891_11_gram33_run32 := by decide +kernel

private theorem box21891_11_gram33_run : box21891_11_gram32_left.bind (run row21891Orientation.signs 61 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4a6749163a25397627042a732a051a34140316190a960926091609210a6749163a753a25386726372437260727642a342a1426142a0427042a732a34140314321) = box21891_11_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4a6749163a25397627042a732a051a34140316190a960926091609210a6749163a753a25386726372437260727642a342a1426142a0427042a732a34140314321 box21891_11_gram33_run0_eq (box21891_11_gram33_run32_eq)

def box21891_11_gram33 : Tree 12 := .close 61 0xa064a6b0b69090baa0b6b0a6b08686939871b690a96098baa8b9b0a6a674b0839163b3a29762a7329871a8216190a96097609210b6a9b2a671a4a6749163a25397627042a732a051a34140316190a960926091609210a6749163a753a25386726372437260727642a342a1426142a0427042a732a34140314321
private theorem box21891_11_gram33_checked : box21891_11_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram33_run (by decide +kernel)

private def box21891_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram32_right.bind (run row21891Orientation.signs 9 0xb283b6a9a9409460b2a66072764270425432))).map Grid.toRows)
private def box21891_11_gram34_run0 : Option (Grid 12) := box21891_11_gram34_run0Rows.map Grid.ofRows
private theorem box21891_11_gram34_run0_eq : (box21891_11_gram32_right.bind (run row21891Orientation.signs 9 0xb283b6a9a9409460b2a66072764270425432)) = box21891_11_gram34_run0 := by decide +kernel

private theorem box21891_11_gram34_run : box21891_11_gram32_right.bind (run row21891Orientation.signs 9 0xb283b6a9a9409460b2a66072764270425432) = box21891_11_gram34_run0 :=
  box21891_11_gram34_run0_eq

private def box21891_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram34_run0 0 0 1 2 (95201045921563) false).map Grid.toRows)
private def box21891_11_gram34_left : Option (Grid 12) := box21891_11_gram34_leftRows.map Grid.ofRows
private theorem box21891_11_gram34_left_eq : splitChild? row21891Orientation.signs box21891_11_gram34_run0 0 0 1 2 (95201045921563) false = box21891_11_gram34_left := by decide +kernel

private def box21891_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram34_run0 0 0 1 2 (95201045921563) true).map Grid.toRows)
private def box21891_11_gram34_right : Option (Grid 12) := box21891_11_gram34_rightRows.map Grid.ofRows
private theorem box21891_11_gram34_right_eq : splitChild? row21891Orientation.signs box21891_11_gram34_run0 0 0 1 2 (95201045921563) true = box21891_11_gram34_right := by decide +kernel

private def box21891_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram34_left.bind (run row21891Orientation.signs 32 0x81328032b2a6b283b3a28271b6a9b2a6a940b6a9a674a732a9609460a940a754a753a2536172a34275328132a0518531823140315421a32173215321432150213210))).map Grid.toRows)
private def box21891_11_gram35_run0 : Option (Grid 12) := box21891_11_gram35_run0Rows.map Grid.ofRows
private theorem box21891_11_gram35_run0_eq : (box21891_11_gram34_left.bind (run row21891Orientation.signs 32 0x81328032b2a6b283b3a28271b6a9b2a6a940b6a9a674a732a9609460a940a754a753a2536172a34275328132a0518531823140315421a32173215321432150213210)) = box21891_11_gram35_run0 := by decide +kernel

private def box21891_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram35_run0.bind (run row21891Orientation.signs 1 0x8132))).map Grid.toRows)
private def box21891_11_gram35_run32 : Option (Grid 12) := box21891_11_gram35_run32Rows.map Grid.ofRows
private theorem box21891_11_gram35_run32_eq : (box21891_11_gram35_run0.bind (run row21891Orientation.signs 1 0x8132)) = box21891_11_gram35_run32 := by decide +kernel

private theorem box21891_11_gram35_run : box21891_11_gram34_left.bind (run row21891Orientation.signs 33 0x81328032b2a6b283b3a28271b6a9b2a6a940b6a9a674a732a9609460a940a754a753a2536172a34275328132a0518531823140315421a32173215321432150213210) = box21891_11_gram35_run32 :=
  run_from_eq row21891Orientation.signs 32 1 0x81328032b2a6b283b3a28271b6a9b2a6a940b6a9a674a732a9609460a940a754a753a2536172a34275328132a0518531823140315421a32173215321432150213210 box21891_11_gram35_run0_eq (box21891_11_gram35_run32_eq)

private def box21891_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram35_run32 0 0 2 4 (-91387172291385) false).map Grid.toRows)
private def box21891_11_gram35_left : Option (Grid 12) := box21891_11_gram35_leftRows.map Grid.ofRows
private theorem box21891_11_gram35_left_eq : splitChild? row21891Orientation.signs box21891_11_gram35_run32 0 0 2 4 (-91387172291385) false = box21891_11_gram35_left := by decide +kernel

private def box21891_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram35_run32 0 0 2 4 (-91387172291385) true).map Grid.toRows)
private def box21891_11_gram35_right : Option (Grid 12) := box21891_11_gram35_rightRows.map Grid.ofRows
private theorem box21891_11_gram35_right_eq : splitChild? row21891Orientation.signs box21891_11_gram35_run32 0 0 2 4 (-91387172291385) true = box21891_11_gram35_right := by decide +kernel

private def box21891_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram35_left.bind (run row21891Orientation.signs 30 0x40a884a7a8b6a0b680b6b0a6b0868671a051a821b690b0a6b0868475a6747164a754b083a253b3a2867260727642a342a14261427042a34154214321))).map Grid.toRows)
private def box21891_11_gram36_run0 : Option (Grid 12) := box21891_11_gram36_run0Rows.map Grid.ofRows
private theorem box21891_11_gram36_run0_eq : (box21891_11_gram35_left.bind (run row21891Orientation.signs 30 0x40a884a7a8b6a0b680b6b0a6b0868671a051a821b690b0a6b0868475a6747164a754b083a253b3a2867260727642a342a14261427042a34154214321)) = box21891_11_gram36_run0 := by decide +kernel

private theorem box21891_11_gram36_run : box21891_11_gram35_left.bind (run row21891Orientation.signs 30 0x40a884a7a8b6a0b680b6b0a6b0868671a051a821b690b0a6b0868475a6747164a754b083a253b3a2867260727642a342a14261427042a34154214321) = box21891_11_gram36_run0 :=
  box21891_11_gram36_run0_eq

def box21891_11_gram36 : Tree 12 := .close 30 0x40a884a7a8b6a0b680b6b0a6b0868671a051a821b690b0a6b0868475a6747164a754b083a253b3a2867260727642a342a14261427042a34154214321
private theorem box21891_11_gram36_checked : box21891_11_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram36_run (by decide +kernel)

private def box21891_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram35_right.bind (run row21891Orientation.signs 32 0x60baa6b9b6a9a9b860b8b6a8a8b6b0a6b086a674a732987186719761a051a821b690a960b0a6a674a754a154a054b0839163a253b3a28672637260727642a342714261427042a341403154214321))).map Grid.toRows)
private def box21891_11_gram37_run0 : Option (Grid 12) := box21891_11_gram37_run0Rows.map Grid.ofRows
private theorem box21891_11_gram37_run0_eq : (box21891_11_gram35_right.bind (run row21891Orientation.signs 32 0x60baa6b9b6a9a9b860b8b6a8a8b6b0a6b086a674a732987186719761a051a821b690a960b0a6a674a754a154a054b0839163a253b3a28672637260727642a342714261427042a341403154214321)) = box21891_11_gram37_run0 := by decide +kernel

private def box21891_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram37_run0.bind (run row21891Orientation.signs 7 0x60baa6b9b6a9a9b860b8b6a8a8b6))).map Grid.toRows)
private def box21891_11_gram37_run32 : Option (Grid 12) := box21891_11_gram37_run32Rows.map Grid.ofRows
private theorem box21891_11_gram37_run32_eq : (box21891_11_gram37_run0.bind (run row21891Orientation.signs 7 0x60baa6b9b6a9a9b860b8b6a8a8b6)) = box21891_11_gram37_run32 := by decide +kernel

private theorem box21891_11_gram37_run : box21891_11_gram35_right.bind (run row21891Orientation.signs 39 0x60baa6b9b6a9a9b860b8b6a8a8b6b0a6b086a674a732987186719761a051a821b690a960b0a6a674a754a154a054b0839163a253b3a28672637260727642a342714261427042a341403154214321) = box21891_11_gram37_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0x60baa6b9b6a9a9b860b8b6a8a8b6b0a6b086a674a732987186719761a051a821b690a960b0a6a674a754a154a054b0839163a253b3a28672637260727642a342714261427042a341403154214321 box21891_11_gram37_run0_eq (box21891_11_gram37_run32_eq)

def box21891_11_gram37 : Tree 12 := .close 39 0x60baa6b9b6a9a9b860b8b6a8a8b6b0a6b086a674a732987186719761a051a821b690a960b0a6a674a754a154a054b0839163a253b3a28672637260727642a342714261427042a341403154214321
private theorem box21891_11_gram37_checked : box21891_11_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram37_run (by decide +kernel)

def box21891_11_gram35 : Tree 12 := .split 33 0x81328032b2a6b283b3a28271b6a9b2a6a940b6a9a674a732a9609460a940a754a753a2536172a34275328132a0518531823140315421a32173215321432150213210 2 4 (-91387172291385) box21891_11_gram36 box21891_11_gram37
private theorem box21891_11_gram35_checked : box21891_11_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram35_run box21891_11_gram35_left_eq box21891_11_gram35_right_eq box21891_11_gram36_checked box21891_11_gram37_checked

private def box21891_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram34_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690a9603210b2a6b0a6b086a674b083a753b3a286726072a342a1427042a73275328132803270328271a251a051a3418231a3217321532143215021402121303210))).map Grid.toRows)
private def box21891_11_gram38_run0 : Option (Grid 12) := box21891_11_gram38_run0Rows.map Grid.ofRows
private theorem box21891_11_gram38_run0_eq : (box21891_11_gram34_right.bind (run row21891Orientation.signs 32 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690a9603210b2a6b0a6b086a674b083a753b3a286726072a342a1427042a73275328132803270328271a251a051a3418231a3217321532143215021402121303210)) = box21891_11_gram38_run0 := by decide +kernel

private def box21891_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram38_run0.bind (run row21891Orientation.signs 15 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690))).map Grid.toRows)
private def box21891_11_gram38_run32 : Option (Grid 12) := box21891_11_gram38_run32Rows.map Grid.ofRows
private theorem box21891_11_gram38_run32_eq : (box21891_11_gram38_run0.bind (run row21891Orientation.signs 15 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690)) = box21891_11_gram38_run32 := by decide +kernel

private theorem box21891_11_gram38_run : box21891_11_gram34_right.bind (run row21891Orientation.signs 47 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690a9603210b2a6b0a6b086a674b083a753b3a286726072a342a1427042a73275328132803270328271a251a051a3418231a3217321532143215021402121303210) = box21891_11_gram38_run32 :=
  run_from_eq row21891Orientation.signs 32 15 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690a9603210b2a6b0a6b086a674b083a753b3a286726072a342a1427042a73275328132803270328271a251a051a3418231a3217321532143215021402121303210 box21891_11_gram38_run0_eq (box21891_11_gram38_run32_eq)

def box21891_11_gram38 : Tree 12 := .close 47 0xb4a0b490946090baa0b9b0a6b086b083b3a286728271a05182314031b690a9603210b2a6b0a6b086a674b083a753b3a286726072a342a1427042a73275328132803270328271a251a051a3418231a3217321532143215021402121303210
private theorem box21891_11_gram38_checked : box21891_11_gram38.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram38_run (by decide +kernel)

def box21891_11_gram34 : Tree 12 := .split 9 0xb283b6a9a9409460b2a66072764270425432 1 2 (95201045921563) box21891_11_gram35 box21891_11_gram38
private theorem box21891_11_gram34_checked : box21891_11_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram34_run box21891_11_gram34_left_eq box21891_11_gram34_right_eq box21891_11_gram35_checked box21891_11_gram38_checked

def box21891_11_gram32 : Tree 12 := .split 19 0xb6a9a940a960946060727042a0514031a321a25343727642a342a142a04280328271a3414321 2 4 (-96455726282638) box21891_11_gram33 box21891_11_gram34
private theorem box21891_11_gram32_checked : box21891_11_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram32_run box21891_11_gram32_left_eq box21891_11_gram32_right_eq box21891_11_gram33_checked box21891_11_gram34_checked

private def box21891_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram31_right.bind (run row21891Orientation.signs 3 0x543282714321))).map Grid.toRows)
private def box21891_11_gram39_run0 : Option (Grid 12) := box21891_11_gram39_run0Rows.map Grid.ofRows
private theorem box21891_11_gram39_run0_eq : (box21891_11_gram31_right.bind (run row21891Orientation.signs 3 0x543282714321)) = box21891_11_gram39_run0 := by decide +kernel

private theorem box21891_11_gram39_run : box21891_11_gram31_right.bind (run row21891Orientation.signs 3 0x543282714321) = box21891_11_gram39_run0 :=
  box21891_11_gram39_run0_eq

private def box21891_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram39_run0 0 0 2 4 (-76181510317627) false).map Grid.toRows)
private def box21891_11_gram39_left : Option (Grid 12) := box21891_11_gram39_leftRows.map Grid.ofRows
private theorem box21891_11_gram39_left_eq : splitChild? row21891Orientation.signs box21891_11_gram39_run0 0 0 2 4 (-76181510317627) false = box21891_11_gram39_left := by decide +kernel

private def box21891_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram39_run0 0 0 2 4 (-76181510317627) true).map Grid.toRows)
private def box21891_11_gram39_right : Option (Grid 12) := box21891_11_gram39_rightRows.map Grid.ofRows
private theorem box21891_11_gram39_right_eq : splitChild? row21891Orientation.signs box21891_11_gram39_run0 0 0 2 4 (-76181510317627) true = box21891_11_gram39_right := by decide +kernel

private def box21891_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram39_left.bind (run row21891Orientation.signs 10 0xb6a9a940946060727642a142a042704240314321))).map Grid.toRows)
private def box21891_11_gram40_run0 : Option (Grid 12) := box21891_11_gram40_run0Rows.map Grid.ofRows
private theorem box21891_11_gram40_run0_eq : (box21891_11_gram39_left.bind (run row21891Orientation.signs 10 0xb6a9a940946060727642a142a042704240314321)) = box21891_11_gram40_run0 := by decide +kernel

private theorem box21891_11_gram40_run : box21891_11_gram39_left.bind (run row21891Orientation.signs 10 0xb6a9a940946060727642a142a042704240314321) = box21891_11_gram40_run0 :=
  box21891_11_gram40_run0_eq

private def box21891_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram40_run0 0 0 1 2 (95201045921563) false).map Grid.toRows)
private def box21891_11_gram40_left : Option (Grid 12) := box21891_11_gram40_leftRows.map Grid.ofRows
private theorem box21891_11_gram40_left_eq : splitChild? row21891Orientation.signs box21891_11_gram40_run0 0 0 1 2 (95201045921563) false = box21891_11_gram40_left := by decide +kernel

private def box21891_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram40_run0 0 0 1 2 (95201045921563) true).map Grid.toRows)
private def box21891_11_gram40_right : Option (Grid 12) := box21891_11_gram40_rightRows.map Grid.ofRows
private theorem box21891_11_gram40_right_eq : splitChild? row21891Orientation.signs box21891_11_gram40_run0 0 0 1 2 (95201045921563) true = box21891_11_gram40_right := by decide +kernel

private def box21891_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram40_left.bind (run row21891Orientation.signs 32 0xb283b3a2813280328271b6a9b283b3a2a73281328271a940b283a253753281328271a0519460b296a354a154924390436172a3428132a341853182314031542173215321432150213210))).map Grid.toRows)
private def box21891_11_gram41_run0 : Option (Grid 12) := box21891_11_gram41_run0Rows.map Grid.ofRows
private theorem box21891_11_gram41_run0_eq : (box21891_11_gram40_left.bind (run row21891Orientation.signs 32 0xb283b3a2813280328271b6a9b283b3a2a73281328271a940b283a253753281328271a0519460b296a354a154924390436172a3428132a341853182314031542173215321432150213210)) = box21891_11_gram41_run0 := by decide +kernel

private def box21891_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram41_run0.bind (run row21891Orientation.signs 5 0xb283b3a2813280328271))).map Grid.toRows)
private def box21891_11_gram41_run32 : Option (Grid 12) := box21891_11_gram41_run32Rows.map Grid.ofRows
private theorem box21891_11_gram41_run32_eq : (box21891_11_gram41_run0.bind (run row21891Orientation.signs 5 0xb283b3a2813280328271)) = box21891_11_gram41_run32 := by decide +kernel

private theorem box21891_11_gram41_run : box21891_11_gram40_left.bind (run row21891Orientation.signs 37 0xb283b3a2813280328271b6a9b283b3a2a73281328271a940b283a253753281328271a0519460b296a354a154924390436172a3428132a341853182314031542173215321432150213210) = box21891_11_gram41_run32 :=
  run_from_eq row21891Orientation.signs 32 5 0xb283b3a2813280328271b6a9b283b3a2a73281328271a940b283a253753281328271a0519460b296a354a154924390436172a3428132a341853182314031542173215321432150213210 box21891_11_gram41_run0_eq (box21891_11_gram41_run32_eq)

private def box21891_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram41_run32 0 0 2 4 (-81250064308880) false).map Grid.toRows)
private def box21891_11_gram41_left : Option (Grid 12) := box21891_11_gram41_leftRows.map Grid.ofRows
private theorem box21891_11_gram41_left_eq : splitChild? row21891Orientation.signs box21891_11_gram41_run32 0 0 2 4 (-81250064308880) false = box21891_11_gram41_left := by decide +kernel

private def box21891_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram41_run32 0 0 2 4 (-81250064308880) true).map Grid.toRows)
private def box21891_11_gram41_right : Option (Grid 12) := box21891_11_gram41_rightRows.map Grid.ofRows
private theorem box21891_11_gram41_right_eq : splitChild? row21891Orientation.signs box21891_11_gram41_run32 0 0 2 4 (-81250064308880) true = box21891_11_gram41_right := by decide +kernel

private def box21891_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram41_left.bind (run row21891Orientation.signs 32 0xba90a960a64090baa0b9a9b6b0a6b0868671a051b690a960a640b0a6b065a674a754a154a054b583b0839043b3a286726572607276426542a342a14271426142a04270428571a341403154214321))).map Grid.toRows)
private def box21891_11_gram42_run0 : Option (Grid 12) := box21891_11_gram42_run0Rows.map Grid.ofRows
private theorem box21891_11_gram42_run0_eq : (box21891_11_gram41_left.bind (run row21891Orientation.signs 32 0xba90a960a64090baa0b9a9b6b0a6b0868671a051b690a960a640b0a6b065a674a754a154a054b583b0839043b3a286726572607276426542a342a14271426142a04270428571a341403154214321)) = box21891_11_gram42_run0 := by decide +kernel

private def box21891_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram42_run0.bind (run row21891Orientation.signs 7 0xba90a960a64090baa0b9a9b6b0a6))).map Grid.toRows)
private def box21891_11_gram42_run32 : Option (Grid 12) := box21891_11_gram42_run32Rows.map Grid.ofRows
private theorem box21891_11_gram42_run32_eq : (box21891_11_gram42_run0.bind (run row21891Orientation.signs 7 0xba90a960a64090baa0b9a9b6b0a6)) = box21891_11_gram42_run32 := by decide +kernel

private theorem box21891_11_gram42_run : box21891_11_gram41_left.bind (run row21891Orientation.signs 39 0xba90a960a64090baa0b9a9b6b0a6b0868671a051b690a960a640b0a6b065a674a754a154a054b583b0839043b3a286726572607276426542a342a14271426142a04270428571a341403154214321) = box21891_11_gram42_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0xba90a960a64090baa0b9a9b6b0a6b0868671a051b690a960a640b0a6b065a674a754a154a054b583b0839043b3a286726572607276426542a342a14271426142a04270428571a341403154214321 box21891_11_gram42_run0_eq (box21891_11_gram42_run32_eq)

def box21891_11_gram42 : Tree 12 := .close 39 0xba90a960a64090baa0b9a9b6b0a6b0868671a051b690a960a640b0a6b065a674a754a154a054b583b0839043b3a286726572607276426542a342a14271426142a04270428571a341403154214321
private theorem box21891_11_gram42_checked : box21891_11_gram42.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram42_run (by decide +kernel)

private def box21891_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram41_right.bind (run row21891Orientation.signs 32 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b5839043b3a286718571a051a341b6909460a940a640b065a154a054b583b0839043b3a286726572607276426542a34271426142a042704285714051a34154214321))).map Grid.toRows)
private def box21891_11_gram43_run0 : Option (Grid 12) := box21891_11_gram43_run0Rows.map Grid.ofRows
private theorem box21891_11_gram43_run0_eq : (box21891_11_gram41_right.bind (run row21891Orientation.signs 32 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b5839043b3a286718571a051a341b6909460a940a640b065a154a054b583b0839043b3a286726572607276426542a34271426142a042704285714051a34154214321)) = box21891_11_gram43_run0 := by decide +kernel

private def box21891_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram43_run0.bind (run row21891Orientation.signs 19 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b583))).map Grid.toRows)
private def box21891_11_gram43_run32 : Option (Grid 12) := box21891_11_gram43_run32Rows.map Grid.ofRows
private theorem box21891_11_gram43_run32_eq : (box21891_11_gram43_run0.bind (run row21891Orientation.signs 19 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b583)) = box21891_11_gram43_run32 := by decide +kernel

private theorem box21891_11_gram43_run : box21891_11_gram41_right.bind (run row21891Orientation.signs 51 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b5839043b3a286718571a051a341b6909460a940a640b065a154a054b583b0839043b3a286726572607276426542a34271426142a042704285714051a34154214321) = box21891_11_gram43_run32 :=
  run_from_eq row21891Orientation.signs 32 19 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b5839043b3a286718571a051a341b6909460a940a640b065a154a054b583b0839043b3a286726572607276426542a34271426142a042704285714051a34154214321 box21891_11_gram43_run0_eq (box21891_11_gram43_run32_eq)

def box21891_11_gram43 : Tree 12 := .close 51 0xb294b274b76492649243b78194b0b4a0b690b4909460a0b9a9b6b1a6b0a6b186b086b1a5b5839043b3a286718571a051a341b6909460a940a640b065a154a054b583b0839043b3a286726572607276426542a34271426142a042704285714051a34154214321
private theorem box21891_11_gram43_checked : box21891_11_gram43.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram43_run (by decide +kernel)

def box21891_11_gram41 : Tree 12 := .split 37 0xb283b3a2813280328271b6a9b283b3a2a73281328271a940b283a253753281328271a0519460b296a354a154924390436172a3428132a341853182314031542173215321432150213210 2 4 (-81250064308880) box21891_11_gram42 box21891_11_gram43
private theorem box21891_11_gram41_checked : box21891_11_gram41.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram41_run box21891_11_gram41_left_eq box21891_11_gram41_right_eq box21891_11_gram42_checked box21891_11_gram43_checked

private def box21891_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram40_right.bind (run row21891Orientation.signs 32 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532813271327032827182314031852154217321532143218021502121303210b2a67385b2838273a253a342a14281328271a3418531823173215321432121303210))).map Grid.toRows)
private def box21891_11_gram44_run0 : Option (Grid 12) := box21891_11_gram44_run0Rows.map Grid.ofRows
private theorem box21891_11_gram44_run0_eq : (box21891_11_gram40_right.bind (run row21891Orientation.signs 32 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532813271327032827182314031852154217321532143218021502121303210b2a67385b2838273a253a342a14281328271a3418531823173215321432121303210)) = box21891_11_gram44_run0 := by decide +kernel

private def box21891_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram44_run0.bind (run row21891Orientation.signs 32 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532))).map Grid.toRows)
private def box21891_11_gram44_run32 : Option (Grid 12) := box21891_11_gram44_run32Rows.map Grid.ofRows
private theorem box21891_11_gram44_run32_eq : (box21891_11_gram44_run0.bind (run row21891Orientation.signs 32 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532)) = box21891_11_gram44_run32 := by decide +kernel

private def box21891_11_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram44_run32.bind (run row21891Orientation.signs 23 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210))).map Grid.toRows)
private def box21891_11_gram44_run64 : Option (Grid 12) := box21891_11_gram44_run64Rows.map Grid.ofRows
private theorem box21891_11_gram44_run64_eq : (box21891_11_gram44_run32.bind (run row21891Orientation.signs 23 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210)) = box21891_11_gram44_run64 := by decide +kernel

private theorem box21891_11_gram44_run : box21891_11_gram40_right.bind (run row21891Orientation.signs 87 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532813271327032827182314031852154217321532143218021502121303210b2a67385b2838273a253a342a14281328271a3418531823173215321432121303210) = box21891_11_gram44_run64 :=
  run_from_eq row21891Orientation.signs 32 55 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532813271327032827182314031852154217321532143218021502121303210b2a67385b2838273a253a342a14281328271a3418531823173215321432121303210 box21891_11_gram44_run0_eq (run_from_eq row21891Orientation.signs 32 23 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532 box21891_11_gram44_run32_eq (box21891_11_gram44_run64_eq))

def box21891_11_gram44 : Tree 12 := .close 87 0xb78585b4b7a4b5a4b583b3a28472a73275328432b7818571a34185215421732153214321b4a0b490946021303210b2a6b0a6b186b086b1a5b583a253b3a286728271a051a3418231b69021303210b065a674a754a154b583b283b083b3a2657260726542a3426142a73285327532813271327032827182314031852154217321532143218021502121303210b2a67385b2838273a253a342a14281328271a3418531823173215321432121303210
private theorem box21891_11_gram44_checked : box21891_11_gram44.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram44_run (by decide +kernel)

def box21891_11_gram40 : Tree 12 := .split 10 0xb6a9a940946060727642a142a042704240314321 1 2 (95201045921563) box21891_11_gram41 box21891_11_gram44
private theorem box21891_11_gram40_checked : box21891_11_gram40.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box21891_11_gram40_run box21891_11_gram40_left_eq box21891_11_gram40_right_eq box21891_11_gram41_checked box21891_11_gram44_checked

private def box21891_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram39_right.bind (run row21891Orientation.signs 13 0xb386b6a9a940946086726372617260727642a042704240515421))).map Grid.toRows)
private def box21891_11_gram45_run0 : Option (Grid 12) := box21891_11_gram45_run0Rows.map Grid.ofRows
private theorem box21891_11_gram45_run0_eq : (box21891_11_gram39_right.bind (run row21891Orientation.signs 13 0xb386b6a9a940946086726372617260727642a042704240515421)) = box21891_11_gram45_run0 := by decide +kernel

private theorem box21891_11_gram45_run : box21891_11_gram39_right.bind (run row21891Orientation.signs 13 0xb386b6a9a940946086726372617260727642a042704240515421) = box21891_11_gram45_run0 :=
  box21891_11_gram45_run0_eq

private def box21891_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram45_run0 0 0 1 2 (95201045921563) false).map Grid.toRows)
private def box21891_11_gram45_left : Option (Grid 12) := box21891_11_gram45_leftRows.map Grid.ofRows
private theorem box21891_11_gram45_left_eq : splitChild? row21891Orientation.signs box21891_11_gram45_run0 0 0 1 2 (95201045921563) false = box21891_11_gram45_left := by decide +kernel

private def box21891_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_11_gram45_run0 0 0 1 2 (95201045921563) true).map Grid.toRows)
private def box21891_11_gram45_right : Option (Grid 12) := box21891_11_gram45_rightRows.map Grid.ofRows
private theorem box21891_11_gram45_right_eq : splitChild? row21891Orientation.signs box21891_11_gram45_run0 0 0 1 2 (95201045921563) true = box21891_11_gram45_right := by decide +kernel

private def box21891_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram45_left.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a8609460a940a640a240b2968675a354a154a054b2839243904360726542a34271426142704285327532813280324051a34185318231542173215321432150213210))).map Grid.toRows)
private def box21891_11_gram46_run0 : Option (Grid 12) := box21891_11_gram46_run0Rows.map Grid.ofRows
private theorem box21891_11_gram46_run0_eq : (box21891_11_gram45_left.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a8609460a940a640a240b2968675a354a154a054b2839243904360726542a34271426142704285327532813280324051a34185318231542173215321432150213210)) = box21891_11_gram46_run0 := by decide +kernel

private def box21891_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram46_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a860))).map Grid.toRows)
private def box21891_11_gram46_run32 : Option (Grid 12) := box21891_11_gram46_run32Rows.map Grid.ofRows
private theorem box21891_11_gram46_run32_eq : (box21891_11_gram46_run0.bind (run row21891Orientation.signs 32 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a860)) = box21891_11_gram46_run32 := by decide +kernel

private def box21891_11_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram46_run32.bind (run row21891Orientation.signs 16 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b086))).map Grid.toRows)
private def box21891_11_gram46_run64 : Option (Grid 12) := box21891_11_gram46_run64Rows.map Grid.ofRows
private theorem box21891_11_gram46_run64_eq : (box21891_11_gram46_run32.bind (run row21891Orientation.signs 16 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b086)) = box21891_11_gram46_run64 := by decide +kernel

private theorem box21891_11_gram46_run : box21891_11_gram45_left.bind (run row21891Orientation.signs 80 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a8609460a940a640a240b2968675a354a154a054b2839243904360726542a34271426142704285327532813280324051a34185318231542173215321432150213210) = box21891_11_gram46_run64 :=
  run_from_eq row21891Orientation.signs 32 48 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a8609460a940a640a240b2968675a354a154a054b2839243904360726542a34271426142704285327532813280324051a34185318231542173215321432150213210 box21891_11_gram46_run0_eq (run_from_eq row21891Orientation.signs 32 16 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a860 box21891_11_gram46_run32_eq (box21891_11_gram46_run64_eq))

def box21891_11_gram46 : Tree 12 := .close 80 0x54a8a8b685b6b58686b5b5a4b4a0b690b490a860b460a640a0b9a9b6b0a6b0868675b0658493b583b083b3a284328032867185718271b69098609460a940a24098bab065b583b283b0839043b3a2657285328132867185718271a051a960a8609460a940a640a240b2968675a354a154a054b2839243904360726542a34271426142704285327532813280324051a34185318231542173215321432150213210
private theorem box21891_11_gram46_checked : box21891_11_gram46.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box21891_11_gram46_run (by decide +kernel)

private def box21891_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram45_right.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a34271426142704285327532843281327032a051405182315421a321732153214321502121303210b296a154b28385738273a2539243a342a1428032a341542173215321432121303210))).map Grid.toRows)
private def box21891_11_gram47_run0 : Option (Grid 12) := box21891_11_gram47_run0Rows.map Grid.ofRows
private theorem box21891_11_gram47_run0_eq : (box21891_11_gram45_right.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a34271426142704285327532843281327032a051405182315421a321732153214321502121303210b296a154b28385738273a2539243a342a1428032a341542173215321432121303210)) = box21891_11_gram47_run0 := by decide +kernel

private def box21891_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram47_run0.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a3427142614270428532))).map Grid.toRows)
private def box21891_11_gram47_run32 : Option (Grid 12) := box21891_11_gram47_run32Rows.map Grid.ofRows
private theorem box21891_11_gram47_run32_eq : (box21891_11_gram47_run0.bind (run row21891Orientation.signs 32 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a3427142614270428532)) = box21891_11_gram47_run32 := by decide +kernel

private def box21891_11_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_11_gram47_run32.bind (run row21891Orientation.signs 11 0x907697b5b78585b4b5a4b5839573b3a2b78185719761))).map Grid.toRows)
private def box21891_11_gram47_run64 : Option (Grid 12) := box21891_11_gram47_run64Rows.map Grid.ofRows
private theorem box21891_11_gram47_run64_eq : (box21891_11_gram47_run32.bind (run row21891Orientation.signs 11 0x907697b5b78585b4b5a4b5839573b3a2b78185719761)) = box21891_11_gram47_run64 := by decide +kernel

private theorem box21891_11_gram47_run : box21891_11_gram45_right.bind (run row21891Orientation.signs 75 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a34271426142704285327532843281327032a051405182315421a321732153214321502121303210b296a154b28385738273a2539243a342a1428032a341542173215321432121303210) = box21891_11_gram47_run64 :=
  run_from_eq row21891Orientation.signs 32 43 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a34271426142704285327532843281327032a051405182315421a321732153214321502121303210b296a154b28385738273a2539243a342a1428032a341542173215321432121303210 box21891_11_gram47_run0_eq (run_from_eq row21891Orientation.signs 32 11 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a3427142614270428532 box21891_11_gram47_run32_eq (box21891_11_gram47_run64_eq))

def box21891_11_gram47 : Tree 12 := .close 75 0x907697b5b78585b4b5a4b5839573b3a2b78185719761b72185215421a32173215321b4a0b490946021303210b1a57385b065a154b583b283b0839163a2539043b3a265728472637260726542a34271426142704285327532843281327032a051405182315421a321732153214321502121303210b296a154b28385738273a2539243a342a1428032a341542173215321432121303210
private theorem box21891_11_gram47_checked : box21891_11_gram47.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box21891_11_gram47_run (by decide +kernel)

def box21891_11_gram45 : Tree 12 := .split 13 0xb386b6a9a940946086726372617260727642a042704240515421 1 2 (95201045921563) box21891_11_gram46 box21891_11_gram47
private theorem box21891_11_gram45_checked : box21891_11_gram45.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram45_run box21891_11_gram45_left_eq box21891_11_gram45_right_eq box21891_11_gram46_checked box21891_11_gram47_checked

def box21891_11_gram39 : Tree 12 := .split 3 0x543282714321 2 4 (-76181510317627) box21891_11_gram40 box21891_11_gram45
private theorem box21891_11_gram39_checked : box21891_11_gram39.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram39_run box21891_11_gram39_left_eq box21891_11_gram39_right_eq box21891_11_gram40_checked box21891_11_gram45_checked

def box21891_11_gram31 : Tree 12 := .split 28 0x732150217532813270325371827121303210813271328271a051823173215021213032108132827182312130321021303210a14221303210 2 4 (-86318618300132) box21891_11_gram32 box21891_11_gram39
theorem box21891_11_gram31_checked : box21891_11_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_11_gram31_run box21891_11_gram31_left_eq box21891_11_gram31_right_eq box21891_11_gram32_checked box21891_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
