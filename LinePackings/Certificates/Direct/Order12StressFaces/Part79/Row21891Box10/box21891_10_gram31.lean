module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box10.Bounds

/-! # Gram checks for row 21891 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram11_right.bind (run row21891Orientation.signs 23 0x732150212130321043728132703253718271823121303210813271328271a051823121303210a142502121303210))).map Grid.toRows)
private def box21891_10_gram31_run0 : Option (Grid 12) := box21891_10_gram31_run0Rows.map Grid.ofRows
private theorem box21891_10_gram31_run0_eq : (box21891_10_gram11_right.bind (run row21891Orientation.signs 23 0x732150212130321043728132703253718271823121303210813271328271a051823121303210a142502121303210)) = box21891_10_gram31_run0 := by decide +kernel

private theorem box21891_10_gram31_run : box21891_10_gram11_right.bind (run row21891Orientation.signs 23 0x732150212130321043728132703253718271823121303210813271328271a051823121303210a142502121303210) = box21891_10_gram31_run0 :=
  box21891_10_gram31_run0_eq

private def box21891_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram31_run0 0 0 2 4 (-86068902480379) false).map Grid.toRows)
private def box21891_10_gram31_left : Option (Grid 12) := box21891_10_gram31_leftRows.map Grid.ofRows
private theorem box21891_10_gram31_left_eq : splitChild? row21891Orientation.signs box21891_10_gram31_run0 0 0 2 4 (-86068902480379) false = box21891_10_gram31_left := by decide +kernel

private def box21891_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram31_run0 0 0 2 4 (-86068902480379) true).map Grid.toRows)
private def box21891_10_gram31_right : Option (Grid 12) := box21891_10_gram31_rightRows.map Grid.ofRows
private theorem box21891_10_gram31_right_eq : splitChild? row21891Orientation.signs box21891_10_gram31_run0 0 0 2 4 (-86068902480379) true = box21891_10_gram31_right := by decide +kernel

private def box21891_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram31_left.bind (run row21891Orientation.signs 19 0xb6a9a940a051a321a9609460a25360727642a342a142a0427042813280328271a34140314321))).map Grid.toRows)
private def box21891_10_gram32_run0 : Option (Grid 12) := box21891_10_gram32_run0Rows.map Grid.ofRows
private theorem box21891_10_gram32_run0_eq : (box21891_10_gram31_left.bind (run row21891Orientation.signs 19 0xb6a9a940a051a321a9609460a25360727642a342a142a0427042813280328271a34140314321)) = box21891_10_gram32_run0 := by decide +kernel

private theorem box21891_10_gram32_run : box21891_10_gram31_left.bind (run row21891Orientation.signs 19 0xb6a9a940a051a321a9609460a25360727642a342a142a0427042813280328271a34140314321) = box21891_10_gram32_run0 :=
  box21891_10_gram32_run0_eq

private def box21891_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram32_run0 0 0 2 4 (-96346099749734) false).map Grid.toRows)
private def box21891_10_gram32_left : Option (Grid 12) := box21891_10_gram32_leftRows.map Grid.ofRows
private theorem box21891_10_gram32_left_eq : splitChild? row21891Orientation.signs box21891_10_gram32_run0 0 0 2 4 (-96346099749734) false = box21891_10_gram32_left := by decide +kernel

private def box21891_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram32_run0 0 0 2 4 (-96346099749734) true).map Grid.toRows)
private def box21891_10_gram32_right : Option (Grid 12) := box21891_10_gram32_rightRows.map Grid.ofRows
private theorem box21891_10_gram32_right_eq : splitChild? row21891Orientation.signs box21891_10_gram32_run0 0 0 2 4 (-96346099749734) true = box21891_10_gram32_right := by decide +kernel

private def box21891_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram32_left.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190a96097609210b6a9b2a671a4a674916397627042a732a0514031a8216190a960926092109163a25386726372437260727642a342a1426142a042704240314321))).map Grid.toRows)
private def box21891_10_gram33_run0 : Option (Grid 12) := box21891_10_gram33_run0Rows.map Grid.ofRows
private theorem box21891_10_gram33_run0_eq : (box21891_10_gram32_left.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190a96097609210b6a9b2a671a4a674916397627042a732a0514031a8216190a960926092109163a25386726372437260727642a342a1426142a042704240314321)) = box21891_10_gram33_run0 := by decide +kernel

private def box21891_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram33_run0.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190))).map Grid.toRows)
private def box21891_10_gram33_run32 : Option (Grid 12) := box21891_10_gram33_run32Rows.map Grid.ofRows
private theorem box21891_10_gram33_run32_eq : (box21891_10_gram33_run0.bind (run row21891Orientation.signs 32 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190)) = box21891_10_gram33_run32 := by decide +kernel

private theorem box21891_10_gram33_run : box21891_10_gram32_left.bind (run row21891Orientation.signs 64 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190a96097609210b6a9b2a671a4a674916397627042a732a0514031a8216190a960926092109163a25386726372437260727642a342a1426142a042704240314321) = box21891_10_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 32 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190a96097609210b6a9b2a671a4a674916397627042a732a0514031a8216190a960926092109163a25386726372437260727642a342a1426142a042704240314321 box21891_10_gram33_run0_eq (box21891_10_gram33_run32_eq)

def box21891_10_gram33 : Tree 12 := .close 64 0xb0a6b08686939871b690976098baa8b9b0a6b08671a4a6748693b0839083b3a2a73297819871a82198baa8b9b6a9b2a6b2839163a253b3a29762987153716190a96097609210b6a9b2a671a4a674916397627042a732a0514031a8216190a960926092109163a25386726372437260727642a342a1426142a042704240314321
private theorem box21891_10_gram33_checked : box21891_10_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram33_run (by decide +kernel)

private def box21891_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram32_right.bind (run row21891Orientation.signs 4 0x6072764270425432))).map Grid.toRows)
private def box21891_10_gram34_run0 : Option (Grid 12) := box21891_10_gram34_run0Rows.map Grid.ofRows
private theorem box21891_10_gram34_run0_eq : (box21891_10_gram32_right.bind (run row21891Orientation.signs 4 0x6072764270425432)) = box21891_10_gram34_run0 := by decide +kernel

private theorem box21891_10_gram34_run : box21891_10_gram32_right.bind (run row21891Orientation.signs 4 0x6072764270425432) = box21891_10_gram34_run0 :=
  box21891_10_gram34_run0_eq

private def box21891_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram34_run0 0 0 1 2 (94436543765619) false).map Grid.toRows)
private def box21891_10_gram34_left : Option (Grid 12) := box21891_10_gram34_leftRows.map Grid.ofRows
private theorem box21891_10_gram34_left_eq : splitChild? row21891Orientation.signs box21891_10_gram34_run0 0 0 1 2 (94436543765619) false = box21891_10_gram34_left := by decide +kernel

private def box21891_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram34_run0 0 0 1 2 (94436543765619) true).map Grid.toRows)
private def box21891_10_gram34_right : Option (Grid 12) := box21891_10_gram34_rightRows.map Grid.ofRows
private theorem box21891_10_gram34_right_eq : splitChild? row21891Orientation.signs box21891_10_gram34_run0 0 0 1 2 (94436543765619) true = box21891_10_gram34_right := by decide +kernel

private def box21891_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram34_left.bind (run row21891Orientation.signs 32 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761a821a9409240b6a9a674916397626142a73281328271a9609460a754a753a253924363726172a34271427532a051a34182314031542173215321432150213210))).map Grid.toRows)
private def box21891_10_gram35_run0 : Option (Grid 12) := box21891_10_gram35_run0Rows.map Grid.ofRows
private theorem box21891_10_gram35_run0_eq : (box21891_10_gram34_left.bind (run row21891Orientation.signs 32 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761a821a9409240b6a9a674916397626142a73281328271a9609460a754a753a253924363726172a34271427532a051a34182314031542173215321432150213210)) = box21891_10_gram35_run0 := by decide +kernel

private def box21891_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram35_run0.bind (run row21891Orientation.signs 23 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761))).map Grid.toRows)
private def box21891_10_gram35_run32 : Option (Grid 12) := box21891_10_gram35_run32Rows.map Grid.ofRows
private theorem box21891_10_gram35_run32_eq : (box21891_10_gram35_run0.bind (run row21891Orientation.signs 23 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761)) = box21891_10_gram35_run32 := by decide +kernel

private theorem box21891_10_gram35_run : box21891_10_gram34_left.bind (run row21891Orientation.signs 55 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761a821a9409240b6a9a674916397626142a73281328271a9609460a754a753a253924363726172a34271427532a051a34182314031542173215321432150213210) = box21891_10_gram35_run32 :=
  run_from_eq row21891Orientation.signs 32 23 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761a821a9409240b6a9a674916397626142a73281328271a9609460a754a753a253924363726172a34271427532a051a34182314031542173215321432150213210 box21891_10_gram35_run0_eq (box21891_10_gram35_run32_eq)

private def box21891_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram35_run32 0 0 2 4 (-91207501115057) false).map Grid.toRows)
private def box21891_10_gram35_left : Option (Grid 12) := box21891_10_gram35_leftRows.map Grid.ofRows
private theorem box21891_10_gram35_left_eq : splitChild? row21891Orientation.signs box21891_10_gram35_run32 0 0 2 4 (-91207501115057) false = box21891_10_gram35_left := by decide +kernel

private def box21891_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram35_run32 0 0 2 4 (-91207501115057) true).map Grid.toRows)
private def box21891_10_gram35_right : Option (Grid 12) := box21891_10_gram35_rightRows.map Grid.ofRows
private theorem box21891_10_gram35_right_eq : splitChild? row21891Orientation.signs box21891_10_gram35_run32 0 0 2 4 (-91207501115057) true = box21891_10_gram35_right := by decide +kernel

private def box21891_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram35_left.bind (run row21891Orientation.signs 32 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0b690b490b4609460b2a6b0a6b086a67497647164a754a0548693b283b0839163a253b3a286726372607276426542a34273426142a0427042a341403154214321))).map Grid.toRows)
private def box21891_10_gram36_run0 : Option (Grid 12) := box21891_10_gram36_run0Rows.map Grid.ofRows
private theorem box21891_10_gram36_run0_eq : (box21891_10_gram35_left.bind (run row21891Orientation.signs 32 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0b690b490b4609460b2a6b0a6b086a67497647164a754a0548693b283b0839163a253b3a286726372607276426542a34273426142a0427042a341403154214321)) = box21891_10_gram36_run0 := by decide +kernel

private def box21891_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram36_run0.bind (run row21891Orientation.signs 16 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0))).map Grid.toRows)
private def box21891_10_gram36_run32 : Option (Grid 12) := box21891_10_gram36_run32Rows.map Grid.ofRows
private theorem box21891_10_gram36_run32_eq : (box21891_10_gram36_run0.bind (run row21891Orientation.signs 16 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0)) = box21891_10_gram36_run32 := by decide +kernel

private theorem box21891_10_gram36_run : box21891_10_gram35_left.bind (run row21891Orientation.signs 48 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0b690b490b4609460b2a6b0a6b086a67497647164a754a0548693b283b0839163a253b3a286726372607276426542a34273426142a0427042a341403154214321) = box21891_10_gram36_run32 :=
  run_from_eq row21891Orientation.signs 32 16 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0b690b490b4609460b2a6b0a6b086a67497647164a754a0548693b283b0839163a253b3a286726372607276426542a34273426142a0427042a341403154214321 box21891_10_gram36_run0_eq (box21891_10_gram36_run32_eq)

def box21891_10_gram36 : Tree 12 := .close 48 0x817686b5b68585b4b5a48693b583b4a2b3a2657284329871867185718271b4a0b690b490b4609460b2a6b0a6b086a67497647164a754a0548693b283b0839163a253b3a286726372607276426542a34273426142a0427042a341403154214321
private theorem box21891_10_gram36_checked : box21891_10_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram36_run (by decide +kernel)

private def box21891_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram35_right.bind (run row21891Orientation.signs 29 0x30a8a387a8b6a0b680b6b0a6b0868671b690a860b0a6b086a6747164a754a354a054b083b3a2867260727642734261427042a341403154214321))).map Grid.toRows)
private def box21891_10_gram37_run0 : Option (Grid 12) := box21891_10_gram37_run0Rows.map Grid.ofRows
private theorem box21891_10_gram37_run0_eq : (box21891_10_gram35_right.bind (run row21891Orientation.signs 29 0x30a8a387a8b6a0b680b6b0a6b0868671b690a860b0a6b086a6747164a754a354a054b083b3a2867260727642734261427042a341403154214321)) = box21891_10_gram37_run0 := by decide +kernel

private theorem box21891_10_gram37_run : box21891_10_gram35_right.bind (run row21891Orientation.signs 29 0x30a8a387a8b6a0b680b6b0a6b0868671b690a860b0a6b086a6747164a754a354a054b083b3a2867260727642734261427042a341403154214321) = box21891_10_gram37_run0 :=
  box21891_10_gram37_run0_eq

def box21891_10_gram37 : Tree 12 := .close 29 0x30a8a387a8b6a0b680b6b0a6b0868671b690a860b0a6b086a6747164a754a354a054b083b3a2867260727642734261427042a341403154214321
private theorem box21891_10_gram37_checked : box21891_10_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram37_run (by decide +kernel)

def box21891_10_gram35 : Tree 12 := .split 55 0x98baa8b98271a82198baa8b9b2a6b283b3a28132803298718271a82198baa8b9b6a9b2a697628132987182719761a821a9409240b6a9a674916397626142a73281328271a9609460a754a753a253924363726172a34271427532a051a34182314031542173215321432150213210 2 4 (-91207501115057) box21891_10_gram36 box21891_10_gram37
private theorem box21891_10_gram35_checked : box21891_10_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram35_run box21891_10_gram35_left_eq box21891_10_gram35_right_eq box21891_10_gram36_checked box21891_10_gram37_checked

private def box21891_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram34_right.bind (run row21891Orientation.signs 32 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321a96021303210b2a67385a67480739163a753a253867263726172a342a1426142a7327532813271328271a051a34185318231a321732153214321502121303210))).map Grid.toRows)
private def box21891_10_gram38_run0 : Option (Grid 12) := box21891_10_gram38_run0Rows.map Grid.ofRows
private theorem box21891_10_gram38_run0_eq : (box21891_10_gram34_right.bind (run row21891Orientation.signs 32 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321a96021303210b2a67385a67480739163a753a253867263726172a342a1426142a7327532813271328271a051a34185318231a321732153214321502121303210)) = box21891_10_gram38_run0 := by decide +kernel

private def box21891_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram38_run0.bind (run row21891Orientation.signs 32 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321))).map Grid.toRows)
private def box21891_10_gram38_run32 : Option (Grid 12) := box21891_10_gram38_run32Rows.map Grid.ofRows
private theorem box21891_10_gram38_run32_eq : (box21891_10_gram38_run0.bind (run row21891Orientation.signs 32 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321)) = box21891_10_gram38_run32 := by decide +kernel

private def box21891_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram38_run32.bind (run row21891Orientation.signs 4 0x90b4b0848493b4a2))).map Grid.toRows)
private def box21891_10_gram38_run64 : Option (Grid 12) := box21891_10_gram38_run64Rows.map Grid.ofRows
private theorem box21891_10_gram38_run64_eq : (box21891_10_gram38_run32.bind (run row21891Orientation.signs 4 0x90b4b0848493b4a2)) = box21891_10_gram38_run64 := by decide +kernel

private theorem box21891_10_gram38_run : box21891_10_gram34_right.bind (run row21891Orientation.signs 68 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321a96021303210b2a67385a67480739163a753a253867263726172a342a1426142a7327532813271328271a051a34185318231a321732153214321502121303210) = box21891_10_gram38_run64 :=
  run_from_eq row21891Orientation.signs 32 36 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321a96021303210b2a67385a67480739163a753a253867263726172a342a1426142a7327532813271328271a051a34185318231a321732153214321502121303210 box21891_10_gram38_run0_eq (run_from_eq row21891Orientation.signs 32 4 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321 box21891_10_gram38_run32_eq (box21891_10_gram38_run64_eq))

def box21891_10_gram38 : Tree 12 := .close 68 0x90b4b0848493b4a24031b4a0b490946098baa8b9b2a6b0a6b086a674b693b283b083a253b3a286728472637243726072a342a732703282719861a34182314031a821732153214321a96021303210b2a67385a67480739163a753a253867263726172a342a1426142a7327532813271328271a051a34185318231a321732153214321502121303210
private theorem box21891_10_gram38_checked : box21891_10_gram38.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram38_run (by decide +kernel)

def box21891_10_gram34 : Tree 12 := .split 4 0x6072764270425432 1 2 (94436543765619) box21891_10_gram35 box21891_10_gram38
private theorem box21891_10_gram34_checked : box21891_10_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram34_run box21891_10_gram34_left_eq box21891_10_gram34_right_eq box21891_10_gram35_checked box21891_10_gram38_checked

def box21891_10_gram32 : Tree 12 := .split 19 0xb6a9a940a051a321a9609460a25360727642a342a142a0427042813280328271a34140314321 2 4 (-96346099749734) box21891_10_gram33 box21891_10_gram34
private theorem box21891_10_gram32_checked : box21891_10_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram32_run box21891_10_gram32_left_eq box21891_10_gram32_right_eq box21891_10_gram33_checked box21891_10_gram34_checked

private def box21891_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram31_right.bind (run row21891Orientation.signs 2 0x54328271))).map Grid.toRows)
private def box21891_10_gram39_run0 : Option (Grid 12) := box21891_10_gram39_run0Rows.map Grid.ofRows
private theorem box21891_10_gram39_run0_eq : (box21891_10_gram31_right.bind (run row21891Orientation.signs 2 0x54328271)) = box21891_10_gram39_run0 := by decide +kernel

private theorem box21891_10_gram39_run : box21891_10_gram31_right.bind (run row21891Orientation.signs 2 0x54328271) = box21891_10_gram39_run0 :=
  box21891_10_gram39_run0_eq

private def box21891_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram39_run0 0 0 2 4 (-75791705211024) false).map Grid.toRows)
private def box21891_10_gram39_left : Option (Grid 12) := box21891_10_gram39_leftRows.map Grid.ofRows
private theorem box21891_10_gram39_left_eq : splitChild? row21891Orientation.signs box21891_10_gram39_run0 0 0 2 4 (-75791705211024) false = box21891_10_gram39_left := by decide +kernel

private def box21891_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram39_run0 0 0 2 4 (-75791705211024) true).map Grid.toRows)
private def box21891_10_gram39_right : Option (Grid 12) := box21891_10_gram39_rightRows.map Grid.ofRows
private theorem box21891_10_gram39_right_eq : splitChild? row21891Orientation.signs box21891_10_gram39_run0 0 0 2 4 (-75791705211024) true = box21891_10_gram39_right := by decide +kernel

private def box21891_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram39_left.bind (run row21891Orientation.signs 14 0xb6a9a940a051a9609460617260727642a1427142a042704240515421))).map Grid.toRows)
private def box21891_10_gram40_run0 : Option (Grid 12) := box21891_10_gram40_run0Rows.map Grid.ofRows
private theorem box21891_10_gram40_run0_eq : (box21891_10_gram39_left.bind (run row21891Orientation.signs 14 0xb6a9a940a051a9609460617260727642a1427142a042704240515421)) = box21891_10_gram40_run0 := by decide +kernel

private theorem box21891_10_gram40_run : box21891_10_gram39_left.bind (run row21891Orientation.signs 14 0xb6a9a940a051a9609460617260727642a1427142a042704240515421) = box21891_10_gram40_run0 :=
  box21891_10_gram40_run0_eq

private def box21891_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram40_run0 0 0 1 2 (94436543765619) false).map Grid.toRows)
private def box21891_10_gram40_left : Option (Grid 12) := box21891_10_gram40_leftRows.map Grid.ofRows
private theorem box21891_10_gram40_left_eq : splitChild? row21891Orientation.signs box21891_10_gram40_run0 0 0 1 2 (94436543765619) false = box21891_10_gram40_left := by decide +kernel

private def box21891_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram40_run0 0 0 1 2 (94436543765619) true).map Grid.toRows)
private def box21891_10_gram40_right : Option (Grid 12) := box21891_10_gram40_rightRows.map Grid.ofRows
private theorem box21891_10_gram40_right_eq : splitChild? row21891Orientation.signs box21891_10_gram40_run0 0 0 1 2 (94436543765619) true = box21891_10_gram40_right := by decide +kernel

private def box21891_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram40_left.bind (run row21891Orientation.signs 32 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b2838132803285718271a940a253b3a29460b296a354a154a054b283a753a2539243904365726542a3427142753281324051a3418231542173215321432150213210))).map Grid.toRows)
private def box21891_10_gram41_run0 : Option (Grid 12) := box21891_10_gram41_run0Rows.map Grid.ofRows
private theorem box21891_10_gram41_run0_eq : (box21891_10_gram40_left.bind (run row21891Orientation.signs 32 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b2838132803285718271a940a253b3a29460b296a354a154a054b283a753a2539243904365726542a3427142753281324051a3418231542173215321432150213210)) = box21891_10_gram41_run0 := by decide +kernel

private def box21891_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram41_run0.bind (run row21891Orientation.signs 31 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b283))).map Grid.toRows)
private def box21891_10_gram41_run32 : Option (Grid 12) := box21891_10_gram41_run32Rows.map Grid.ofRows
private theorem box21891_10_gram41_run32_eq : (box21891_10_gram41_run0.bind (run row21891Orientation.signs 31 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b283)) = box21891_10_gram41_run32 := by decide +kernel

private theorem box21891_10_gram41_run : box21891_10_gram40_left.bind (run row21891Orientation.signs 63 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b2838132803285718271a940a253b3a29460b296a354a154a054b283a753a2539243904365726542a3427142753281324051a3418231542173215321432150213210) = box21891_10_gram41_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b2838132803285718271a940a253b3a29460b296a354a154a054b283a753a2539243904365726542a3427142753281324051a3418231542173215321432150213210 box21891_10_gram41_run0_eq (box21891_10_gram41_run32_eq)

private def box21891_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram41_run32 0 0 2 4 (-80930303845702) false).map Grid.toRows)
private def box21891_10_gram41_left : Option (Grid 12) := box21891_10_gram41_leftRows.map Grid.ofRows
private theorem box21891_10_gram41_left_eq : splitChild? row21891Orientation.signs box21891_10_gram41_run32 0 0 2 4 (-80930303845702) false = box21891_10_gram41_left := by decide +kernel

private def box21891_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram41_run32 0 0 2 4 (-80930303845702) true).map Grid.toRows)
private def box21891_10_gram41_right : Option (Grid 12) := box21891_10_gram41_rightRows.map Grid.ofRows
private theorem box21891_10_gram41_right_eq : splitChild? row21891Orientation.signs box21891_10_gram41_run32 0 0 2 4 (-80930303845702) true = box21891_10_gram41_right := by decide +kernel

private def box21891_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram41_left.bind (run row21891Orientation.signs 32 0x40a8a8b6a0b680b6b0a6b086849386719861a051a821b690a64098baa9b6b0a6a674a754a154a054b083a25391439043b3a286726072a7427642a342a14271426142a0427042a3414031a821842154214321))).map Grid.toRows)
private def box21891_10_gram42_run0 : Option (Grid 12) := box21891_10_gram42_run0Rows.map Grid.ofRows
private theorem box21891_10_gram42_run0_eq : (box21891_10_gram41_left.bind (run row21891Orientation.signs 32 0x40a8a8b6a0b680b6b0a6b086849386719861a051a821b690a64098baa9b6b0a6a674a754a154a054b083a25391439043b3a286726072a7427642a342a14271426142a0427042a3414031a821842154214321)) = box21891_10_gram42_run0 := by decide +kernel

private def box21891_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram42_run0.bind (run row21891Orientation.signs 9 0x40a8a8b6a0b680b6b0a6b086849386719861))).map Grid.toRows)
private def box21891_10_gram42_run32 : Option (Grid 12) := box21891_10_gram42_run32Rows.map Grid.ofRows
private theorem box21891_10_gram42_run32_eq : (box21891_10_gram42_run0.bind (run row21891Orientation.signs 9 0x40a8a8b6a0b680b6b0a6b086849386719861)) = box21891_10_gram42_run32 := by decide +kernel

private theorem box21891_10_gram42_run : box21891_10_gram41_left.bind (run row21891Orientation.signs 41 0x40a8a8b6a0b680b6b0a6b086849386719861a051a821b690a64098baa9b6b0a6a674a754a154a054b083a25391439043b3a286726072a7427642a342a14271426142a0427042a3414031a821842154214321) = box21891_10_gram42_run32 :=
  run_from_eq row21891Orientation.signs 32 9 0x40a8a8b6a0b680b6b0a6b086849386719861a051a821b690a64098baa9b6b0a6a674a754a154a054b083a25391439043b3a286726072a7427642a342a14271426142a0427042a3414031a821842154214321 box21891_10_gram42_run0_eq (box21891_10_gram42_run32_eq)

def box21891_10_gram42 : Tree 12 := .close 41 0x40a8a8b6a0b680b6b0a6b086849386719861a051a821b690a64098baa9b6b0a6a674a754a154a054b083a25391439043b3a286726072a7427642a342a14271426142a0427042a3414031a821842154214321
private theorem box21891_10_gram42_checked : box21891_10_gram42.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram42_run (by decide +kernel)

private def box21891_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram41_right.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690a640b0a6b065a674a754a154a054b083a2539043b3a286726072a7427642a34271426142a04270424051a34154214321b690))).map Grid.toRows)
private def box21891_10_gram43_run0 : Option (Grid 12) := box21891_10_gram43_run0Rows.map Grid.ofRows
private theorem box21891_10_gram43_run0_eq : (box21891_10_gram41_right.bind (run row21891Orientation.signs 32 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690a640b0a6b065a674a754a154a054b083a2539043b3a286726072a7427642a34271426142a04270424051a34154214321b690)) = box21891_10_gram43_run0 := by decide +kernel

private def box21891_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram43_run0.bind (run row21891Orientation.signs 3 0xb0a8a8b6a0b6))).map Grid.toRows)
private def box21891_10_gram43_run32 : Option (Grid 12) := box21891_10_gram43_run32Rows.map Grid.ofRows
private theorem box21891_10_gram43_run32_eq : (box21891_10_gram43_run0.bind (run row21891Orientation.signs 3 0xb0a8a8b6a0b6)) = box21891_10_gram43_run32 := by decide +kernel

private theorem box21891_10_gram43_run : box21891_10_gram41_right.bind (run row21891Orientation.signs 35 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690a640b0a6b065a674a754a154a054b083a2539043b3a286726072a7427642a34271426142a04270424051a34154214321b690) = box21891_10_gram43_run32 :=
  run_from_eq row21891Orientation.signs 32 3 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690a640b0a6b065a674a754a154a054b083a2539043b3a286726072a7427642a34271426142a04270424051a34154214321b690 box21891_10_gram43_run0_eq (box21891_10_gram43_run32_eq)

def box21891_10_gram43 : Tree 12 := .close 35 0xb0a8a8b6a0b680b6b0a6b0868671a051a821b690a640b0a6b065a674a754a154a054b083a2539043b3a286726072a7427642a34271426142a04270424051a34154214321b690
private theorem box21891_10_gram43_checked : box21891_10_gram43.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram43_run (by decide +kernel)

def box21891_10_gram41 : Tree 12 := .split 63 0xb065b583b283b3a28271b690b065b583b283b083b3a281328271b690b065b583b283b3a281328271b690b065b583b283b083b3a2853281328271b6a9b2838132803285718271a940a253b3a29460b296a354a154a054b283a753a2539243904365726542a3427142753281324051a3418231542173215321432150213210 2 4 (-80930303845702) box21891_10_gram42 box21891_10_gram43
private theorem box21891_10_gram41_checked : box21891_10_gram41.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram41_run box21891_10_gram41_left_eq box21891_10_gram41_right_eq box21891_10_gram42_checked box21891_10_gram43_checked

private def box21891_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram40_right.bind (run row21891Orientation.signs 32 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a8218521542173215321432150219460a94021303210b2a67385a154a054b2838273a2536072a342a1428132703282714051a341853182315421732153214321502121303210))).map Grid.toRows)
private def box21891_10_gram44_run0 : Option (Grid 12) := box21891_10_gram44_run0Rows.map Grid.ofRows
private theorem box21891_10_gram44_run0_eq : (box21891_10_gram40_right.bind (run row21891Orientation.signs 32 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a8218521542173215321432150219460a94021303210b2a67385a154a054b2838273a2536072a342a1428132703282714051a341853182315421732153214321502121303210)) = box21891_10_gram44_run0 := by decide +kernel

private def box21891_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram44_run0.bind (run row21891Orientation.signs 32 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a82185215421))).map Grid.toRows)
private def box21891_10_gram44_run32 : Option (Grid 12) := box21891_10_gram44_run32Rows.map Grid.ofRows
private theorem box21891_10_gram44_run32_eq : (box21891_10_gram44_run0.bind (run row21891Orientation.signs 32 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a82185215421)) = box21891_10_gram44_run32 := by decide +kernel

private def box21891_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram44_run32.bind (run row21891Orientation.signs 32 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130))).map Grid.toRows)
private def box21891_10_gram44_run64 : Option (Grid 12) := box21891_10_gram44_run64Rows.map Grid.ofRows
private theorem box21891_10_gram44_run64_eq : (box21891_10_gram44_run32.bind (run row21891Orientation.signs 32 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130)) = box21891_10_gram44_run64 := by decide +kernel

private def box21891_10_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram44_run64.bind (run row21891Orientation.signs 1 0xb094))).map Grid.toRows)
private def box21891_10_gram44_run96 : Option (Grid 12) := box21891_10_gram44_run96Rows.map Grid.ofRows
private theorem box21891_10_gram44_run96_eq : (box21891_10_gram44_run64.bind (run row21891Orientation.signs 1 0xb094)) = box21891_10_gram44_run96 := by decide +kernel

private theorem box21891_10_gram44_run : box21891_10_gram40_right.bind (run row21891Orientation.signs 97 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a8218521542173215321432150219460a94021303210b2a67385a154a054b2838273a2536072a342a1428132703282714051a341853182315421732153214321502121303210) = box21891_10_gram44_run96 :=
  run_from_eq row21891Orientation.signs 32 65 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a8218521542173215321432150219460a94021303210b2a67385a154a054b2838273a2536072a342a1428132703282714051a341853182315421732153214321502121303210 box21891_10_gram44_run0_eq (run_from_eq row21891Orientation.signs 32 33 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a82185215421 box21891_10_gram44_run32_eq (run_from_eq row21891Orientation.signs 32 1 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130 box21891_10_gram44_run64_eq (box21891_10_gram44_run96_eq)))

def box21891_10_gram44 : Tree 12 := .close 97 0xb094b084906484939083432194b0b4a0b490946098ba90baa8b9a0b9a9b6b0a6b086867284726072703282719861a05140518231a821542173215021b690a9402130321098bab065a674a754a154b583b08380739163b3a286726572637260726542a34261427042a73285327532813270328271a0514051a3418231a8218521542173215321432150219460a94021303210b2a67385a154a054b2838273a2536072a342a1428132703282714051a341853182315421732153214321502121303210
private theorem box21891_10_gram44_checked : box21891_10_gram44.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram44_run (by decide +kernel)

def box21891_10_gram40 : Tree 12 := .split 14 0xb6a9a940a051a9609460617260727642a1427142a042704240515421 1 2 (94436543765619) box21891_10_gram41 box21891_10_gram44
private theorem box21891_10_gram40_checked : box21891_10_gram40.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box21891_10_gram40_run box21891_10_gram40_left_eq box21891_10_gram40_right_eq box21891_10_gram41_checked box21891_10_gram44_checked

private def box21891_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram39_right.bind (run row21891Orientation.signs 10 0xb6a9a9409460617260727642a042704240515421))).map Grid.toRows)
private def box21891_10_gram45_run0 : Option (Grid 12) := box21891_10_gram45_run0Rows.map Grid.ofRows
private theorem box21891_10_gram45_run0_eq : (box21891_10_gram39_right.bind (run row21891Orientation.signs 10 0xb6a9a9409460617260727642a042704240515421)) = box21891_10_gram45_run0 := by decide +kernel

private theorem box21891_10_gram45_run : box21891_10_gram39_right.bind (run row21891Orientation.signs 10 0xb6a9a9409460617260727642a042704240515421) = box21891_10_gram45_run0 :=
  box21891_10_gram45_run0_eq

private def box21891_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram45_run0 0 0 1 2 (94436543765619) false).map Grid.toRows)
private def box21891_10_gram45_left : Option (Grid 12) := box21891_10_gram45_leftRows.map Grid.ofRows
private theorem box21891_10_gram45_left_eq : splitChild? row21891Orientation.signs box21891_10_gram45_run0 0 0 1 2 (94436543765619) false = box21891_10_gram45_left := by decide +kernel

private def box21891_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_10_gram45_run0 0 0 1 2 (94436543765619) true).map Grid.toRows)
private def box21891_10_gram45_right : Option (Grid 12) := box21891_10_gram45_rightRows.map Grid.ofRows
private theorem box21891_10_gram45_right_eq : splitChild? row21891Orientation.signs box21891_10_gram45_run0 0 0 1 2 (94436543765619) true = box21891_10_gram45_right := by decide +kernel

private def box21891_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram45_left.bind (run row21891Orientation.signs 32 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032867185718271a0519460a640a240b5a6b2967164a354a154a054b28392439043867260726542a34261427042753281324051a341542173215321432150213210))).map Grid.toRows)
private def box21891_10_gram46_run0 : Option (Grid 12) := box21891_10_gram46_run0Rows.map Grid.ofRows
private theorem box21891_10_gram46_run0_eq : (box21891_10_gram45_left.bind (run row21891Orientation.signs 32 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032867185718271a0519460a640a240b5a6b2967164a354a154a054b28392439043867260726542a34261427042753281324051a341542173215321432150213210)) = box21891_10_gram46_run0 := by decide +kernel

private def box21891_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram46_run0.bind (run row21891Orientation.signs 32 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032))).map Grid.toRows)
private def box21891_10_gram46_run32 : Option (Grid 12) := box21891_10_gram46_run32Rows.map Grid.ofRows
private theorem box21891_10_gram46_run32_eq : (box21891_10_gram46_run0.bind (run row21891Orientation.signs 32 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032)) = box21891_10_gram46_run32 := by decide +kernel

private def box21891_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram46_run32.bind (run row21891Orientation.signs 5 0xb685867585b4b5a48493))).map Grid.toRows)
private def box21891_10_gram46_run64 : Option (Grid 12) := box21891_10_gram46_run64Rows.map Grid.ofRows
private theorem box21891_10_gram46_run64_eq : (box21891_10_gram46_run32.bind (run row21891Orientation.signs 5 0xb685867585b4b5a48493)) = box21891_10_gram46_run64 := by decide +kernel

private theorem box21891_10_gram46_run : box21891_10_gram45_left.bind (run row21891Orientation.signs 69 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032867185718271a0519460a640a240b5a6b2967164a354a154a054b28392439043867260726542a34261427042753281324051a341542173215321432150213210) = box21891_10_gram46_run64 :=
  run_from_eq row21891Orientation.signs 32 37 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032867185718271a0519460a640a240b5a6b2967164a354a154a054b28392439043867260726542a34261427042753281324051a341542173215321432150213210 box21891_10_gram46_run0_eq (run_from_eq row21891Orientation.signs 32 5 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032 box21891_10_gram46_run32_eq (box21891_10_gram46_run64_eq))

def box21891_10_gram46 : Tree 12 := .close 69 0xb685867585b4b5a48493b583b3a2b4a0b690b490b24098baa0b9b0a9a9b6b0a6b086b065b083b3a28671b690a86098609460a940a240b065b583b283b0839043b3a26572843281328032867185718271a0519460a640a240b5a6b2967164a354a154a054b28392439043867260726542a34261427042753281324051a341542173215321432150213210
private theorem box21891_10_gram46_checked : box21891_10_gram46.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box21891_10_gram46_run (by decide +kernel)

private def box21891_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram45_right.bind (run row21891Orientation.signs 32 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a3428532753281327032a051405182315421a32173215321432121303210b296a154b2838273a2539243a342a1427042a34154217321532143215021402121303210))).map Grid.toRows)
private def box21891_10_gram47_run0 : Option (Grid 12) := box21891_10_gram47_run0Rows.map Grid.ofRows
private theorem box21891_10_gram47_run0_eq : (box21891_10_gram45_right.bind (run row21891Orientation.signs 32 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a3428532753281327032a051405182315421a32173215321432121303210b296a154b2838273a2539243a342a1427042a34154217321532143215021402121303210)) = box21891_10_gram47_run0 := by decide +kernel

private def box21891_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_10_gram47_run0.bind (run row21891Orientation.signs 28 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a342))).map Grid.toRows)
private def box21891_10_gram47_run32 : Option (Grid 12) := box21891_10_gram47_run32Rows.map Grid.ofRows
private theorem box21891_10_gram47_run32_eq : (box21891_10_gram47_run0.bind (run row21891Orientation.signs 28 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a342)) = box21891_10_gram47_run32 := by decide +kernel

private theorem box21891_10_gram47_run : box21891_10_gram45_right.bind (run row21891Orientation.signs 60 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a3428532753281327032a051405182315421a32173215321432121303210b296a154b2838273a2539243a342a1427042a34154217321532143215021402121303210) = box21891_10_gram47_run32 :=
  run_from_eq row21891Orientation.signs 32 28 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a3428532753281327032a051405182315421a32173215321432121303210b296a154b2838273a2539243a342a1427042a34154217321532143215021402121303210 box21891_10_gram47_run0_eq (box21891_10_gram47_run32_eq)

def box21891_10_gram47 : Tree 12 := .close 60 0xb485847585b4b5a475328432827185215421732153214321b4a0b490946021303210b065b583b08380739043b3a26572847260726542a3428532753281327032a051405182315421a32173215321432121303210b296a154b2838273a2539243a342a1427042a34154217321532143215021402121303210
private theorem box21891_10_gram47_checked : box21891_10_gram47.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box21891_10_gram47_run (by decide +kernel)

def box21891_10_gram45 : Tree 12 := .split 10 0xb6a9a9409460617260727642a042704240515421 1 2 (94436543765619) box21891_10_gram46 box21891_10_gram47
private theorem box21891_10_gram45_checked : box21891_10_gram45.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram45_run box21891_10_gram45_left_eq box21891_10_gram45_right_eq box21891_10_gram46_checked box21891_10_gram47_checked

def box21891_10_gram39 : Tree 12 := .split 2 0x54328271 2 4 (-75791705211024) box21891_10_gram40 box21891_10_gram45
private theorem box21891_10_gram39_checked : box21891_10_gram39.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram39_run box21891_10_gram39_left_eq box21891_10_gram39_right_eq box21891_10_gram40_checked box21891_10_gram45_checked

def box21891_10_gram31 : Tree 12 := .split 23 0x732150212130321043728132703253718271823121303210813271328271a051823121303210a142502121303210 2 4 (-86068902480379) box21891_10_gram32 box21891_10_gram39
theorem box21891_10_gram31_checked : box21891_10_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_10_gram31_run box21891_10_gram31_left_eq box21891_10_gram31_right_eq box21891_10_gram32_checked box21891_10_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
