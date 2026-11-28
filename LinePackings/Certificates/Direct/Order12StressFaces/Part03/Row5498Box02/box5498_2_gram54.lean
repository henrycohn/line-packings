module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box02.Bounds

/-! # Gram checks for row 5498 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram0_right.bind (run row5498Orientation.signs 8 0x421032102130726350626032326121303210213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_2_gram54_run0 : Option (Grid 12) := box5498_2_gram54_run0Rows.map Grid.ofRows
private theorem box5498_2_gram54_run0_eq : (box5498_2_gram0_right.bind (run row5498Orientation.signs 8 0x421032102130726350626032326121303210213032103261213032103261213032104285326121303210)) = box5498_2_gram54_run0 := by decide +kernel

private def box5498_2_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram54_run0.bind (run row5498Orientation.signs 8 0x4210321021307263506260323261213032102130321032612130))).map Grid.toRows)
private def box5498_2_gram54_run8 : Option (Grid 12) := box5498_2_gram54_run8Rows.map Grid.ofRows
private theorem box5498_2_gram54_run8_eq : (box5498_2_gram54_run0.bind (run row5498Orientation.signs 8 0x4210321021307263506260323261213032102130321032612130)) = box5498_2_gram54_run8 := by decide +kernel

private def box5498_2_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram54_run8.bind (run row5498Orientation.signs 5 0x42103210213072635062))).map Grid.toRows)
private def box5498_2_gram54_run16 : Option (Grid 12) := box5498_2_gram54_run16Rows.map Grid.ofRows
private theorem box5498_2_gram54_run16_eq : (box5498_2_gram54_run8.bind (run row5498Orientation.signs 5 0x42103210213072635062)) = box5498_2_gram54_run16 := by decide +kernel

private theorem box5498_2_gram54_run : box5498_2_gram0_right.bind (run row5498Orientation.signs 21 0x421032102130726350626032326121303210213032103261213032103261213032104285326121303210) = box5498_2_gram54_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x421032102130726350626032326121303210213032103261213032103261213032104285326121303210 box5498_2_gram54_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x4210321021307263506260323261213032102130321032612130 box5498_2_gram54_run8_eq (box5498_2_gram54_run16_eq))

private def box5498_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram54_run16 0 0 3 8 (110324860391599) false).map Grid.toRows)
private def box5498_2_gram54_left : Option (Grid 12) := box5498_2_gram54_leftRows.map Grid.ofRows
private theorem box5498_2_gram54_left_eq : splitChild? row5498Orientation.signs box5498_2_gram54_run16 0 0 3 8 (110324860391599) false = box5498_2_gram54_left := by decide +kernel

private def box5498_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram54_run16 0 0 3 8 (110324860391599) true).map Grid.toRows)
private def box5498_2_gram54_right : Option (Grid 12) := box5498_2_gram54_rightRows.map Grid.ofRows
private theorem box5498_2_gram54_right_eq : splitChild? row5498Orientation.signs box5498_2_gram54_run16 0 0 3 8 (110324860391599) true = box5498_2_gram54_right := by decide +kernel

private def box5498_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram54_left.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_2_gram55_run0 : Option (Grid 12) := box5498_2_gram55_run0Rows.map Grid.ofRows
private theorem box5498_2_gram55_run0_eq : (box5498_2_gram54_left.bind (run row5498Orientation.signs 1 0x8132)) = box5498_2_gram55_run0 := by decide +kernel

private theorem box5498_2_gram55_run : box5498_2_gram54_left.bind (run row5498Orientation.signs 1 0x8132) = box5498_2_gram55_run0 :=
  box5498_2_gram55_run0_eq

private def box5498_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram55_run0 0 0 2 8 (-63039195157743) false).map Grid.toRows)
private def box5498_2_gram55_left : Option (Grid 12) := box5498_2_gram55_leftRows.map Grid.ofRows
private theorem box5498_2_gram55_left_eq : splitChild? row5498Orientation.signs box5498_2_gram55_run0 0 0 2 8 (-63039195157743) false = box5498_2_gram55_left := by decide +kernel

private def box5498_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram55_run0 0 0 2 8 (-63039195157743) true).map Grid.toRows)
private def box5498_2_gram55_right : Option (Grid 12) := box5498_2_gram55_rightRows.map Grid.ofRows
private theorem box5498_2_gram55_right_eq : splitChild? row5498Orientation.signs box5498_2_gram55_run0 0 0 2 8 (-63039195157743) true = box5498_2_gram55_right := by decide +kernel

private def box5498_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram55_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_2_gram56_run0 : Option (Grid 12) := box5498_2_gram56_run0Rows.map Grid.ofRows
private theorem box5498_2_gram56_run0_eq : (box5498_2_gram55_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_2_gram56_run0 := by decide +kernel

private theorem box5498_2_gram56_run : box5498_2_gram55_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_2_gram56_run0 :=
  box5498_2_gram56_run0_eq

private def box5498_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram56_run0 0 0 3 8 (63039195157742) false).map Grid.toRows)
private def box5498_2_gram56_left : Option (Grid 12) := box5498_2_gram56_leftRows.map Grid.ofRows
private theorem box5498_2_gram56_left_eq : splitChild? row5498Orientation.signs box5498_2_gram56_run0 0 0 3 8 (63039195157742) false = box5498_2_gram56_left := by decide +kernel

private def box5498_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram56_run0 0 0 3 8 (63039195157742) true).map Grid.toRows)
private def box5498_2_gram56_right : Option (Grid 12) := box5498_2_gram56_rightRows.map Grid.ofRows
private theorem box5498_2_gram56_right_eq : splitChild? row5498Orientation.signs box5498_2_gram56_run0 0 0 3 8 (63039195157742) true = box5498_2_gram56_right := by decide +kernel

private def box5498_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram56_left.bind (run row5498Orientation.signs 8 0x217321633280728575a47483718380738132))).map Grid.toRows)
private def box5498_2_gram57_run0 : Option (Grid 12) := box5498_2_gram57_run0Rows.map Grid.ofRows
private theorem box5498_2_gram57_run0_eq : (box5498_2_gram56_left.bind (run row5498Orientation.signs 8 0x217321633280728575a47483718380738132)) = box5498_2_gram57_run0 := by decide +kernel

private def box5498_2_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram57_run0.bind (run row5498Orientation.signs 1 0x2173))).map Grid.toRows)
private def box5498_2_gram57_run8 : Option (Grid 12) := box5498_2_gram57_run8Rows.map Grid.ofRows
private theorem box5498_2_gram57_run8_eq : (box5498_2_gram57_run0.bind (run row5498Orientation.signs 1 0x2173)) = box5498_2_gram57_run8 := by decide +kernel

private theorem box5498_2_gram57_run : box5498_2_gram56_left.bind (run row5498Orientation.signs 9 0x217321633280728575a47483718380738132) = box5498_2_gram57_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x217321633280728575a47483718380738132 box5498_2_gram57_run0_eq (box5498_2_gram57_run8_eq)

def box5498_2_gram57 : Tree 12 := .close 9 0x217321633280728575a47483718380738132
private theorem box5498_2_gram57_checked : box5498_2_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram57_run (by decide +kernel)

private def box5498_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram56_right.bind (run row5498Orientation.signs 1 0x8132))).map Grid.toRows)
private def box5498_2_gram58_run0 : Option (Grid 12) := box5498_2_gram58_run0Rows.map Grid.ofRows
private theorem box5498_2_gram58_run0_eq : (box5498_2_gram56_right.bind (run row5498Orientation.signs 1 0x8132)) = box5498_2_gram58_run0 := by decide +kernel

private theorem box5498_2_gram58_run : box5498_2_gram56_right.bind (run row5498Orientation.signs 1 0x8132) = box5498_2_gram58_run0 :=
  box5498_2_gram58_run0_eq

private def box5498_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram58_run0 0 0 2 3 (78145238858513) false).map Grid.toRows)
private def box5498_2_gram58_left : Option (Grid 12) := box5498_2_gram58_leftRows.map Grid.ofRows
private theorem box5498_2_gram58_left_eq : splitChild? row5498Orientation.signs box5498_2_gram58_run0 0 0 2 3 (78145238858513) false = box5498_2_gram58_left := by decide +kernel

private def box5498_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram58_run0 0 0 2 3 (78145238858513) true).map Grid.toRows)
private def box5498_2_gram58_right : Option (Grid 12) := box5498_2_gram58_rightRows.map Grid.ofRows
private theorem box5498_2_gram58_right_eq : splitChild? row5498Orientation.signs box5498_2_gram58_run0 0 0 2 3 (78145238858513) true = box5498_2_gram58_right := by decide +kernel

private def box5498_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram58_left.bind (run row5498Orientation.signs 5 0x80323281803183212130))).map Grid.toRows)
private def box5498_2_gram59_run0 : Option (Grid 12) := box5498_2_gram59_run0Rows.map Grid.ofRows
private theorem box5498_2_gram59_run0_eq : (box5498_2_gram58_left.bind (run row5498Orientation.signs 5 0x80323281803183212130)) = box5498_2_gram59_run0 := by decide +kernel

private theorem box5498_2_gram59_run : box5498_2_gram58_left.bind (run row5498Orientation.signs 5 0x80323281803183212130) = box5498_2_gram59_run0 :=
  box5498_2_gram59_run0_eq

def box5498_2_gram59 : Tree 12 := .close 5 0x80323281803183212130
private theorem box5498_2_gram59_checked : box5498_2_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram59_run (by decide +kernel)

private def box5498_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram58_right.bind (run row5498Orientation.signs 2 0x83212130))).map Grid.toRows)
private def box5498_2_gram60_run0 : Option (Grid 12) := box5498_2_gram60_run0Rows.map Grid.ofRows
private theorem box5498_2_gram60_run0_eq : (box5498_2_gram58_right.bind (run row5498Orientation.signs 2 0x83212130)) = box5498_2_gram60_run0 := by decide +kernel

private theorem box5498_2_gram60_run : box5498_2_gram58_right.bind (run row5498Orientation.signs 2 0x83212130) = box5498_2_gram60_run0 :=
  box5498_2_gram60_run0_eq

def box5498_2_gram60 : Tree 12 := .close 2 0x83212130
private theorem box5498_2_gram60_checked : box5498_2_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram58_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram60_run (by decide +kernel)

def box5498_2_gram58 : Tree 12 := .split 1 0x8132 2 3 (78145238858513) box5498_2_gram59 box5498_2_gram60
private theorem box5498_2_gram58_checked : box5498_2_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram58_run box5498_2_gram58_left_eq box5498_2_gram58_right_eq box5498_2_gram59_checked box5498_2_gram60_checked

def box5498_2_gram56 : Tree 12 := .split 1 0x8062 3 8 (63039195157742) box5498_2_gram57 box5498_2_gram58
private theorem box5498_2_gram56_checked : box5498_2_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram56_run box5498_2_gram56_left_eq box5498_2_gram56_right_eq box5498_2_gram57_checked box5498_2_gram58_checked

private def box5498_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram55_right.bind (run row5498Orientation.signs 8 0x758075408073806250628632403183213280807365828052438186218321))).map Grid.toRows)
private def box5498_2_gram61_run0 : Option (Grid 12) := box5498_2_gram61_run0Rows.map Grid.ofRows
private theorem box5498_2_gram61_run0_eq : (box5498_2_gram55_right.bind (run row5498Orientation.signs 8 0x758075408073806250628632403183213280807365828052438186218321)) = box5498_2_gram61_run0 := by decide +kernel

private def box5498_2_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram61_run0.bind (run row5498Orientation.signs 7 0x7580754080738062506286324031))).map Grid.toRows)
private def box5498_2_gram61_run8 : Option (Grid 12) := box5498_2_gram61_run8Rows.map Grid.ofRows
private theorem box5498_2_gram61_run8_eq : (box5498_2_gram61_run0.bind (run row5498Orientation.signs 7 0x7580754080738062506286324031)) = box5498_2_gram61_run8 := by decide +kernel

private theorem box5498_2_gram61_run : box5498_2_gram55_right.bind (run row5498Orientation.signs 15 0x758075408073806250628632403183213280807365828052438186218321) = box5498_2_gram61_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x758075408073806250628632403183213280807365828052438186218321 box5498_2_gram61_run0_eq (box5498_2_gram61_run8_eq)

def box5498_2_gram61 : Tree 12 := .close 15 0x758075408073806250628632403183213280807365828052438186218321
private theorem box5498_2_gram61_checked : box5498_2_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram61_run (by decide +kernel)

def box5498_2_gram55 : Tree 12 := .split 1 0x8132 2 8 (-63039195157743) box5498_2_gram56 box5498_2_gram61
private theorem box5498_2_gram55_checked : box5498_2_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram55_run box5498_2_gram55_left_eq box5498_2_gram55_right_eq box5498_2_gram56_checked box5498_2_gram61_checked

private def box5498_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram54_right.bind (run row5498Orientation.signs 1 0x8173))).map Grid.toRows)
private def box5498_2_gram62_run0 : Option (Grid 12) := box5498_2_gram62_run0Rows.map Grid.ofRows
private theorem box5498_2_gram62_run0_eq : (box5498_2_gram54_right.bind (run row5498Orientation.signs 1 0x8173)) = box5498_2_gram62_run0 := by decide +kernel

private theorem box5498_2_gram62_run : box5498_2_gram54_right.bind (run row5498Orientation.signs 1 0x8173) = box5498_2_gram62_run0 :=
  box5498_2_gram62_run0_eq

private def box5498_2_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram62_run0 0 0 2 8 (-63039195157743) false).map Grid.toRows)
private def box5498_2_gram62_left : Option (Grid 12) := box5498_2_gram62_leftRows.map Grid.ofRows
private theorem box5498_2_gram62_left_eq : splitChild? row5498Orientation.signs box5498_2_gram62_run0 0 0 2 8 (-63039195157743) false = box5498_2_gram62_left := by decide +kernel

private def box5498_2_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram62_run0 0 0 2 8 (-63039195157743) true).map Grid.toRows)
private def box5498_2_gram62_right : Option (Grid 12) := box5498_2_gram62_rightRows.map Grid.ofRows
private theorem box5498_2_gram62_right_eq : splitChild? row5498Orientation.signs box5498_2_gram62_run0 0 0 2 8 (-63039195157743) true = box5498_2_gram62_right := by decide +kernel

private def box5498_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram62_left.bind (run row5498Orientation.signs 4 0x7285816280628632))).map Grid.toRows)
private def box5498_2_gram63_run0 : Option (Grid 12) := box5498_2_gram63_run0Rows.map Grid.ofRows
private theorem box5498_2_gram63_run0_eq : (box5498_2_gram62_left.bind (run row5498Orientation.signs 4 0x7285816280628632)) = box5498_2_gram63_run0 := by decide +kernel

private theorem box5498_2_gram63_run : box5498_2_gram62_left.bind (run row5498Orientation.signs 4 0x7285816280628632) = box5498_2_gram63_run0 :=
  box5498_2_gram63_run0_eq

private def box5498_2_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram63_run0 0 0 3 8 (157610525625455) false).map Grid.toRows)
private def box5498_2_gram63_left : Option (Grid 12) := box5498_2_gram63_leftRows.map Grid.ofRows
private theorem box5498_2_gram63_left_eq : splitChild? row5498Orientation.signs box5498_2_gram63_run0 0 0 3 8 (157610525625455) false = box5498_2_gram63_left := by decide +kernel

private def box5498_2_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram63_run0 0 0 3 8 (157610525625455) true).map Grid.toRows)
private def box5498_2_gram63_right : Option (Grid 12) := box5498_2_gram63_rightRows.map Grid.ofRows
private theorem box5498_2_gram63_right_eq : splitChild? row5498Orientation.signs box5498_2_gram63_run0 0 0 3 8 (157610525625455) true = box5498_2_gram63_right := by decide +kernel

private def box5498_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram63_left.bind (run row5498Orientation.signs 8 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483806250626032726180314031432186302130421032103287806281327261403186302130328743817261803171838132))).map Grid.toRows)
private def box5498_2_gram64_run0 : Option (Grid 12) := box5498_2_gram64_run0Rows.map Grid.ofRows
private theorem box5498_2_gram64_run0_eq : (box5498_2_gram63_left.bind (run row5498Orientation.signs 8 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483806250626032726180314031432186302130421032103287806281327261403186302130328743817261803171838132)) = box5498_2_gram64_run0 := by decide +kernel

private def box5498_2_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run0.bind (run row5498Orientation.signs 8 0x217672857683718382637543836282318621762183214321748021305320421032105387328772855074806250628132603272614031432174807540863021303210328772857584806272614031432174808630213042103210328774838062506260327261803140314321863021304210321032878062813272614031))).map Grid.toRows)
private def box5498_2_gram64_run8 : Option (Grid 12) := box5498_2_gram64_run8Rows.map Grid.ofRows
private theorem box5498_2_gram64_run8_eq : (box5498_2_gram64_run0.bind (run row5498Orientation.signs 8 0x217672857683718382637543836282318621762183214321748021305320421032105387328772855074806250628132603272614031432174807540863021303210328772857584806272614031432174808630213042103210328774838062506260327261803140314321863021304210321032878062813272614031)) = box5498_2_gram64_run8 := by decide +kernel

private def box5498_2_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run8.bind (run row5498Orientation.signs 8 0x2176728576837183826375438362823186217621832143217480213053204210321053873287728550748062506281326032726140314321748075408630213032103287728575848062726140314321748086302130421032103287748380625062603272618031403143218630))).map Grid.toRows)
private def box5498_2_gram64_run16 : Option (Grid 12) := box5498_2_gram64_run16Rows.map Grid.ofRows
private theorem box5498_2_gram64_run16_eq : (box5498_2_gram64_run8.bind (run row5498Orientation.signs 8 0x2176728576837183826375438362823186217621832143217480213053204210321053873287728550748062506281326032726140314321748075408630213032103287728575848062726140314321748086302130421032103287748380625062603272618031403143218630)) = box5498_2_gram64_run16 := by decide +kernel

private def box5498_2_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run16.bind (run row5498Orientation.signs 8 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483))).map Grid.toRows)
private def box5498_2_gram64_run24 : Option (Grid 12) := box5498_2_gram64_run24Rows.map Grid.ofRows
private theorem box5498_2_gram64_run24_eq : (box5498_2_gram64_run16.bind (run row5498Orientation.signs 8 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483)) = box5498_2_gram64_run24 := by decide +kernel

private def box5498_2_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run24.bind (run row5498Orientation.signs 8 0x217672857683718382637543836282318621762183214321748021305320421032105387328772855074806250628132603272614031432174807540863021303210328772857584806272614031))).map Grid.toRows)
private def box5498_2_gram64_run32 : Option (Grid 12) := box5498_2_gram64_run32Rows.map Grid.ofRows
private theorem box5498_2_gram64_run32_eq : (box5498_2_gram64_run24.bind (run row5498Orientation.signs 8 0x217672857683718382637543836282318621762183214321748021305320421032105387328772855074806250628132603272614031432174807540863021303210328772857584806272614031)) = box5498_2_gram64_run32 := by decide +kernel

private def box5498_2_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run32.bind (run row5498Orientation.signs 8 0x2176728576837183826375438362823186217621832143217480213053204210321053873287728550748062506281326032726140314321748075408630))).map Grid.toRows)
private def box5498_2_gram64_run40 : Option (Grid 12) := box5498_2_gram64_run40Rows.map Grid.ofRows
private theorem box5498_2_gram64_run40_eq : (box5498_2_gram64_run32.bind (run row5498Orientation.signs 8 0x2176728576837183826375438362823186217621832143217480213053204210321053873287728550748062506281326032726140314321748075408630)) = box5498_2_gram64_run40 := by decide +kernel

private def box5498_2_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run40.bind (run row5498Orientation.signs 8 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062))).map Grid.toRows)
private def box5498_2_gram64_run48 : Option (Grid 12) := box5498_2_gram64_run48Rows.map Grid.ofRows
private theorem box5498_2_gram64_run48_eq : (box5498_2_gram64_run40.bind (run row5498Orientation.signs 8 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062)) = box5498_2_gram64_run48 := by decide +kernel

private def box5498_2_gram64_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run48.bind (run row5498Orientation.signs 8 0x217672857683718382637543836282318621762183214321748021305320))).map Grid.toRows)
private def box5498_2_gram64_run56 : Option (Grid 12) := box5498_2_gram64_run56Rows.map Grid.ofRows
private theorem box5498_2_gram64_run56_eq : (box5498_2_gram64_run48.bind (run row5498Orientation.signs 8 0x217672857683718382637543836282318621762183214321748021305320)) = box5498_2_gram64_run56 := by decide +kernel

private def box5498_2_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram64_run56.bind (run row5498Orientation.signs 7 0x2176728576837183826375438362))).map Grid.toRows)
private def box5498_2_gram64_run64 : Option (Grid 12) := box5498_2_gram64_run64Rows.map Grid.ofRows
private theorem box5498_2_gram64_run64_eq : (box5498_2_gram64_run56.bind (run row5498Orientation.signs 7 0x2176728576837183826375438362)) = box5498_2_gram64_run64 := by decide +kernel

private theorem box5498_2_gram64_run : box5498_2_gram63_left.bind (run row5498Orientation.signs 71 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483806250626032726180314031432186302130421032103287806281327261403186302130328743817261803171838132) = box5498_2_gram64_run64 :=
  run_from_eq row5498Orientation.signs 8 63 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483806250626032726180314031432186302130421032103287806281327261403186302130328743817261803171838132 box5498_2_gram64_run0_eq (run_from_eq row5498Orientation.signs 8 55 0x217672857683718382637543836282318621762183214321748021305320421032105387328772855074806250628132603272614031432174807540863021303210328772857584806272614031432174808630213042103210328774838062506260327261803140314321863021304210321032878062813272614031 box5498_2_gram64_run8_eq (run_from_eq row5498Orientation.signs 8 47 0x2176728576837183826375438362823186217621832143217480213053204210321053873287728550748062506281326032726140314321748075408630213032103287728575848062726140314321748086302130421032103287748380625062603272618031403143218630 box5498_2_gram64_run16_eq (run_from_eq row5498Orientation.signs 8 39 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483 box5498_2_gram64_run24_eq (run_from_eq row5498Orientation.signs 8 31 0x217672857683718382637543836282318621762183214321748021305320421032105387328772855074806250628132603272614031432174807540863021303210328772857584806272614031 box5498_2_gram64_run32_eq (run_from_eq row5498Orientation.signs 8 23 0x2176728576837183826375438362823186217621832143217480213053204210321053873287728550748062506281326032726140314321748075408630 box5498_2_gram64_run40_eq (run_from_eq row5498Orientation.signs 8 15 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062 box5498_2_gram64_run48_eq (run_from_eq row5498Orientation.signs 8 7 0x217672857683718382637543836282318621762183214321748021305320 box5498_2_gram64_run56_eq (box5498_2_gram64_run64_eq))))))))

def box5498_2_gram64 : Tree 12 := .close 71 0x21767285768371838263754383628231862176218321432174802130532042103210538732877285507480625062813260327261403143217480754086302130321032877285758480627261403143217480863021304210321032877483806250626032726180314031432186302130421032103287806281327261403186302130328743817261803171838132
private theorem box5498_2_gram64_checked : box5498_2_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram63_left = true :=
  Tree.checkToFrom_close_eq box5498_2_gram64_run (by decide +kernel)

private def box5498_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram63_right.bind (run row5498Orientation.signs 8 0x32412130421042b84387b47374814381b27132414031b3874387b187b19491847184718381628631))).map Grid.toRows)
private def box5498_2_gram65_run0 : Option (Grid 12) := box5498_2_gram65_run0Rows.map Grid.ofRows
private theorem box5498_2_gram65_run0_eq : (box5498_2_gram63_right.bind (run row5498Orientation.signs 8 0x32412130421042b84387b47374814381b27132414031b3874387b187b19491847184718381628631)) = box5498_2_gram65_run0 := by decide +kernel

private def box5498_2_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram65_run0.bind (run row5498Orientation.signs 8 0x32412130421042b84387b47374814381b27132414031b387))).map Grid.toRows)
private def box5498_2_gram65_run8 : Option (Grid 12) := box5498_2_gram65_run8Rows.map Grid.ofRows
private theorem box5498_2_gram65_run8_eq : (box5498_2_gram65_run0.bind (run row5498Orientation.signs 8 0x32412130421042b84387b47374814381b27132414031b387)) = box5498_2_gram65_run8 := by decide +kernel

private def box5498_2_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram65_run8.bind (run row5498Orientation.signs 4 0x32412130421042b8))).map Grid.toRows)
private def box5498_2_gram65_run16 : Option (Grid 12) := box5498_2_gram65_run16Rows.map Grid.ofRows
private theorem box5498_2_gram65_run16_eq : (box5498_2_gram65_run8.bind (run row5498Orientation.signs 4 0x32412130421042b8)) = box5498_2_gram65_run16 := by decide +kernel

private theorem box5498_2_gram65_run : box5498_2_gram63_right.bind (run row5498Orientation.signs 20 0x32412130421042b84387b47374814381b27132414031b3874387b187b19491847184718381628631) = box5498_2_gram65_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x32412130421042b84387b47374814381b27132414031b3874387b187b19491847184718381628631 box5498_2_gram65_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x32412130421042b84387b47374814381b27132414031b387 box5498_2_gram65_run8_eq (box5498_2_gram65_run16_eq))

def box5498_2_gram65 : Tree 12 := .close 20 0x32412130421042b84387b47374814381b27132414031b3874387b187b19491847184718381628631
private theorem box5498_2_gram65_checked : box5498_2_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram63_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram65_run (by decide +kernel)

def box5498_2_gram63 : Tree 12 := .split 4 0x7285816280628632 3 8 (157610525625455) box5498_2_gram64 box5498_2_gram65
private theorem box5498_2_gram63_checked : box5498_2_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram62_left = true :=
  Tree.checkToFrom_split_eq box5498_2_gram63_run box5498_2_gram63_left_eq box5498_2_gram63_right_eq box5498_2_gram64_checked box5498_2_gram65_checked

private def box5498_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram62_right.bind (run row5498Orientation.signs 8 0x806286323281324182318031832181302130328772854285807383628162806286328621))).map Grid.toRows)
private def box5498_2_gram66_run0 : Option (Grid 12) := box5498_2_gram66_run0Rows.map Grid.ofRows
private theorem box5498_2_gram66_run0_eq : (box5498_2_gram62_right.bind (run row5498Orientation.signs 8 0x806286323281324182318031832181302130328772854285807383628162806286328621)) = box5498_2_gram66_run0 := by decide +kernel

private def box5498_2_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram66_run0.bind (run row5498Orientation.signs 8 0x8062863232813241823180318321813021303287))).map Grid.toRows)
private def box5498_2_gram66_run8 : Option (Grid 12) := box5498_2_gram66_run8Rows.map Grid.ofRows
private theorem box5498_2_gram66_run8_eq : (box5498_2_gram66_run0.bind (run row5498Orientation.signs 8 0x8062863232813241823180318321813021303287)) = box5498_2_gram66_run8 := by decide +kernel

private def box5498_2_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram66_run8.bind (run row5498Orientation.signs 2 0x80628632))).map Grid.toRows)
private def box5498_2_gram66_run16 : Option (Grid 12) := box5498_2_gram66_run16Rows.map Grid.ofRows
private theorem box5498_2_gram66_run16_eq : (box5498_2_gram66_run8.bind (run row5498Orientation.signs 2 0x80628632)) = box5498_2_gram66_run16 := by decide +kernel

private theorem box5498_2_gram66_run : box5498_2_gram62_right.bind (run row5498Orientation.signs 18 0x806286323281324182318031832181302130328772854285807383628162806286328621) = box5498_2_gram66_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x806286323281324182318031832181302130328772854285807383628162806286328621 box5498_2_gram66_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x8062863232813241823180318321813021303287 box5498_2_gram66_run8_eq (box5498_2_gram66_run16_eq))

def box5498_2_gram66 : Tree 12 := .close 18 0x806286323281324182318031832181302130328772854285807383628162806286328621
private theorem box5498_2_gram66_checked : box5498_2_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram62_right = true :=
  Tree.checkToFrom_close_eq box5498_2_gram66_run (by decide +kernel)

def box5498_2_gram62 : Tree 12 := .split 1 0x8173 2 8 (-63039195157743) box5498_2_gram63 box5498_2_gram66
private theorem box5498_2_gram62_checked : box5498_2_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram54_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram62_run box5498_2_gram62_left_eq box5498_2_gram62_right_eq box5498_2_gram63_checked box5498_2_gram66_checked

def box5498_2_gram54 : Tree 12 := .split 21 0x421032102130726350626032326121303210213032103261213032103261213032104285326121303210 3 8 (110324860391599) box5498_2_gram55 box5498_2_gram62
theorem box5498_2_gram54_checked : box5498_2_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_2_gram54_run box5498_2_gram54_left_eq box5498_2_gram54_right_eq box5498_2_gram55_checked box5498_2_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
