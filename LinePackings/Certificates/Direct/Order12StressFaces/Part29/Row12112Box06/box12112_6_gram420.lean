module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_6_gram420_run : box12112_6_gram419_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram419_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram419_left

private def box12112_6_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram419_left 0 0 3 6 (60163015743189) false).map Grid.toRows)
private def box12112_6_gram420_left : Option (Grid 12) := box12112_6_gram420_leftRows.map Grid.ofRows
private theorem box12112_6_gram420_left_eq : splitChild? row12112Orientation.signs box12112_6_gram419_left 0 0 3 6 (60163015743189) false = box12112_6_gram420_left := by decide +kernel

private def box12112_6_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram419_left 0 0 3 6 (60163015743189) true).map Grid.toRows)
private def box12112_6_gram420_right : Option (Grid 12) := box12112_6_gram420_rightRows.map Grid.ofRows
private theorem box12112_6_gram420_right_eq : splitChild? row12112Orientation.signs box12112_6_gram419_left 0 0 3 6 (60163015743189) true = box12112_6_gram420_right := by decide +kernel

private def box12112_6_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram420_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_6_gram421_run0 : Option (Grid 12) := box12112_6_gram421_run0Rows.map Grid.ofRows
private theorem box12112_6_gram421_run0_eq : (box12112_6_gram420_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_6_gram421_run0 := by decide +kernel

private theorem box12112_6_gram421_run : box12112_6_gram420_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_6_gram421_run0 :=
  box12112_6_gram421_run0_eq

private def box12112_6_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram421_run0 0 0 2 8 (-64100051669816) false).map Grid.toRows)
private def box12112_6_gram421_left : Option (Grid 12) := box12112_6_gram421_leftRows.map Grid.ofRows
private theorem box12112_6_gram421_left_eq : splitChild? row12112Orientation.signs box12112_6_gram421_run0 0 0 2 8 (-64100051669816) false = box12112_6_gram421_left := by decide +kernel

private def box12112_6_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram421_run0 0 0 2 8 (-64100051669816) true).map Grid.toRows)
private def box12112_6_gram421_right : Option (Grid 12) := box12112_6_gram421_rightRows.map Grid.ofRows
private theorem box12112_6_gram421_right_eq : splitChild? row12112Orientation.signs box12112_6_gram421_run0 0 0 2 8 (-64100051669816) true = box12112_6_gram421_right := by decide +kernel

private theorem box12112_6_gram422_run : box12112_6_gram421_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram421_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram421_left

private def box12112_6_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram421_left 0 0 2 3 (50025783673697) false).map Grid.toRows)
private def box12112_6_gram422_left : Option (Grid 12) := box12112_6_gram422_leftRows.map Grid.ofRows
private theorem box12112_6_gram422_left_eq : splitChild? row12112Orientation.signs box12112_6_gram421_left 0 0 2 3 (50025783673697) false = box12112_6_gram422_left := by decide +kernel

private def box12112_6_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram421_left 0 0 2 3 (50025783673697) true).map Grid.toRows)
private def box12112_6_gram422_right : Option (Grid 12) := box12112_6_gram422_rightRows.map Grid.ofRows
private theorem box12112_6_gram422_right_eq : splitChild? row12112Orientation.signs box12112_6_gram421_left 0 0 2 3 (50025783673697) true = box12112_6_gram422_right := by decide +kernel

private def box12112_6_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram422_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532))).map Grid.toRows)
private def box12112_6_gram423_run0 : Option (Grid 12) := box12112_6_gram423_run0Rows.map Grid.ofRows
private theorem box12112_6_gram423_run0_eq : (box12112_6_gram422_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532)) = box12112_6_gram423_run0 := by decide +kernel

private theorem box12112_6_gram423_run : box12112_6_gram422_left.bind (run row12112Orientation.signs 6 0x63b776836382863286526532) = box12112_6_gram423_run0 :=
  box12112_6_gram423_run0_eq

def box12112_6_gram423 : Tree 12 := .close 6 0x63b776836382863286526532
private theorem box12112_6_gram423_checked : box12112_6_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram422_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram423_run (by decide +kernel)

private def box12112_6_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram422_right.bind (run row12112Orientation.signs 5 0x51628652653261322130))).map Grid.toRows)
private def box12112_6_gram424_run0 : Option (Grid 12) := box12112_6_gram424_run0Rows.map Grid.ofRows
private theorem box12112_6_gram424_run0_eq : (box12112_6_gram422_right.bind (run row12112Orientation.signs 5 0x51628652653261322130)) = box12112_6_gram424_run0 := by decide +kernel

private theorem box12112_6_gram424_run : box12112_6_gram422_right.bind (run row12112Orientation.signs 5 0x51628652653261322130) = box12112_6_gram424_run0 :=
  box12112_6_gram424_run0_eq

private def box12112_6_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram424_run0 0 0 3 6 (36010033564924) false).map Grid.toRows)
private def box12112_6_gram424_left : Option (Grid 12) := box12112_6_gram424_leftRows.map Grid.ofRows
private theorem box12112_6_gram424_left_eq : splitChild? row12112Orientation.signs box12112_6_gram424_run0 0 0 3 6 (36010033564924) false = box12112_6_gram424_left := by decide +kernel

private def box12112_6_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram424_run0 0 0 3 6 (36010033564924) true).map Grid.toRows)
private def box12112_6_gram424_right : Option (Grid 12) := box12112_6_gram424_rightRows.map Grid.ofRows
private theorem box12112_6_gram424_right_eq : splitChild? row12112Orientation.signs box12112_6_gram424_run0 0 0 3 6 (36010033564924) true = box12112_6_gram424_right := by decide +kernel

private theorem box12112_6_gram425_run : box12112_6_gram424_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram424_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram424_left

private def box12112_6_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram424_left 0 0 2 8 (-87527319327263) false).map Grid.toRows)
private def box12112_6_gram425_left : Option (Grid 12) := box12112_6_gram425_leftRows.map Grid.ofRows
private theorem box12112_6_gram425_left_eq : splitChild? row12112Orientation.signs box12112_6_gram424_left 0 0 2 8 (-87527319327263) false = box12112_6_gram425_left := by decide +kernel

private def box12112_6_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram424_left 0 0 2 8 (-87527319327263) true).map Grid.toRows)
private def box12112_6_gram425_right : Option (Grid 12) := box12112_6_gram425_rightRows.map Grid.ofRows
private theorem box12112_6_gram425_right_eq : splitChild? row12112Orientation.signs box12112_6_gram424_left 0 0 2 8 (-87527319327263) true = box12112_6_gram425_right := by decide +kernel

private theorem box12112_6_gram426_run : box12112_6_gram425_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram425_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram425_left

private def box12112_6_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram425_left 0 0 2 3 (66624542932225) false).map Grid.toRows)
private def box12112_6_gram426_left : Option (Grid 12) := box12112_6_gram426_leftRows.map Grid.ofRows
private theorem box12112_6_gram426_left_eq : splitChild? row12112Orientation.signs box12112_6_gram425_left 0 0 2 3 (66624542932225) false = box12112_6_gram426_left := by decide +kernel

private def box12112_6_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram425_left 0 0 2 3 (66624542932225) true).map Grid.toRows)
private def box12112_6_gram426_right : Option (Grid 12) := box12112_6_gram426_rightRows.map Grid.ofRows
private theorem box12112_6_gram426_right_eq : splitChild? row12112Orientation.signs box12112_6_gram425_left 0 0 2 3 (66624542932225) true = box12112_6_gram426_right := by decide +kernel

private def box12112_6_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram426_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_6_gram427_run0 : Option (Grid 12) := box12112_6_gram427_run0Rows.map Grid.ofRows
private theorem box12112_6_gram427_run0_eq : (box12112_6_gram426_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_6_gram427_run0 := by decide +kernel

private theorem box12112_6_gram427_run : box12112_6_gram426_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_6_gram427_run0 :=
  box12112_6_gram427_run0_eq

def box12112_6_gram427 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_6_gram427_checked : box12112_6_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram427_run (by decide +kernel)

private def box12112_6_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram426_right.bind (run row12112Orientation.signs 32 0x76b3b263b3725386b263b37286328673b263b372763292717283b263b3727281a1949182653281327283b263916353829362b162815261325132927172302130))).map Grid.toRows)
private def box12112_6_gram428_run0 : Option (Grid 12) := box12112_6_gram428_run0Rows.map Grid.ofRows
private theorem box12112_6_gram428_run0_eq : (box12112_6_gram426_right.bind (run row12112Orientation.signs 32 0x76b3b263b3725386b263b37286328673b263b372763292717283b263b3727281a1949182653281327283b263916353829362b162815261325132927172302130)) = box12112_6_gram428_run0 := by decide +kernel

private theorem box12112_6_gram428_run : box12112_6_gram426_right.bind (run row12112Orientation.signs 32 0x76b3b263b3725386b263b37286328673b263b372763292717283b263b3727281a1949182653281327283b263916353829362b162815261325132927172302130) = box12112_6_gram428_run0 :=
  box12112_6_gram428_run0_eq

private def box12112_6_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram428_run0 0 0 3 6 (23933542475792) false).map Grid.toRows)
private def box12112_6_gram428_left : Option (Grid 12) := box12112_6_gram428_leftRows.map Grid.ofRows
private theorem box12112_6_gram428_left_eq : splitChild? row12112Orientation.signs box12112_6_gram428_run0 0 0 3 6 (23933542475792) false = box12112_6_gram428_left := by decide +kernel

private def box12112_6_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram428_run0 0 0 3 6 (23933542475792) true).map Grid.toRows)
private def box12112_6_gram428_right : Option (Grid 12) := box12112_6_gram428_rightRows.map Grid.ofRows
private theorem box12112_6_gram428_right_eq : splitChild? row12112Orientation.signs box12112_6_gram428_run0 0 0 3 6 (23933542475792) true = box12112_6_gram428_right := by decide +kernel

private def box12112_6_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram428_left.bind (run row12112Orientation.signs 32 0xa1949183a1b29362a1528152b132a2b1a251a941b32151bab387b1a5b873b863b563b263a1526532b1325132a2b1a251b3875386b1a5b873b863b563b2636532b1325132b3875386b873b863b263b3726532))).map Grid.toRows)
private def box12112_6_gram429_run0 : Option (Grid 12) := box12112_6_gram429_run0Rows.map Grid.ofRows
private theorem box12112_6_gram429_run0_eq : (box12112_6_gram428_left.bind (run row12112Orientation.signs 32 0xa1949183a1b29362a1528152b132a2b1a251a941b32151bab387b1a5b873b863b563b263a1526532b1325132a2b1a251b3875386b1a5b873b863b563b2636532b1325132b3875386b873b863b263b3726532)) = box12112_6_gram429_run0 := by decide +kernel

private def box12112_6_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram429_run0.bind (run row12112Orientation.signs 9 0xa1949183a1b29362a1528152b132a2b1a251))).map Grid.toRows)
private def box12112_6_gram429_run32 : Option (Grid 12) := box12112_6_gram429_run32Rows.map Grid.ofRows
private theorem box12112_6_gram429_run32_eq : (box12112_6_gram429_run0.bind (run row12112Orientation.signs 9 0xa1949183a1b29362a1528152b132a2b1a251)) = box12112_6_gram429_run32 := by decide +kernel

private theorem box12112_6_gram429_run : box12112_6_gram428_left.bind (run row12112Orientation.signs 41 0xa1949183a1b29362a1528152b132a2b1a251a941b32151bab387b1a5b873b863b563b263a1526532b1325132a2b1a251b3875386b1a5b873b863b563b2636532b1325132b3875386b873b863b263b3726532) = box12112_6_gram429_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xa1949183a1b29362a1528152b132a2b1a251a941b32151bab387b1a5b873b863b563b263a1526532b1325132a2b1a251b3875386b1a5b873b863b563b2636532b1325132b3875386b873b863b263b3726532 box12112_6_gram429_run0_eq (box12112_6_gram429_run32_eq)

def box12112_6_gram429 : Tree 12 := .close 41 0xa1949183a1b29362a1528152b132a2b1a251a941b32151bab387b1a5b873b863b563b263a1526532b1325132a2b1a251b3875386b1a5b873b863b563b2636532b1325132b3875386b873b863b263b3726532
private theorem box12112_6_gram429_checked : box12112_6_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram429_run (by decide +kernel)

private def box12112_6_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram428_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b3726532713251325386a19472639162863265326132))).map Grid.toRows)
private def box12112_6_gram430_run0 : Option (Grid 12) := box12112_6_gram430_run0Rows.map Grid.ofRows
private theorem box12112_6_gram430_run0_eq : (box12112_6_gram428_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b3726532713251325386a19472639162863265326132)) = box12112_6_gram430_run0 := by decide +kernel

private theorem box12112_6_gram430_run : box12112_6_gram428_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b3726532713251325386a19472639162863265326132) = box12112_6_gram430_run0 :=
  box12112_6_gram430_run0_eq

def box12112_6_gram430 : Tree 12 := .close 14 0x21b7b1a5b563b3726532713251325386a19472639162863265326132
private theorem box12112_6_gram430_checked : box12112_6_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram430_run (by decide +kernel)

def box12112_6_gram428 : Tree 12 := .split 32 0x76b3b263b3725386b263b37286328673b263b372763292717283b263b3727281a1949182653281327283b263916353829362b162815261325132927172302130 3 6 (23933542475792) box12112_6_gram429 box12112_6_gram430
private theorem box12112_6_gram428_checked : box12112_6_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram428_run box12112_6_gram428_left_eq box12112_6_gram428_right_eq box12112_6_gram429_checked box12112_6_gram430_checked

def box12112_6_gram426 : Tree 12 := .split 0 0x0 2 3 (66624542932225) box12112_6_gram427 box12112_6_gram428
private theorem box12112_6_gram426_checked : box12112_6_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram426_run box12112_6_gram426_left_eq box12112_6_gram426_right_eq box12112_6_gram427_checked box12112_6_gram428_checked

private def box12112_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram425_right.bind (run row12112Orientation.signs 27 0x619491848163845391826182813243818461648021305386928632868263816380636582618260828632618380636382608286528132))).map Grid.toRows)
private def box12112_6_gram431_run0 : Option (Grid 12) := box12112_6_gram431_run0Rows.map Grid.ofRows
private theorem box12112_6_gram431_run0_eq : (box12112_6_gram425_right.bind (run row12112Orientation.signs 27 0x619491848163845391826182813243818461648021305386928632868263816380636582618260828632618380636382608286528132)) = box12112_6_gram431_run0 := by decide +kernel

private theorem box12112_6_gram431_run : box12112_6_gram425_right.bind (run row12112Orientation.signs 27 0x619491848163845391826182813243818461648021305386928632868263816380636582618260828632618380636382608286528132) = box12112_6_gram431_run0 :=
  box12112_6_gram431_run0_eq

def box12112_6_gram431 : Tree 12 := .close 27 0x619491848163845391826182813243818461648021305386928632868263816380636582618260828632618380636382608286528132
private theorem box12112_6_gram431_checked : box12112_6_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram431_run (by decide +kernel)

def box12112_6_gram425 : Tree 12 := .split 0 0x0 2 8 (-87527319327263) box12112_6_gram426 box12112_6_gram431
private theorem box12112_6_gram425_checked : box12112_6_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram424_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram425_run box12112_6_gram425_left_eq box12112_6_gram425_right_eq box12112_6_gram426_checked box12112_6_gram431_checked

private def box12112_6_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram424_right.bind (run row12112Orientation.signs 4 0x7263865265326032))).map Grid.toRows)
private def box12112_6_gram432_run0 : Option (Grid 12) := box12112_6_gram432_run0Rows.map Grid.ofRows
private theorem box12112_6_gram432_run0_eq : (box12112_6_gram424_right.bind (run row12112Orientation.signs 4 0x7263865265326032)) = box12112_6_gram432_run0 := by decide +kernel

private theorem box12112_6_gram432_run : box12112_6_gram424_right.bind (run row12112Orientation.signs 4 0x7263865265326032) = box12112_6_gram432_run0 :=
  box12112_6_gram432_run0_eq

private def box12112_6_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram432_run0 0 0 2 8 (-87527319327263) false).map Grid.toRows)
private def box12112_6_gram432_left : Option (Grid 12) := box12112_6_gram432_leftRows.map Grid.ofRows
private theorem box12112_6_gram432_left_eq : splitChild? row12112Orientation.signs box12112_6_gram432_run0 0 0 2 8 (-87527319327263) false = box12112_6_gram432_left := by decide +kernel

private def box12112_6_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram432_run0 0 0 2 8 (-87527319327263) true).map Grid.toRows)
private def box12112_6_gram432_right : Option (Grid 12) := box12112_6_gram432_rightRows.map Grid.ofRows
private theorem box12112_6_gram432_right_eq : splitChild? row12112Orientation.signs box12112_6_gram432_run0 0 0 2 8 (-87527319327263) true = box12112_6_gram432_right := by decide +kernel

private theorem box12112_6_gram433_run : box12112_6_gram432_left.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram432_left :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram432_left

private def box12112_6_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram432_left 0 0 2 3 (66624542932225) false).map Grid.toRows)
private def box12112_6_gram433_left : Option (Grid 12) := box12112_6_gram433_leftRows.map Grid.ofRows
private theorem box12112_6_gram433_left_eq : splitChild? row12112Orientation.signs box12112_6_gram432_left 0 0 2 3 (66624542932225) false = box12112_6_gram433_left := by decide +kernel

private def box12112_6_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram432_left 0 0 2 3 (66624542932225) true).map Grid.toRows)
private def box12112_6_gram433_right : Option (Grid 12) := box12112_6_gram433_rightRows.map Grid.ofRows
private theorem box12112_6_gram433_right_eq : splitChild? row12112Orientation.signs box12112_6_gram432_left 0 0 2 3 (66624542932225) true = box12112_6_gram433_right := by decide +kernel

private def box12112_6_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram433_left.bind (run row12112Orientation.signs 19 0x8452428184615461645142516498549695865186846581636182863265328132613251322130))).map Grid.toRows)
private def box12112_6_gram434_run0 : Option (Grid 12) := box12112_6_gram434_run0Rows.map Grid.ofRows
private theorem box12112_6_gram434_run0_eq : (box12112_6_gram433_left.bind (run row12112Orientation.signs 19 0x8452428184615461645142516498549695865186846581636182863265328132613251322130)) = box12112_6_gram434_run0 := by decide +kernel

private theorem box12112_6_gram434_run : box12112_6_gram433_left.bind (run row12112Orientation.signs 19 0x8452428184615461645142516498549695865186846581636182863265328132613251322130) = box12112_6_gram434_run0 :=
  box12112_6_gram434_run0_eq

def box12112_6_gram434 : Tree 12 := .close 19 0x8452428184615461645142516498549695865186846581636182863265328132613251322130
private theorem box12112_6_gram434_checked : box12112_6_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram434_run (by decide +kernel)

private def box12112_6_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram433_right.bind (run row12112Orientation.signs 32 0xb073b063b372703272b1b321b1a5b563b263b372b17265327132513253867283b263b372863272818621a19491626532813292717283b263916353829362b162815261325132603292712130))).map Grid.toRows)
private def box12112_6_gram435_run0 : Option (Grid 12) := box12112_6_gram435_run0Rows.map Grid.ofRows
private theorem box12112_6_gram435_run0_eq : (box12112_6_gram433_right.bind (run row12112Orientation.signs 32 0xb073b063b372703272b1b321b1a5b563b263b372b17265327132513253867283b263b372863272818621a19491626532813292717283b263916353829362b162815261325132603292712130)) = box12112_6_gram435_run0 := by decide +kernel

private def box12112_6_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram435_run0.bind (run row12112Orientation.signs 6 0xb073b063b372703272b1b321))).map Grid.toRows)
private def box12112_6_gram435_run32 : Option (Grid 12) := box12112_6_gram435_run32Rows.map Grid.ofRows
private theorem box12112_6_gram435_run32_eq : (box12112_6_gram435_run0.bind (run row12112Orientation.signs 6 0xb073b063b372703272b1b321)) = box12112_6_gram435_run32 := by decide +kernel

private theorem box12112_6_gram435_run : box12112_6_gram433_right.bind (run row12112Orientation.signs 38 0xb073b063b372703272b1b321b1a5b563b263b372b17265327132513253867283b263b372863272818621a19491626532813292717283b263916353829362b162815261325132603292712130) = box12112_6_gram435_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb073b063b372703272b1b321b1a5b563b263b372b17265327132513253867283b263b372863272818621a19491626532813292717283b263916353829362b162815261325132603292712130 box12112_6_gram435_run0_eq (box12112_6_gram435_run32_eq)

def box12112_6_gram435 : Tree 12 := .close 38 0xb073b063b372703272b1b321b1a5b563b263b372b17265327132513253867283b263b372863272818621a19491626532813292717283b263916353829362b162815261325132603292712130
private theorem box12112_6_gram435_checked : box12112_6_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram433_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram435_run (by decide +kernel)

def box12112_6_gram433 : Tree 12 := .split 0 0x0 2 3 (66624542932225) box12112_6_gram434 box12112_6_gram435
private theorem box12112_6_gram433_checked : box12112_6_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram432_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram433_run box12112_6_gram433_left_eq box12112_6_gram433_right_eq box12112_6_gram434_checked box12112_6_gram435_checked

private def box12112_6_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram432_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_6_gram436_run0 : Option (Grid 12) := box12112_6_gram436_run0Rows.map Grid.ofRows
private theorem box12112_6_gram436_run0_eq : (box12112_6_gram432_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_6_gram436_run0 := by decide +kernel

private theorem box12112_6_gram436_run : box12112_6_gram432_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_6_gram436_run0 :=
  box12112_6_gram436_run0_eq

def box12112_6_gram436 : Tree 12 := .close 2 0x86328620
private theorem box12112_6_gram436_checked : box12112_6_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram432_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram436_run (by decide +kernel)

def box12112_6_gram432 : Tree 12 := .split 4 0x7263865265326032 2 8 (-87527319327263) box12112_6_gram433 box12112_6_gram436
private theorem box12112_6_gram432_checked : box12112_6_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram424_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram432_run box12112_6_gram432_left_eq box12112_6_gram432_right_eq box12112_6_gram433_checked box12112_6_gram436_checked

def box12112_6_gram424 : Tree 12 := .split 5 0x51628652653261322130 3 6 (36010033564924) box12112_6_gram425 box12112_6_gram432
private theorem box12112_6_gram424_checked : box12112_6_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram422_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram424_run box12112_6_gram424_left_eq box12112_6_gram424_right_eq box12112_6_gram425_checked box12112_6_gram432_checked

def box12112_6_gram422 : Tree 12 := .split 0 0x0 2 3 (50025783673697) box12112_6_gram423 box12112_6_gram424
private theorem box12112_6_gram422_checked : box12112_6_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram422_run box12112_6_gram422_left_eq box12112_6_gram422_right_eq box12112_6_gram423_checked box12112_6_gram424_checked

private def box12112_6_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram421_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_6_gram437_run0 : Option (Grid 12) := box12112_6_gram437_run0Rows.map Grid.ofRows
private theorem box12112_6_gram437_run0_eq : (box12112_6_gram421_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_6_gram437_run0 := by decide +kernel

private theorem box12112_6_gram437_run : box12112_6_gram421_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_6_gram437_run0 :=
  box12112_6_gram437_run0_eq

def box12112_6_gram437 : Tree 12 := .close 2 0x86528632
private theorem box12112_6_gram437_checked : box12112_6_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram437_run (by decide +kernel)

def box12112_6_gram421 : Tree 12 := .split 3 0x613065326032 2 8 (-64100051669816) box12112_6_gram422 box12112_6_gram437
private theorem box12112_6_gram421_checked : box12112_6_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram421_run box12112_6_gram421_left_eq box12112_6_gram421_right_eq box12112_6_gram422_checked box12112_6_gram437_checked

private def box12112_6_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram420_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_6_gram438_run0 : Option (Grid 12) := box12112_6_gram438_run0Rows.map Grid.ofRows
private theorem box12112_6_gram438_run0_eq : (box12112_6_gram420_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_6_gram438_run0 := by decide +kernel

private theorem box12112_6_gram438_run : box12112_6_gram420_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_6_gram438_run0 :=
  box12112_6_gram438_run0_eq

private def box12112_6_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram438_run0 0 0 2 8 (-63891426070676) false).map Grid.toRows)
private def box12112_6_gram438_left : Option (Grid 12) := box12112_6_gram438_leftRows.map Grid.ofRows
private theorem box12112_6_gram438_left_eq : splitChild? row12112Orientation.signs box12112_6_gram438_run0 0 0 2 8 (-63891426070676) false = box12112_6_gram438_left := by decide +kernel

private def box12112_6_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram438_run0 0 0 2 8 (-63891426070676) true).map Grid.toRows)
private def box12112_6_gram438_right : Option (Grid 12) := box12112_6_gram438_rightRows.map Grid.ofRows
private theorem box12112_6_gram438_right_eq : splitChild? row12112Orientation.signs box12112_6_gram438_run0 0 0 2 8 (-63891426070676) true = box12112_6_gram438_right := by decide +kernel

private def box12112_6_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram438_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_6_gram439_run0 : Option (Grid 12) := box12112_6_gram439_run0Rows.map Grid.ofRows
private theorem box12112_6_gram439_run0_eq : (box12112_6_gram438_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_6_gram439_run0 := by decide +kernel

private theorem box12112_6_gram439_run : box12112_6_gram438_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_6_gram439_run0 :=
  box12112_6_gram439_run0_eq

private def box12112_6_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram439_run0 0 0 2 3 (50025783673697) false).map Grid.toRows)
private def box12112_6_gram439_left : Option (Grid 12) := box12112_6_gram439_leftRows.map Grid.ofRows
private theorem box12112_6_gram439_left_eq : splitChild? row12112Orientation.signs box12112_6_gram439_run0 0 0 2 3 (50025783673697) false = box12112_6_gram439_left := by decide +kernel

private def box12112_6_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram439_run0 0 0 2 3 (50025783673697) true).map Grid.toRows)
private def box12112_6_gram439_right : Option (Grid 12) := box12112_6_gram439_rightRows.map Grid.ofRows
private theorem box12112_6_gram439_right_eq : splitChild? row12112Orientation.signs box12112_6_gram439_run0 0 0 2 3 (50025783673697) true = box12112_6_gram439_right := by decide +kernel

private def box12112_6_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram439_left.bind (run row12112Orientation.signs 8 0x86328620826580628652863265326032))).map Grid.toRows)
private def box12112_6_gram440_run0 : Option (Grid 12) := box12112_6_gram440_run0Rows.map Grid.ofRows
private theorem box12112_6_gram440_run0_eq : (box12112_6_gram439_left.bind (run row12112Orientation.signs 8 0x86328620826580628652863265326032)) = box12112_6_gram440_run0 := by decide +kernel

private theorem box12112_6_gram440_run : box12112_6_gram439_left.bind (run row12112Orientation.signs 8 0x86328620826580628652863265326032) = box12112_6_gram440_run0 :=
  box12112_6_gram440_run0_eq

def box12112_6_gram440 : Tree 12 := .close 8 0x86328620826580628652863265326032
private theorem box12112_6_gram440_checked : box12112_6_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram440_run (by decide +kernel)

private def box12112_6_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram439_right.bind (run row12112Orientation.signs 5 0x51626532613260322130))).map Grid.toRows)
private def box12112_6_gram441_run0 : Option (Grid 12) := box12112_6_gram441_run0Rows.map Grid.ofRows
private theorem box12112_6_gram441_run0_eq : (box12112_6_gram439_right.bind (run row12112Orientation.signs 5 0x51626532613260322130)) = box12112_6_gram441_run0 := by decide +kernel

private theorem box12112_6_gram441_run : box12112_6_gram439_right.bind (run row12112Orientation.signs 5 0x51626532613260322130) = box12112_6_gram441_run0 :=
  box12112_6_gram441_run0_eq

private def box12112_6_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram441_run0 0 0 3 6 (84315997921454) false).map Grid.toRows)
private def box12112_6_gram441_left : Option (Grid 12) := box12112_6_gram441_leftRows.map Grid.ofRows
private theorem box12112_6_gram441_left_eq : splitChild? row12112Orientation.signs box12112_6_gram441_run0 0 0 3 6 (84315997921454) false = box12112_6_gram441_left := by decide +kernel

private def box12112_6_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram441_run0 0 0 3 6 (84315997921454) true).map Grid.toRows)
private def box12112_6_gram441_right : Option (Grid 12) := box12112_6_gram441_rightRows.map Grid.ofRows
private theorem box12112_6_gram441_right_eq : splitChild? row12112Orientation.signs box12112_6_gram441_run0 0 0 3 6 (84315997921454) true = box12112_6_gram441_right := by decide +kernel

private def box12112_6_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram441_left.bind (run row12112Orientation.signs 5 0x75637263768386526532))).map Grid.toRows)
private def box12112_6_gram442_run0 : Option (Grid 12) := box12112_6_gram442_run0Rows.map Grid.ofRows
private theorem box12112_6_gram442_run0_eq : (box12112_6_gram441_left.bind (run row12112Orientation.signs 5 0x75637263768386526532)) = box12112_6_gram442_run0 := by decide +kernel

private theorem box12112_6_gram442_run : box12112_6_gram441_left.bind (run row12112Orientation.signs 5 0x75637263768386526532) = box12112_6_gram442_run0 :=
  box12112_6_gram442_run0_eq

private def box12112_6_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram442_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram442_left : Option (Grid 12) := box12112_6_gram442_leftRows.map Grid.ofRows
private theorem box12112_6_gram442_left_eq : splitChild? row12112Orientation.signs box12112_6_gram442_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram442_left := by decide +kernel

private def box12112_6_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram442_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram442_right : Option (Grid 12) := box12112_6_gram442_rightRows.map Grid.ofRows
private theorem box12112_6_gram442_right_eq : splitChild? row12112Orientation.signs box12112_6_gram442_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram442_right := by decide +kernel

private def box12112_6_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram442_left.bind (run row12112Orientation.signs 30 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b387b873b832b263b372b263b37286738173b263763271327283b1207285b063))).map Grid.toRows)
private def box12112_6_gram443_run0 : Option (Grid 12) := box12112_6_gram443_run0Rows.map Grid.ofRows
private theorem box12112_6_gram443_run0_eq : (box12112_6_gram442_left.bind (run row12112Orientation.signs 30 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b387b873b832b263b372b263b37286738173b263763271327283b1207285b063)) = box12112_6_gram443_run0 := by decide +kernel

private theorem box12112_6_gram443_run : box12112_6_gram442_left.bind (run row12112Orientation.signs 30 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b387b873b832b263b372b263b37286738173b263763271327283b1207285b063) = box12112_6_gram443_run0 :=
  box12112_6_gram443_run0_eq

private def box12112_6_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram443_run0 0 0 2 3 (66624542932225) false).map Grid.toRows)
private def box12112_6_gram443_left : Option (Grid 12) := box12112_6_gram443_leftRows.map Grid.ofRows
private theorem box12112_6_gram443_left_eq : splitChild? row12112Orientation.signs box12112_6_gram443_run0 0 0 2 3 (66624542932225) false = box12112_6_gram443_left := by decide +kernel

private def box12112_6_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram443_run0 0 0 2 3 (66624542932225) true).map Grid.toRows)
private def box12112_6_gram443_right : Option (Grid 12) := box12112_6_gram443_rightRows.map Grid.ofRows
private theorem box12112_6_gram443_right_eq : splitChild? row12112Orientation.signs box12112_6_gram443_run0 0 0 2 3 (66624542932225) true = box12112_6_gram443_right := by decide +kernel

private def box12112_6_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram443_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_6_gram444_run0 : Option (Grid 12) := box12112_6_gram444_run0Rows.map Grid.ofRows
private theorem box12112_6_gram444_run0_eq : (box12112_6_gram443_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_6_gram444_run0 := by decide +kernel

private theorem box12112_6_gram444_run : box12112_6_gram443_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_6_gram444_run0 :=
  box12112_6_gram444_run0_eq

def box12112_6_gram444 : Tree 12 := .close 1 0x8632
private theorem box12112_6_gram444_checked : box12112_6_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram443_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram444_run (by decide +kernel)

private def box12112_6_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram443_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_6_gram445_run0 : Option (Grid 12) := box12112_6_gram445_run0Rows.map Grid.ofRows
private theorem box12112_6_gram445_run0_eq : (box12112_6_gram443_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130)) = box12112_6_gram445_run0 := by decide +kernel

private theorem box12112_6_gram445_run : box12112_6_gram443_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5635382518291626532b13281326132513292712130) = box12112_6_gram445_run0 :=
  box12112_6_gram445_run0_eq

def box12112_6_gram445 : Tree 12 := .close 13 0xb1a5a194b5635382518291626532b13281326132513292712130
private theorem box12112_6_gram445_checked : box12112_6_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram443_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram445_run (by decide +kernel)

def box12112_6_gram443 : Tree 12 := .split 30 0xb387b873b832b387b873b263b832b387b873b263b832b387b873b263b387b873b832b263b372b263b37286738173b263763271327283b1207285b063 2 3 (66624542932225) box12112_6_gram444 box12112_6_gram445
private theorem box12112_6_gram443_checked : box12112_6_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram442_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram443_run box12112_6_gram443_left_eq box12112_6_gram443_right_eq box12112_6_gram444_checked box12112_6_gram445_checked

private def box12112_6_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram442_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_6_gram446_run0 : Option (Grid 12) := box12112_6_gram446_run0Rows.map Grid.ofRows
private theorem box12112_6_gram446_run0_eq : (box12112_6_gram442_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_6_gram446_run0 := by decide +kernel

private theorem box12112_6_gram446_run : box12112_6_gram442_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_6_gram446_run0 :=
  box12112_6_gram446_run0_eq

def box12112_6_gram446 : Tree 12 := .close 2 0x86328620
private theorem box12112_6_gram446_checked : box12112_6_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram442_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram446_run (by decide +kernel)

def box12112_6_gram442 : Tree 12 := .split 5 0x75637263768386526532 2 8 (-87423006527693) box12112_6_gram443 box12112_6_gram446
private theorem box12112_6_gram442_checked : box12112_6_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram441_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram442_run box12112_6_gram442_left_eq box12112_6_gram442_right_eq box12112_6_gram443_checked box12112_6_gram446_checked

private def box12112_6_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram441_right.bind (run row12112Orientation.signs 10 0xb263b37272857563b26372637683865265326032))).map Grid.toRows)
private def box12112_6_gram447_run0 : Option (Grid 12) := box12112_6_gram447_run0Rows.map Grid.ofRows
private theorem box12112_6_gram447_run0_eq : (box12112_6_gram441_right.bind (run row12112Orientation.signs 10 0xb263b37272857563b26372637683865265326032)) = box12112_6_gram447_run0 := by decide +kernel

private theorem box12112_6_gram447_run : box12112_6_gram441_right.bind (run row12112Orientation.signs 10 0xb263b37272857563b26372637683865265326032) = box12112_6_gram447_run0 :=
  box12112_6_gram447_run0_eq

private def box12112_6_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram447_run0 0 0 2 8 (-87423006527693) false).map Grid.toRows)
private def box12112_6_gram447_left : Option (Grid 12) := box12112_6_gram447_leftRows.map Grid.ofRows
private theorem box12112_6_gram447_left_eq : splitChild? row12112Orientation.signs box12112_6_gram447_run0 0 0 2 8 (-87423006527693) false = box12112_6_gram447_left := by decide +kernel

private def box12112_6_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram447_run0 0 0 2 8 (-87423006527693) true).map Grid.toRows)
private def box12112_6_gram447_right : Option (Grid 12) := box12112_6_gram447_rightRows.map Grid.ofRows
private theorem box12112_6_gram447_right_eq : splitChild? row12112Orientation.signs box12112_6_gram447_run0 0 0 2 8 (-87423006527693) true = box12112_6_gram447_right := by decide +kernel

private def box12112_6_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram447_left.bind (run row12112Orientation.signs 7 0x32b6b273b372b3627283b263b372))).map Grid.toRows)
private def box12112_6_gram448_run0 : Option (Grid 12) := box12112_6_gram448_run0Rows.map Grid.ofRows
private theorem box12112_6_gram448_run0_eq : (box12112_6_gram447_left.bind (run row12112Orientation.signs 7 0x32b6b273b372b3627283b263b372)) = box12112_6_gram448_run0 := by decide +kernel

private theorem box12112_6_gram448_run : box12112_6_gram447_left.bind (run row12112Orientation.signs 7 0x32b6b273b372b3627283b263b372) = box12112_6_gram448_run0 :=
  box12112_6_gram448_run0_eq

def box12112_6_gram448 : Tree 12 := .close 7 0x32b6b273b372b3627283b263b372
private theorem box12112_6_gram448_checked : box12112_6_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram448_run (by decide +kernel)

private def box12112_6_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram447_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_6_gram449_run0 : Option (Grid 12) := box12112_6_gram449_run0Rows.map Grid.ofRows
private theorem box12112_6_gram449_run0_eq : (box12112_6_gram447_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_6_gram449_run0 := by decide +kernel

private theorem box12112_6_gram449_run : box12112_6_gram447_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_6_gram449_run0 :=
  box12112_6_gram449_run0_eq

def box12112_6_gram449 : Tree 12 := .close 2 0x86328620
private theorem box12112_6_gram449_checked : box12112_6_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram447_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram449_run (by decide +kernel)

def box12112_6_gram447 : Tree 12 := .split 10 0xb263b37272857563b26372637683865265326032 2 8 (-87423006527693) box12112_6_gram448 box12112_6_gram449
private theorem box12112_6_gram447_checked : box12112_6_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram441_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram447_run box12112_6_gram447_left_eq box12112_6_gram447_right_eq box12112_6_gram448_checked box12112_6_gram449_checked

def box12112_6_gram441 : Tree 12 := .split 5 0x51626532613260322130 3 6 (84315997921454) box12112_6_gram442 box12112_6_gram447
private theorem box12112_6_gram441_checked : box12112_6_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram439_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram441_run box12112_6_gram441_left_eq box12112_6_gram441_right_eq box12112_6_gram442_checked box12112_6_gram447_checked

def box12112_6_gram439 : Tree 12 := .split 1 0x6582 2 3 (50025783673697) box12112_6_gram440 box12112_6_gram441
private theorem box12112_6_gram439_checked : box12112_6_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram439_run box12112_6_gram439_left_eq box12112_6_gram439_right_eq box12112_6_gram440_checked box12112_6_gram441_checked

private def box12112_6_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram438_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_6_gram450_run0 : Option (Grid 12) := box12112_6_gram450_run0Rows.map Grid.ofRows
private theorem box12112_6_gram450_run0_eq : (box12112_6_gram438_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_6_gram450_run0 := by decide +kernel

private theorem box12112_6_gram450_run : box12112_6_gram438_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_6_gram450_run0 :=
  box12112_6_gram450_run0_eq

private def box12112_6_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram450_run0 0 0 2 3 (50025783673697) false).map Grid.toRows)
private def box12112_6_gram450_left : Option (Grid 12) := box12112_6_gram450_leftRows.map Grid.ofRows
private theorem box12112_6_gram450_left_eq : splitChild? row12112Orientation.signs box12112_6_gram450_run0 0 0 2 3 (50025783673697) false = box12112_6_gram450_left := by decide +kernel

private def box12112_6_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram450_run0 0 0 2 3 (50025783673697) true).map Grid.toRows)
private def box12112_6_gram450_right : Option (Grid 12) := box12112_6_gram450_rightRows.map Grid.ofRows
private theorem box12112_6_gram450_right_eq : splitChild? row12112Orientation.signs box12112_6_gram450_run0 0 0 2 3 (50025783673697) true = box12112_6_gram450_right := by decide +kernel

private def box12112_6_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram450_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_6_gram451_run0 : Option (Grid 12) := box12112_6_gram451_run0Rows.map Grid.ofRows
private theorem box12112_6_gram451_run0_eq : (box12112_6_gram450_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_6_gram451_run0 := by decide +kernel

private theorem box12112_6_gram451_run : box12112_6_gram450_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_6_gram451_run0 :=
  box12112_6_gram451_run0_eq

def box12112_6_gram451 : Tree 12 := .close 2 0x63526532
private theorem box12112_6_gram451_checked : box12112_6_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram450_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram451_run (by decide +kernel)

private def box12112_6_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram450_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_6_gram452_run0 : Option (Grid 12) := box12112_6_gram452_run0Rows.map Grid.ofRows
private theorem box12112_6_gram452_run0_eq : (box12112_6_gram450_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_6_gram452_run0 := by decide +kernel

private theorem box12112_6_gram452_run : box12112_6_gram450_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_6_gram452_run0 :=
  box12112_6_gram452_run0_eq

def box12112_6_gram452 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_6_gram452_checked : box12112_6_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram450_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram452_run (by decide +kernel)

def box12112_6_gram450 : Tree 12 := .split 1 0x6582 2 3 (50025783673697) box12112_6_gram451 box12112_6_gram452
private theorem box12112_6_gram450_checked : box12112_6_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram450_run box12112_6_gram450_left_eq box12112_6_gram450_right_eq box12112_6_gram451_checked box12112_6_gram452_checked

def box12112_6_gram438 : Tree 12 := .split 2 0x61308673 2 8 (-63891426070676) box12112_6_gram439 box12112_6_gram450
private theorem box12112_6_gram438_checked : box12112_6_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram420_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram438_run box12112_6_gram438_left_eq box12112_6_gram438_right_eq box12112_6_gram439_checked box12112_6_gram450_checked

def box12112_6_gram420 : Tree 12 := .split 0 0x0 3 6 (60163015743189) box12112_6_gram421 box12112_6_gram438
theorem box12112_6_gram420_checked : box12112_6_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram420_run box12112_6_gram420_left_eq box12112_6_gram420_right_eq box12112_6_gram421_checked box12112_6_gram438_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
