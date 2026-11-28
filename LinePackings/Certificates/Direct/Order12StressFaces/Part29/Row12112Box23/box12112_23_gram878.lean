module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram846_right.bind (run row12112Orientation.signs 5 0x51207683506365326032))).map Grid.toRows)
private def box12112_23_gram878_run0 : Option (Grid 12) := box12112_23_gram878_run0Rows.map Grid.ofRows
private theorem box12112_23_gram878_run0_eq : (box12112_23_gram846_right.bind (run row12112Orientation.signs 5 0x51207683506365326032)) = box12112_23_gram878_run0 := by decide +kernel

private theorem box12112_23_gram878_run : box12112_23_gram846_right.bind (run row12112Orientation.signs 5 0x51207683506365326032) = box12112_23_gram878_run0 :=
  box12112_23_gram878_run0_eq

private def box12112_23_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram878_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram878_left : Option (Grid 12) := box12112_23_gram878_leftRows.map Grid.ofRows
private theorem box12112_23_gram878_left_eq : splitChild? row12112Orientation.signs box12112_23_gram878_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram878_left := by decide +kernel

private def box12112_23_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram878_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram878_right : Option (Grid 12) := box12112_23_gram878_rightRows.map Grid.ofRows
private theorem box12112_23_gram878_right_eq : splitChild? row12112Orientation.signs box12112_23_gram878_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram878_right := by decide +kernel

private theorem box12112_23_gram879_run : box12112_23_gram878_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram878_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram878_left

private def box12112_23_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram878_left 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram879_left : Option (Grid 12) := box12112_23_gram879_leftRows.map Grid.ofRows
private theorem box12112_23_gram879_left_eq : splitChild? row12112Orientation.signs box12112_23_gram878_left 0 0 2 3 (74114424315408) false = box12112_23_gram879_left := by decide +kernel

private def box12112_23_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram878_left 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram879_right : Option (Grid 12) := box12112_23_gram879_rightRows.map Grid.ofRows
private theorem box12112_23_gram879_right_eq : splitChild? row12112Orientation.signs box12112_23_gram878_left 0 0 2 3 (74114424315408) true = box12112_23_gram879_right := by decide +kernel

private def box12112_23_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram879_left.bind (run row12112Orientation.signs 8 0x91639362927172635382b16261322130))).map Grid.toRows)
private def box12112_23_gram880_run0 : Option (Grid 12) := box12112_23_gram880_run0Rows.map Grid.ofRows
private theorem box12112_23_gram880_run0_eq : (box12112_23_gram879_left.bind (run row12112Orientation.signs 8 0x91639362927172635382b16261322130)) = box12112_23_gram880_run0 := by decide +kernel

private theorem box12112_23_gram880_run : box12112_23_gram879_left.bind (run row12112Orientation.signs 8 0x91639362927172635382b16261322130) = box12112_23_gram880_run0 :=
  box12112_23_gram880_run0_eq

private def box12112_23_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram880_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram880_left : Option (Grid 12) := box12112_23_gram880_leftRows.map Grid.ofRows
private theorem box12112_23_gram880_left_eq : splitChild? row12112Orientation.signs box12112_23_gram880_run0 0 0 3 6 (54350821577073) false = box12112_23_gram880_left := by decide +kernel

private def box12112_23_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram880_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram880_right : Option (Grid 12) := box12112_23_gram880_rightRows.map Grid.ofRows
private theorem box12112_23_gram880_right_eq : splitChild? row12112Orientation.signs box12112_23_gram880_run0 0 0 3 6 (54350821577073) true = box12112_23_gram880_right := by decide +kernel

private def box12112_23_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram880_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031a2b85386a8b5b863b563b26343b2b37265324251549695865386a194b263b372916265328132513253869286b276768372837263816386327683865265326132))).map Grid.toRows)
private def box12112_23_gram881_run0 : Option (Grid 12) := box12112_23_gram881_run0Rows.map Grid.ofRows
private theorem box12112_23_gram881_run0_eq : (box12112_23_gram880_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031a2b85386a8b5b863b563b26343b2b37265324251549695865386a194b263b372916265328132513253869286b276768372837263816386327683865265326132)) = box12112_23_gram881_run0 := by decide +kernel

private def box12112_23_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram881_run0.bind (run row12112Orientation.signs 18 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031))).map Grid.toRows)
private def box12112_23_gram881_run32 : Option (Grid 12) := box12112_23_gram881_run32Rows.map Grid.ofRows
private theorem box12112_23_gram881_run32_eq : (box12112_23_gram881_run0.bind (run row12112Orientation.signs 18 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031)) = box12112_23_gram881_run32 := by decide +kernel

private theorem box12112_23_gram881_run : box12112_23_gram880_left.bind (run row12112Orientation.signs 50 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031a2b85386a8b5b863b563b26343b2b37265324251549695865386a194b263b372916265328132513253869286b276768372837263816386327683865265326132) = box12112_23_gram881_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031a2b85386a8b5b863b563b26343b2b37265324251549695865386a194b263b372916265328132513253869286b276768372837263816386327683865265326132 box12112_23_gram881_run0_eq (box12112_23_gram881_run32_eq)

def box12112_23_gram881 : Tree 12 := .close 50 0xb1a4a154b432543242b154614251431051ba42a5b1a5b563b372a152b132513240814031a2b85386a8b5b863b563b26343b2b37265324251549695865386a194b263b372916265328132513253869286b276768372837263816386327683865265326132
private theorem box12112_23_gram881_checked : box12112_23_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram880_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram881_run (by decide +kernel)

private def box12112_23_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram880_right.bind (run row12112Orientation.signs 31 0x51bab1a5b563a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b263726391629271728576837563726365326132))).map Grid.toRows)
private def box12112_23_gram882_run0 : Option (Grid 12) := box12112_23_gram882_run0Rows.map Grid.ofRows
private theorem box12112_23_gram882_run0_eq : (box12112_23_gram880_right.bind (run row12112Orientation.signs 31 0x51bab1a5b563a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b263726391629271728576837563726365326132)) = box12112_23_gram882_run0 := by decide +kernel

private theorem box12112_23_gram882_run : box12112_23_gram880_right.bind (run row12112Orientation.signs 31 0x51bab1a5b563a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b263726391629271728576837563726365326132) = box12112_23_gram882_run0 :=
  box12112_23_gram882_run0_eq

def box12112_23_gram882 : Tree 12 := .close 31 0x51bab1a5b563a1526532b1325132a2b85386a8b5b863b563b263b37286328673b263b3727632a1947283b263726391629271728576837563726365326132
private theorem box12112_23_gram882_checked : box12112_23_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram880_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram882_run (by decide +kernel)

def box12112_23_gram880 : Tree 12 := .split 8 0x91639362927172635382b16261322130 3 6 (54350821577073) box12112_23_gram881 box12112_23_gram882
private theorem box12112_23_gram880_checked : box12112_23_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram879_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram880_run box12112_23_gram880_left_eq box12112_23_gram880_right_eq box12112_23_gram881_checked box12112_23_gram882_checked

private def box12112_23_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram879_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130))).map Grid.toRows)
private def box12112_23_gram883_run0 : Option (Grid 12) := box12112_23_gram883_run0Rows.map Grid.ofRows
private theorem box12112_23_gram883_run0_eq : (box12112_23_gram879_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130)) = box12112_23_gram883_run0 := by decide +kernel

private theorem box12112_23_gram883_run : box12112_23_gram879_right.bind (run row12112Orientation.signs 9 0x9163936292717283b1626132513272302130) = box12112_23_gram883_run0 :=
  box12112_23_gram883_run0_eq

private def box12112_23_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram883_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram883_left : Option (Grid 12) := box12112_23_gram883_leftRows.map Grid.ofRows
private theorem box12112_23_gram883_left_eq : splitChild? row12112Orientation.signs box12112_23_gram883_run0 0 0 3 6 (54350821577073) false = box12112_23_gram883_left := by decide +kernel

private def box12112_23_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram883_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram883_right : Option (Grid 12) := box12112_23_gram883_rightRows.map Grid.ofRows
private theorem box12112_23_gram883_right_eq : splitChild? row12112Orientation.signs box12112_23_gram883_run0 0 0 3 6 (54350821577073) true = box12112_23_gram883_right := by decide +kernel

private theorem box12112_23_gram884_run : box12112_23_gram883_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram883_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram883_left

private def box12112_23_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram883_left 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram884_left : Option (Grid 12) := box12112_23_gram884_leftRows.map Grid.ofRows
private theorem box12112_23_gram884_left_eq : splitChild? row12112Orientation.signs box12112_23_gram883_left 0 0 2 8 (-105745263104633) false = box12112_23_gram884_left := by decide +kernel

private def box12112_23_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram883_left 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram884_right : Option (Grid 12) := box12112_23_gram884_rightRows.map Grid.ofRows
private theorem box12112_23_gram884_right_eq : splitChild? row12112Orientation.signs box12112_23_gram883_left 0 0 2 8 (-105745263104633) true = box12112_23_gram884_right := by decide +kernel

private def box12112_23_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram884_left.bind (run row12112Orientation.signs 5 0x72857521728391838132))).map Grid.toRows)
private def box12112_23_gram885_run0 : Option (Grid 12) := box12112_23_gram885_run0Rows.map Grid.ofRows
private theorem box12112_23_gram885_run0_eq : (box12112_23_gram884_left.bind (run row12112Orientation.signs 5 0x72857521728391838132)) = box12112_23_gram885_run0 := by decide +kernel

private theorem box12112_23_gram885_run : box12112_23_gram884_left.bind (run row12112Orientation.signs 5 0x72857521728391838132) = box12112_23_gram885_run0 :=
  box12112_23_gram885_run0_eq

private def box12112_23_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram885_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram885_left : Option (Grid 12) := box12112_23_gram885_leftRows.map Grid.ofRows
private theorem box12112_23_gram885_left_eq : splitChild? row12112Orientation.signs box12112_23_gram885_run0 0 0 2 3 (82126524450899) false = box12112_23_gram885_left := by decide +kernel

private def box12112_23_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram885_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram885_right : Option (Grid 12) := box12112_23_gram885_rightRows.map Grid.ofRows
private theorem box12112_23_gram885_right_eq : splitChild? row12112Orientation.signs box12112_23_gram885_run0 0 0 2 3 (82126524450899) true = box12112_23_gram885_right := by decide +kernel

private def box12112_23_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram885_left.bind (run row12112Orientation.signs 18 0x619464304063403143214391421091834253538293628152813261325132603292712130))).map Grid.toRows)
private def box12112_23_gram886_run0 : Option (Grid 12) := box12112_23_gram886_run0Rows.map Grid.ofRows
private theorem box12112_23_gram886_run0_eq : (box12112_23_gram885_left.bind (run row12112Orientation.signs 18 0x619464304063403143214391421091834253538293628152813261325132603292712130)) = box12112_23_gram886_run0 := by decide +kernel

private theorem box12112_23_gram886_run : box12112_23_gram885_left.bind (run row12112Orientation.signs 18 0x619464304063403143214391421091834253538293628152813261325132603292712130) = box12112_23_gram886_run0 :=
  box12112_23_gram886_run0_eq

def box12112_23_gram886 : Tree 12 := .close 18 0x619464304063403143214391421091834253538293628152813261325132603292712130
private theorem box12112_23_gram886_checked : box12112_23_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram885_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram886_run (by decide +kernel)

private def box12112_23_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram885_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130))).map Grid.toRows)
private def box12112_23_gram887_run0 : Option (Grid 12) := box12112_23_gram887_run0Rows.map Grid.ofRows
private theorem box12112_23_gram887_run0_eq : (box12112_23_gram885_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130)) = box12112_23_gram887_run0 := by decide +kernel

private theorem box12112_23_gram887_run : box12112_23_gram885_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613260322130) = box12112_23_gram887_run0 :=
  box12112_23_gram887_run0_eq

def box12112_23_gram887 : Tree 12 := .close 12 0x619464304031432143914210918393628132613260322130
private theorem box12112_23_gram887_checked : box12112_23_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram885_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram887_run (by decide +kernel)

def box12112_23_gram885 : Tree 12 := .split 5 0x72857521728391838132 2 3 (82126524450899) box12112_23_gram886 box12112_23_gram887
private theorem box12112_23_gram885_checked : box12112_23_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram884_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram885_run box12112_23_gram885_left_eq box12112_23_gram885_right_eq box12112_23_gram886_checked box12112_23_gram887_checked

private def box12112_23_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram884_right.bind (run row12112Orientation.signs 9 0xb263b3727283b26372818132815251325382))).map Grid.toRows)
private def box12112_23_gram888_run0 : Option (Grid 12) := box12112_23_gram888_run0Rows.map Grid.ofRows
private theorem box12112_23_gram888_run0_eq : (box12112_23_gram884_right.bind (run row12112Orientation.signs 9 0xb263b3727283b26372818132815251325382)) = box12112_23_gram888_run0 := by decide +kernel

private theorem box12112_23_gram888_run : box12112_23_gram884_right.bind (run row12112Orientation.signs 9 0xb263b3727283b26372818132815251325382) = box12112_23_gram888_run0 :=
  box12112_23_gram888_run0_eq

private def box12112_23_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram888_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram888_left : Option (Grid 12) := box12112_23_gram888_leftRows.map Grid.ofRows
private theorem box12112_23_gram888_left_eq : splitChild? row12112Orientation.signs box12112_23_gram888_run0 0 0 2 3 (82126524450899) false = box12112_23_gram888_left := by decide +kernel

private def box12112_23_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram888_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram888_right : Option (Grid 12) := box12112_23_gram888_rightRows.map Grid.ofRows
private theorem box12112_23_gram888_right_eq : splitChild? row12112Orientation.signs box12112_23_gram888_run0 0 0 2 3 (82126524450899) true = box12112_23_gram888_right := by decide +kernel

private def box12112_23_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram888_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b372b172916265328132713261322130))).map Grid.toRows)
private def box12112_23_gram889_run0 : Option (Grid 12) := box12112_23_gram889_run0Rows.map Grid.ofRows
private theorem box12112_23_gram889_run0_eq : (box12112_23_gram888_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b372b172916265328132713261322130)) = box12112_23_gram889_run0 := by decide +kernel

private theorem box12112_23_gram889_run : box12112_23_gram888_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b372b172916265328132713261322130) = box12112_23_gram889_run0 :=
  box12112_23_gram889_run0_eq

def box12112_23_gram889 : Tree 12 := .close 13 0xb1a5a194b56353825182b372b172916265328132713261322130
private theorem box12112_23_gram889_checked : box12112_23_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram888_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram889_run (by decide +kernel)

private def box12112_23_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram888_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635182b372916265328132613251322130))).map Grid.toRows)
private def box12112_23_gram890_run0 : Option (Grid 12) := box12112_23_gram890_run0Rows.map Grid.ofRows
private theorem box12112_23_gram890_run0_eq : (box12112_23_gram888_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635182b372916265328132613251322130)) = box12112_23_gram890_run0 := by decide +kernel

private theorem box12112_23_gram890_run : box12112_23_gram888_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635182b372916265328132613251322130) = box12112_23_gram890_run0 :=
  box12112_23_gram890_run0_eq

def box12112_23_gram890 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2635182b372916265328132613251322130
private theorem box12112_23_gram890_checked : box12112_23_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram888_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram890_run (by decide +kernel)

def box12112_23_gram888 : Tree 12 := .split 9 0xb263b3727283b26372818132815251325382 2 3 (82126524450899) box12112_23_gram889 box12112_23_gram890
private theorem box12112_23_gram888_checked : box12112_23_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram884_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram888_run box12112_23_gram888_left_eq box12112_23_gram888_right_eq box12112_23_gram889_checked box12112_23_gram890_checked

def box12112_23_gram884 : Tree 12 := .split 0 0x0 2 8 (-105745263104633) box12112_23_gram885 box12112_23_gram888
private theorem box12112_23_gram884_checked : box12112_23_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram883_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram884_run box12112_23_gram884_left_eq box12112_23_gram884_right_eq box12112_23_gram885_checked box12112_23_gram888_checked

private def box12112_23_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram883_right.bind (run row12112Orientation.signs 7 0x726376837563b263916265326132))).map Grid.toRows)
private def box12112_23_gram891_run0 : Option (Grid 12) := box12112_23_gram891_run0Rows.map Grid.ofRows
private theorem box12112_23_gram891_run0_eq : (box12112_23_gram883_right.bind (run row12112Orientation.signs 7 0x726376837563b263916265326132)) = box12112_23_gram891_run0 := by decide +kernel

private theorem box12112_23_gram891_run : box12112_23_gram883_right.bind (run row12112Orientation.signs 7 0x726376837563b263916265326132) = box12112_23_gram891_run0 :=
  box12112_23_gram891_run0_eq

private def box12112_23_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram891_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram891_left : Option (Grid 12) := box12112_23_gram891_leftRows.map Grid.ofRows
private theorem box12112_23_gram891_left_eq : splitChild? row12112Orientation.signs box12112_23_gram891_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram891_left := by decide +kernel

private def box12112_23_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram891_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram891_right : Option (Grid 12) := box12112_23_gram891_rightRows.map Grid.ofRows
private theorem box12112_23_gram891_right_eq : splitChild? row12112Orientation.signs box12112_23_gram891_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram891_right := by decide +kernel

private def box12112_23_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram891_left.bind (run row12112Orientation.signs 8 0x40314391728593629271752172857283))).map Grid.toRows)
private def box12112_23_gram892_run0 : Option (Grid 12) := box12112_23_gram892_run0Rows.map Grid.ofRows
private theorem box12112_23_gram892_run0_eq : (box12112_23_gram891_left.bind (run row12112Orientation.signs 8 0x40314391728593629271752172857283)) = box12112_23_gram892_run0 := by decide +kernel

private theorem box12112_23_gram892_run : box12112_23_gram891_left.bind (run row12112Orientation.signs 8 0x40314391728593629271752172857283) = box12112_23_gram892_run0 :=
  box12112_23_gram892_run0_eq

private def box12112_23_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram892_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram892_left : Option (Grid 12) := box12112_23_gram892_leftRows.map Grid.ofRows
private theorem box12112_23_gram892_left_eq : splitChild? row12112Orientation.signs box12112_23_gram892_run0 0 0 2 3 (82126524450899) false = box12112_23_gram892_left := by decide +kernel

private def box12112_23_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram892_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram892_right : Option (Grid 12) := box12112_23_gram892_rightRows.map Grid.ofRows
private theorem box12112_23_gram892_right_eq : splitChild? row12112Orientation.signs box12112_23_gram892_run0 0 0 2 3 (82126524450899) true = box12112_23_gram892_right := by decide +kernel

private def box12112_23_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram892_left.bind (run row12112Orientation.signs 32 0x42b3b463b263426343b2b472b372b43264814281862174214321423042104285748372837183b2638453b37281325461403143217285b2634253b3728152653251324391752142107285728371837563b2635382b3729162815265328132613251322130))).map Grid.toRows)
private def box12112_23_gram893_run0 : Option (Grid 12) := box12112_23_gram893_run0Rows.map Grid.ofRows
private theorem box12112_23_gram893_run0_eq : (box12112_23_gram892_left.bind (run row12112Orientation.signs 32 0x42b3b463b263426343b2b472b372b43264814281862174214321423042104285748372837183b2638453b37281325461403143217285b2634253b3728152653251324391752142107285728371837563b2635382b3729162815265328132613251322130)) = box12112_23_gram893_run0 := by decide +kernel

private def box12112_23_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram893_run0.bind (run row12112Orientation.signs 18 0x42b3b463b263426343b2b472b372b4326481428186217421432142304210428574837283))).map Grid.toRows)
private def box12112_23_gram893_run32 : Option (Grid 12) := box12112_23_gram893_run32Rows.map Grid.ofRows
private theorem box12112_23_gram893_run32_eq : (box12112_23_gram893_run0.bind (run row12112Orientation.signs 18 0x42b3b463b263426343b2b472b372b4326481428186217421432142304210428574837283)) = box12112_23_gram893_run32 := by decide +kernel

private theorem box12112_23_gram893_run : box12112_23_gram892_left.bind (run row12112Orientation.signs 50 0x42b3b463b263426343b2b472b372b43264814281862174214321423042104285748372837183b2638453b37281325461403143217285b2634253b3728152653251324391752142107285728371837563b2635382b3729162815265328132613251322130) = box12112_23_gram893_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x42b3b463b263426343b2b472b372b43264814281862174214321423042104285748372837183b2638453b37281325461403143217285b2634253b3728152653251324391752142107285728371837563b2635382b3729162815265328132613251322130 box12112_23_gram893_run0_eq (box12112_23_gram893_run32_eq)

def box12112_23_gram893 : Tree 12 := .close 50 0x42b3b463b263426343b2b472b372b43264814281862174214321423042104285748372837183b2638453b37281325461403143217285b2634253b3728152653251324391752142107285728371837563b2635382b3729162815265328132613251322130
private theorem box12112_23_gram893_checked : box12112_23_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram892_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram893_run (by decide +kernel)

private def box12112_23_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram892_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914251421091626132513260322130))).map Grid.toRows)
private def box12112_23_gram894_run0 : Option (Grid 12) := box12112_23_gram894_run0Rows.map Grid.ofRows
private theorem box12112_23_gram894_run0_eq : (box12112_23_gram892_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914251421091626132513260322130)) = box12112_23_gram894_run0 := by decide +kernel

private theorem box12112_23_gram894_run : box12112_23_gram892_right.bind (run row12112Orientation.signs 13 0x6194643040634031432143914251421091626132513260322130) = box12112_23_gram894_run0 :=
  box12112_23_gram894_run0_eq

def box12112_23_gram894 : Tree 12 := .close 13 0x6194643040634031432143914251421091626132513260322130
private theorem box12112_23_gram894_checked : box12112_23_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram892_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram894_run (by decide +kernel)

def box12112_23_gram892 : Tree 12 := .split 8 0x40314391728593629271752172857283 2 3 (82126524450899) box12112_23_gram893 box12112_23_gram894
private theorem box12112_23_gram892_checked : box12112_23_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram891_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram892_run box12112_23_gram892_left_eq box12112_23_gram892_right_eq box12112_23_gram893_checked box12112_23_gram894_checked

private def box12112_23_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram891_right.bind (run row12112Orientation.signs 32 0xb142b43242818431432142104296b132648164516480403143b2b3724391b263b37293624251549695869286b26365825182b372863281327283865281526532513272854285758375635382))).map Grid.toRows)
private def box12112_23_gram895_run0 : Option (Grid 12) := box12112_23_gram895_run0Rows.map Grid.ofRows
private theorem box12112_23_gram895_run0_eq : (box12112_23_gram891_right.bind (run row12112Orientation.signs 32 0xb142b43242818431432142104296b132648164516480403143b2b3724391b263b37293624251549695869286b26365825182b372863281327283865281526532513272854285758375635382)) = box12112_23_gram895_run0 := by decide +kernel

private def box12112_23_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram895_run0.bind (run row12112Orientation.signs 6 0xb142b4324281843143214210))).map Grid.toRows)
private def box12112_23_gram895_run32 : Option (Grid 12) := box12112_23_gram895_run32Rows.map Grid.ofRows
private theorem box12112_23_gram895_run32_eq : (box12112_23_gram895_run0.bind (run row12112Orientation.signs 6 0xb142b4324281843143214210)) = box12112_23_gram895_run32 := by decide +kernel

private theorem box12112_23_gram895_run : box12112_23_gram891_right.bind (run row12112Orientation.signs 38 0xb142b43242818431432142104296b132648164516480403143b2b3724391b263b37293624251549695869286b26365825182b372863281327283865281526532513272854285758375635382) = box12112_23_gram895_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb142b43242818431432142104296b132648164516480403143b2b3724391b263b37293624251549695869286b26365825182b372863281327283865281526532513272854285758375635382 box12112_23_gram895_run0_eq (box12112_23_gram895_run32_eq)

def box12112_23_gram895 : Tree 12 := .close 38 0xb142b43242818431432142104296b132648164516480403143b2b3724391b263b37293624251549695869286b26365825182b372863281327283865281526532513272854285758375635382
private theorem box12112_23_gram895_checked : box12112_23_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram891_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram895_run (by decide +kernel)

def box12112_23_gram891 : Tree 12 := .split 7 0x726376837563b263916265326132 2 8 (-105745263104633) box12112_23_gram892 box12112_23_gram895
private theorem box12112_23_gram891_checked : box12112_23_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram883_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram891_run box12112_23_gram891_left_eq box12112_23_gram891_right_eq box12112_23_gram892_checked box12112_23_gram895_checked

def box12112_23_gram883 : Tree 12 := .split 9 0x9163936292717283b1626132513272302130 3 6 (54350821577073) box12112_23_gram884 box12112_23_gram891
private theorem box12112_23_gram883_checked : box12112_23_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram879_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram883_run box12112_23_gram883_left_eq box12112_23_gram883_right_eq box12112_23_gram884_checked box12112_23_gram891_checked

def box12112_23_gram879 : Tree 12 := .split 0 0x0 2 3 (74114424315408) box12112_23_gram880 box12112_23_gram883
private theorem box12112_23_gram879_checked : box12112_23_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram878_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram879_run box12112_23_gram879_left_eq box12112_23_gram879_right_eq box12112_23_gram880_checked box12112_23_gram883_checked

private def box12112_23_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram878_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_23_gram896_run0 : Option (Grid 12) := box12112_23_gram896_run0Rows.map Grid.ofRows
private theorem box12112_23_gram896_run0_eq : (box12112_23_gram878_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_23_gram896_run0 := by decide +kernel

private theorem box12112_23_gram896_run : box12112_23_gram878_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_23_gram896_run0 :=
  box12112_23_gram896_run0_eq

private def box12112_23_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram896_run0 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram896_left : Option (Grid 12) := box12112_23_gram896_leftRows.map Grid.ofRows
private theorem box12112_23_gram896_left_eq : splitChild? row12112Orientation.signs box12112_23_gram896_run0 0 0 2 3 (74114424315408) false = box12112_23_gram896_left := by decide +kernel

private def box12112_23_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram896_run0 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram896_right : Option (Grid 12) := box12112_23_gram896_rightRows.map Grid.ofRows
private theorem box12112_23_gram896_right_eq : splitChild? row12112Orientation.signs box12112_23_gram896_run0 0 0 2 3 (74114424315408) true = box12112_23_gram896_right := by decide +kernel

private def box12112_23_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram896_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_23_gram897_run0 : Option (Grid 12) := box12112_23_gram897_run0Rows.map Grid.ofRows
private theorem box12112_23_gram897_run0_eq : (box12112_23_gram896_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_23_gram897_run0 := by decide +kernel

private theorem box12112_23_gram897_run : box12112_23_gram896_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_23_gram897_run0 :=
  box12112_23_gram897_run0_eq

def box12112_23_gram897 : Tree 12 := .close 1 0x8632
private theorem box12112_23_gram897_checked : box12112_23_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram896_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram897_run (by decide +kernel)

private def box12112_23_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram896_right.bind (run row12112Orientation.signs 22 0x8142428184614251213054969586328684658163658263826182863265328621538251828132613251322130))).map Grid.toRows)
private def box12112_23_gram898_run0 : Option (Grid 12) := box12112_23_gram898_run0Rows.map Grid.ofRows
private theorem box12112_23_gram898_run0_eq : (box12112_23_gram896_right.bind (run row12112Orientation.signs 22 0x8142428184614251213054969586328684658163658263826182863265328621538251828132613251322130)) = box12112_23_gram898_run0 := by decide +kernel

private theorem box12112_23_gram898_run : box12112_23_gram896_right.bind (run row12112Orientation.signs 22 0x8142428184614251213054969586328684658163658263826182863265328621538251828132613251322130) = box12112_23_gram898_run0 :=
  box12112_23_gram898_run0_eq

def box12112_23_gram898 : Tree 12 := .close 22 0x8142428184614251213054969586328684658163658263826182863265328621538251828132613251322130
private theorem box12112_23_gram898_checked : box12112_23_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram896_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram898_run (by decide +kernel)

def box12112_23_gram896 : Tree 12 := .split 2 0x42858652 2 3 (74114424315408) box12112_23_gram897 box12112_23_gram898
private theorem box12112_23_gram896_checked : box12112_23_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram878_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram896_run box12112_23_gram896_left_eq box12112_23_gram896_right_eq box12112_23_gram897_checked box12112_23_gram898_checked

def box12112_23_gram878 : Tree 12 := .split 5 0x51207683506365326032 2 8 (-94359057447180) box12112_23_gram879 box12112_23_gram896
theorem box12112_23_gram878_checked : box12112_23_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram846_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram878_run box12112_23_gram878_left_eq box12112_23_gram878_right_eq box12112_23_gram879_checked box12112_23_gram896_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
