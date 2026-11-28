module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box03.Bounds

/-! # Gram checks for row 18909 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_3_gram36_run : box18909_3_gram22_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram22_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram22_right

private def box18909_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram22_right 0 0 3 9 (-56820532383263) false).map Grid.toRows)
private def box18909_3_gram36_left : Option (Grid 12) := box18909_3_gram36_leftRows.map Grid.ofRows
private theorem box18909_3_gram36_left_eq : splitChild? row18909Orientation.signs box18909_3_gram22_right 0 0 3 9 (-56820532383263) false = box18909_3_gram36_left := by decide +kernel

private def box18909_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram22_right 0 0 3 9 (-56820532383263) true).map Grid.toRows)
private def box18909_3_gram36_right : Option (Grid 12) := box18909_3_gram36_rightRows.map Grid.ofRows
private theorem box18909_3_gram36_right_eq : splitChild? row18909Orientation.signs box18909_3_gram22_right 0 0 3 9 (-56820532383263) true = box18909_3_gram36_right := by decide +kernel

private def box18909_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram36_left.bind (run row18909Orientation.signs 2 0x63979253))).map Grid.toRows)
private def box18909_3_gram37_run0 : Option (Grid 12) := box18909_3_gram37_run0Rows.map Grid.ofRows
private theorem box18909_3_gram37_run0_eq : (box18909_3_gram36_left.bind (run row18909Orientation.signs 2 0x63979253)) = box18909_3_gram37_run0 := by decide +kernel

private theorem box18909_3_gram37_run : box18909_3_gram36_left.bind (run row18909Orientation.signs 2 0x63979253) = box18909_3_gram37_run0 :=
  box18909_3_gram37_run0_eq

private def box18909_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram37_run0 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram37_left : Option (Grid 12) := box18909_3_gram37_leftRows.map Grid.ofRows
private theorem box18909_3_gram37_left_eq : splitChild? row18909Orientation.signs box18909_3_gram37_run0 0 0 1 9 (48443721985747) false = box18909_3_gram37_left := by decide +kernel

private def box18909_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram37_run0 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram37_right : Option (Grid 12) := box18909_3_gram37_rightRows.map Grid.ofRows
private theorem box18909_3_gram37_right_eq : splitChild? row18909Orientation.signs box18909_3_gram37_run0 0 0 1 9 (48443721985747) true = box18909_3_gram37_right := by decide +kernel

private def box18909_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram37_left.bind (run row18909Orientation.signs 4 0x6194725375917491))).map Grid.toRows)
private def box18909_3_gram38_run0 : Option (Grid 12) := box18909_3_gram38_run0Rows.map Grid.ofRows
private theorem box18909_3_gram38_run0_eq : (box18909_3_gram37_left.bind (run row18909Orientation.signs 4 0x6194725375917491)) = box18909_3_gram38_run0 := by decide +kernel

private theorem box18909_3_gram38_run : box18909_3_gram37_left.bind (run row18909Orientation.signs 4 0x6194725375917491) = box18909_3_gram38_run0 :=
  box18909_3_gram38_run0_eq

private def box18909_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram38_run0 0 0 5 9 (23564988038945) false).map Grid.toRows)
private def box18909_3_gram38_left : Option (Grid 12) := box18909_3_gram38_leftRows.map Grid.ofRows
private theorem box18909_3_gram38_left_eq : splitChild? row18909Orientation.signs box18909_3_gram38_run0 0 0 5 9 (23564988038945) false = box18909_3_gram38_left := by decide +kernel

private def box18909_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram38_run0 0 0 5 9 (23564988038945) true).map Grid.toRows)
private def box18909_3_gram38_right : Option (Grid 12) := box18909_3_gram38_rightRows.map Grid.ofRows
private theorem box18909_3_gram38_right_eq : splitChild? row18909Orientation.signs box18909_3_gram38_run0 0 0 5 9 (23564988038945) true = box18909_3_gram38_right := by decide +kernel

private def box18909_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram38_left.bind (run row18909Orientation.signs 3 0x729190519253))).map Grid.toRows)
private def box18909_3_gram39_run0 : Option (Grid 12) := box18909_3_gram39_run0Rows.map Grid.ofRows
private theorem box18909_3_gram39_run0_eq : (box18909_3_gram38_left.bind (run row18909Orientation.signs 3 0x729190519253)) = box18909_3_gram39_run0 := by decide +kernel

private theorem box18909_3_gram39_run : box18909_3_gram38_left.bind (run row18909Orientation.signs 3 0x729190519253) = box18909_3_gram39_run0 :=
  box18909_3_gram39_run0_eq

private def box18909_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram39_run0 0 0 3 9 (-76816665996574) false).map Grid.toRows)
private def box18909_3_gram39_left : Option (Grid 12) := box18909_3_gram39_leftRows.map Grid.ofRows
private theorem box18909_3_gram39_left_eq : splitChild? row18909Orientation.signs box18909_3_gram39_run0 0 0 3 9 (-76816665996574) false = box18909_3_gram39_left := by decide +kernel

private def box18909_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram39_run0 0 0 3 9 (-76816665996574) true).map Grid.toRows)
private def box18909_3_gram39_right : Option (Grid 12) := box18909_3_gram39_rightRows.map Grid.ofRows
private theorem box18909_3_gram39_right_eq : splitChild? row18909Orientation.signs box18909_3_gram39_run0 0 0 3 9 (-76816665996574) true = box18909_3_gram39_right := by decide +kernel

private def box18909_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram39_left.bind (run row18909Orientation.signs 12 0x729372967693925363902153605290515031639771935391))).map Grid.toRows)
private def box18909_3_gram40_run0 : Option (Grid 12) := box18909_3_gram40_run0Rows.map Grid.ofRows
private theorem box18909_3_gram40_run0_eq : (box18909_3_gram39_left.bind (run row18909Orientation.signs 12 0x729372967693925363902153605290515031639771935391)) = box18909_3_gram40_run0 := by decide +kernel

private theorem box18909_3_gram40_run : box18909_3_gram39_left.bind (run row18909Orientation.signs 12 0x729372967693925363902153605290515031639771935391) = box18909_3_gram40_run0 :=
  box18909_3_gram40_run0_eq

private def box18909_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram40_run0 0 0 1 9 (32635993571194) false).map Grid.toRows)
private def box18909_3_gram40_left : Option (Grid 12) := box18909_3_gram40_leftRows.map Grid.ofRows
private theorem box18909_3_gram40_left_eq : splitChild? row18909Orientation.signs box18909_3_gram40_run0 0 0 1 9 (32635993571194) false = box18909_3_gram40_left := by decide +kernel

private def box18909_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram40_run0 0 0 1 9 (32635993571194) true).map Grid.toRows)
private def box18909_3_gram40_right : Option (Grid 12) := box18909_3_gram40_rightRows.map Grid.ofRows
private theorem box18909_3_gram40_right_eq : splitChild? row18909Orientation.signs box18909_3_gram40_run0 0 0 1 9 (32635993571194) true = box18909_3_gram40_right := by decide +kernel

private def box18909_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram40_left.bind (run row18909Orientation.signs 32 0x82b6b29692768695b2658594b563726398539253b56263526532769165916391854182319840823021303210b296219661947193814363726172769154915391439190516120))).map Grid.toRows)
private def box18909_3_gram41_run0 : Option (Grid 12) := box18909_3_gram41_run0Rows.map Grid.ofRows
private theorem box18909_3_gram41_run0_eq : (box18909_3_gram40_left.bind (run row18909Orientation.signs 32 0x82b6b29692768695b2658594b563726398539253b56263526532769165916391854182319840823021303210b296219661947193814363726172769154915391439190516120)) = box18909_3_gram41_run0 := by decide +kernel

private def box18909_3_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram41_run0.bind (run row18909Orientation.signs 3 0x82b6b2969276))).map Grid.toRows)
private def box18909_3_gram41_run32 : Option (Grid 12) := box18909_3_gram41_run32Rows.map Grid.ofRows
private theorem box18909_3_gram41_run32_eq : (box18909_3_gram41_run0.bind (run row18909Orientation.signs 3 0x82b6b2969276)) = box18909_3_gram41_run32 := by decide +kernel

private theorem box18909_3_gram41_run : box18909_3_gram40_left.bind (run row18909Orientation.signs 35 0x82b6b29692768695b2658594b563726398539253b56263526532769165916391854182319840823021303210b296219661947193814363726172769154915391439190516120) = box18909_3_gram41_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x82b6b29692768695b2658594b563726398539253b56263526532769165916391854182319840823021303210b296219661947193814363726172769154915391439190516120 box18909_3_gram41_run0_eq (box18909_3_gram41_run32_eq)

def box18909_3_gram41 : Tree 12 := .close 35 0x82b6b29692768695b2658594b563726398539253b56263526532769165916391854182319840823021303210b296219661947193814363726172769154915391439190516120
private theorem box18909_3_gram41_checked : box18909_3_gram41.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram41_run (by decide +kernel)

private def box18909_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram40_right.bind (run row18909Orientation.signs 16 0x6291926192312130321021966194649392636392637261727691439161203210))).map Grid.toRows)
private def box18909_3_gram42_run0 : Option (Grid 12) := box18909_3_gram42_run0Rows.map Grid.ofRows
private theorem box18909_3_gram42_run0_eq : (box18909_3_gram40_right.bind (run row18909Orientation.signs 16 0x6291926192312130321021966194649392636392637261727691439161203210)) = box18909_3_gram42_run0 := by decide +kernel

private theorem box18909_3_gram42_run : box18909_3_gram40_right.bind (run row18909Orientation.signs 16 0x6291926192312130321021966194649392636392637261727691439161203210) = box18909_3_gram42_run0 :=
  box18909_3_gram42_run0_eq

def box18909_3_gram42 : Tree 12 := .close 16 0x6291926192312130321021966194649392636392637261727691439161203210
private theorem box18909_3_gram42_checked : box18909_3_gram42.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram42_run (by decide +kernel)

def box18909_3_gram40 : Tree 12 := .split 12 0x729372967693925363902153605290515031639771935391 1 9 (32635993571194) box18909_3_gram41 box18909_3_gram42
private theorem box18909_3_gram40_checked : box18909_3_gram40.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram39_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram40_run box18909_3_gram40_left_eq box18909_3_gram40_right_eq box18909_3_gram41_checked box18909_3_gram42_checked

private def box18909_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram39_right.bind (run row18909Orientation.signs 7 0x7693729363906092925353919031))).map Grid.toRows)
private def box18909_3_gram43_run0 : Option (Grid 12) := box18909_3_gram43_run0Rows.map Grid.ofRows
private theorem box18909_3_gram43_run0_eq : (box18909_3_gram39_right.bind (run row18909Orientation.signs 7 0x7693729363906092925353919031)) = box18909_3_gram43_run0 := by decide +kernel

private theorem box18909_3_gram43_run : box18909_3_gram39_right.bind (run row18909Orientation.signs 7 0x7693729363906092925353919031) = box18909_3_gram43_run0 :=
  box18909_3_gram43_run0_eq

private def box18909_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram43_run0 0 0 1 9 (32635993571194) false).map Grid.toRows)
private def box18909_3_gram43_left : Option (Grid 12) := box18909_3_gram43_leftRows.map Grid.ofRows
private theorem box18909_3_gram43_left_eq : splitChild? row18909Orientation.signs box18909_3_gram43_run0 0 0 1 9 (32635993571194) false = box18909_3_gram43_left := by decide +kernel

private def box18909_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram43_run0 0 0 1 9 (32635993571194) true).map Grid.toRows)
private def box18909_3_gram43_right : Option (Grid 12) := box18909_3_gram43_rightRows.map Grid.ofRows
private theorem box18909_3_gram43_right_eq : splitChild? row18909Orientation.signs box18909_3_gram43_run0 0 0 1 9 (32635993571194) true = box18909_3_gram43_right := by decide +kernel

private def box18909_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram43_left.bind (run row18909Orientation.signs 32 0x618381436132863143218650854021303210549642962196649563958194985364539253617263526052653276916591405185415031502121303210729643958194619492532153639263726172769154915391439172916120))).map Grid.toRows)
private def box18909_3_gram44_run0 : Option (Grid 12) := box18909_3_gram44_run0Rows.map Grid.ofRows
private theorem box18909_3_gram44_run0_eq : (box18909_3_gram43_left.bind (run row18909Orientation.signs 32 0x618381436132863143218650854021303210549642962196649563958194985364539253617263526052653276916591405185415031502121303210729643958194619492532153639263726172769154915391439172916120)) = box18909_3_gram44_run0 := by decide +kernel

private def box18909_3_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram44_run0.bind (run row18909Orientation.signs 13 0x6183814361328631432186508540213032105496429621966495))).map Grid.toRows)
private def box18909_3_gram44_run32 : Option (Grid 12) := box18909_3_gram44_run32Rows.map Grid.ofRows
private theorem box18909_3_gram44_run32_eq : (box18909_3_gram44_run0.bind (run row18909Orientation.signs 13 0x6183814361328631432186508540213032105496429621966495)) = box18909_3_gram44_run32 := by decide +kernel

private theorem box18909_3_gram44_run : box18909_3_gram43_left.bind (run row18909Orientation.signs 45 0x618381436132863143218650854021303210549642962196649563958194985364539253617263526052653276916591405185415031502121303210729643958194619492532153639263726172769154915391439172916120) = box18909_3_gram44_run32 :=
  run_from_eq row18909Orientation.signs 32 13 0x618381436132863143218650854021303210549642962196649563958194985364539253617263526052653276916591405185415031502121303210729643958194619492532153639263726172769154915391439172916120 box18909_3_gram44_run0_eq (box18909_3_gram44_run32_eq)

def box18909_3_gram44 : Tree 12 := .close 45 0x618381436132863143218650854021303210549642962196649563958194985364539253617263526052653276916591405185415031502121303210729643958194619492532153639263726172769154915391439172916120
private theorem box18909_3_gram44_checked : box18909_3_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram43_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram44_run (by decide +kernel)

private def box18909_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram43_right.bind (run row18909Orientation.signs 19 0x3120219661946493637261727691612032107296439571939253215360925491539143919031))).map Grid.toRows)
private def box18909_3_gram45_run0 : Option (Grid 12) := box18909_3_gram45_run0Rows.map Grid.ofRows
private theorem box18909_3_gram45_run0_eq : (box18909_3_gram43_right.bind (run row18909Orientation.signs 19 0x3120219661946493637261727691612032107296439571939253215360925491539143919031)) = box18909_3_gram45_run0 := by decide +kernel

private theorem box18909_3_gram45_run : box18909_3_gram43_right.bind (run row18909Orientation.signs 19 0x3120219661946493637261727691612032107296439571939253215360925491539143919031) = box18909_3_gram45_run0 :=
  box18909_3_gram45_run0_eq

def box18909_3_gram45 : Tree 12 := .close 19 0x3120219661946493637261727691612032107296439571939253215360925491539143919031
private theorem box18909_3_gram45_checked : box18909_3_gram45.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram45_run (by decide +kernel)

def box18909_3_gram43 : Tree 12 := .split 7 0x7693729363906092925353919031 1 9 (32635993571194) box18909_3_gram44 box18909_3_gram45
private theorem box18909_3_gram43_checked : box18909_3_gram43.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram39_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram43_run box18909_3_gram43_left_eq box18909_3_gram43_right_eq box18909_3_gram44_checked box18909_3_gram45_checked

def box18909_3_gram39 : Tree 12 := .split 3 0x729190519253 3 9 (-76816665996574) box18909_3_gram40 box18909_3_gram43
private theorem box18909_3_gram39_checked : box18909_3_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram38_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram39_run box18909_3_gram39_left_eq box18909_3_gram39_right_eq box18909_3_gram40_checked box18909_3_gram43_checked

private def box18909_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram38_right.bind (run row18909Orientation.signs 4 0x5491729192519051))).map Grid.toRows)
private def box18909_3_gram46_run0 : Option (Grid 12) := box18909_3_gram46_run0Rows.map Grid.ofRows
private theorem box18909_3_gram46_run0_eq : (box18909_3_gram38_right.bind (run row18909Orientation.signs 4 0x5491729192519051)) = box18909_3_gram46_run0 := by decide +kernel

private theorem box18909_3_gram46_run : box18909_3_gram38_right.bind (run row18909Orientation.signs 4 0x5491729192519051) = box18909_3_gram46_run0 :=
  box18909_3_gram46_run0_eq

private def box18909_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram46_run0 0 0 3 9 (-76816665996574) false).map Grid.toRows)
private def box18909_3_gram46_left : Option (Grid 12) := box18909_3_gram46_leftRows.map Grid.ofRows
private theorem box18909_3_gram46_left_eq : splitChild? row18909Orientation.signs box18909_3_gram46_run0 0 0 3 9 (-76816665996574) false = box18909_3_gram46_left := by decide +kernel

private def box18909_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram46_run0 0 0 3 9 (-76816665996574) true).map Grid.toRows)
private def box18909_3_gram46_right : Option (Grid 12) := box18909_3_gram46_rightRows.map Grid.ofRows
private theorem box18909_3_gram46_right_eq : splitChild? row18909Orientation.signs box18909_3_gram46_run0 0 0 3 9 (-76816665996574) true = box18909_3_gram46_right := by decide +kernel

private def box18909_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram46_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a9718541639063977193814343919031))).map Grid.toRows)
private def box18909_3_gram47_run0 : Option (Grid 12) := box18909_3_gram47_run0Rows.map Grid.ofRows
private theorem box18909_3_gram47_run0_eq : (box18909_3_gram46_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a9718541639063977193814343919031)) = box18909_3_gram47_run0 := by decide +kernel

private theorem box18909_3_gram47_run : box18909_3_gram46_left.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a9718541639063977193814343919031) = box18909_3_gram47_run0 :=
  box18909_3_gram47_run0_eq

private def box18909_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram47_run0 0 0 1 9 (32635993571194) false).map Grid.toRows)
private def box18909_3_gram47_left : Option (Grid 12) := box18909_3_gram47_leftRows.map Grid.ofRows
private theorem box18909_3_gram47_left_eq : splitChild? row18909Orientation.signs box18909_3_gram47_run0 0 0 1 9 (32635993571194) false = box18909_3_gram47_left := by decide +kernel

private def box18909_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram47_run0 0 0 1 9 (32635993571194) true).map Grid.toRows)
private def box18909_3_gram47_right : Option (Grid 12) := box18909_3_gram47_rightRows.map Grid.ofRows
private theorem box18909_3_gram47_right_eq : splitChild? row18909Orientation.signs box18909_3_gram47_run0 0 0 1 9 (32635993571194) true = box18909_3_gram47_right := by decide +kernel

private def box18909_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram47_left.bind (run row18909Orientation.signs 29 0x86baa6b8a8b686536532a891a691a9718541321021966395a1956195859461947193985392538143615265328591549153914391a97192519831))).map Grid.toRows)
private def box18909_3_gram48_run0 : Option (Grid 12) := box18909_3_gram48_run0Rows.map Grid.ofRows
private theorem box18909_3_gram48_run0_eq : (box18909_3_gram47_left.bind (run row18909Orientation.signs 29 0x86baa6b8a8b686536532a891a691a9718541321021966395a1956195859461947193985392538143615265328591549153914391a97192519831)) = box18909_3_gram48_run0 := by decide +kernel

private theorem box18909_3_gram48_run : box18909_3_gram47_left.bind (run row18909Orientation.signs 29 0x86baa6b8a8b686536532a891a691a9718541321021966395a1956195859461947193985392538143615265328591549153914391a97192519831) = box18909_3_gram48_run0 :=
  box18909_3_gram48_run0_eq

def box18909_3_gram48 : Tree 12 := .close 29 0x86baa6b8a8b686536532a891a691a9718541321021966395a1956195859461947193985392538143615265328591549153914391a97192519831
private theorem box18909_3_gram48_checked : box18909_3_gram48.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram47_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram48_run (by decide +kernel)

private def box18909_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram47_right.bind (run row18909Orientation.signs 11 0x21966195619464536152653232106593215354915391))).map Grid.toRows)
private def box18909_3_gram49_run0 : Option (Grid 12) := box18909_3_gram49_run0Rows.map Grid.ofRows
private theorem box18909_3_gram49_run0_eq : (box18909_3_gram47_right.bind (run row18909Orientation.signs 11 0x21966195619464536152653232106593215354915391)) = box18909_3_gram49_run0 := by decide +kernel

private theorem box18909_3_gram49_run : box18909_3_gram47_right.bind (run row18909Orientation.signs 11 0x21966195619464536152653232106593215354915391) = box18909_3_gram49_run0 :=
  box18909_3_gram49_run0_eq

def box18909_3_gram49 : Tree 12 := .close 11 0x21966195619464536152653232106593215354915391
private theorem box18909_3_gram49_checked : box18909_3_gram49.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram47_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram49_run (by decide +kernel)

def box18909_3_gram47 : Tree 12 := .split 15 0xa195a971a195a971a195a971a195a9718541639063977193814343919031 1 9 (32635993571194) box18909_3_gram48 box18909_3_gram49
private theorem box18909_3_gram47_checked : box18909_3_gram47.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram47_run box18909_3_gram47_left_eq box18909_3_gram47_right_eq box18909_3_gram48_checked box18909_3_gram49_checked

private def box18909_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram46_right.bind (run row18909Orientation.signs 32 0x21966183814386314321865085402130321054964296649563958143647261726532603276914251432185302130321054967296429621966395729392536472617265327691923142312130321072964296219661956493729392536392615265326390438021303210659392532153605240515031502163902130321021535391))).map Grid.toRows)
private def box18909_3_gram50_run0 : Option (Grid 12) := box18909_3_gram50_run0Rows.map Grid.ofRows
private theorem box18909_3_gram50_run0_eq : (box18909_3_gram46_right.bind (run row18909Orientation.signs 32 0x21966183814386314321865085402130321054964296649563958143647261726532603276914251432185302130321054967296429621966395729392536472617265327691923142312130321072964296219661956493729392536392615265326390438021303210659392532153605240515031502163902130321021535391)) = box18909_3_gram50_run0 := by decide +kernel

private def box18909_3_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram50_run0.bind (run row18909Orientation.signs 32 0x219661838143863143218650854021303210549642966495639581436472617265326032769142514321853021303210549672964296219663957293925364726172))).map Grid.toRows)
private def box18909_3_gram50_run32 : Option (Grid 12) := box18909_3_gram50_run32Rows.map Grid.ofRows
private theorem box18909_3_gram50_run32_eq : (box18909_3_gram50_run0.bind (run row18909Orientation.signs 32 0x219661838143863143218650854021303210549642966495639581436472617265326032769142514321853021303210549672964296219663957293925364726172)) = box18909_3_gram50_run32 := by decide +kernel

private def box18909_3_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram50_run32.bind (run row18909Orientation.signs 1 0x2196))).map Grid.toRows)
private def box18909_3_gram50_run64 : Option (Grid 12) := box18909_3_gram50_run64Rows.map Grid.ofRows
private theorem box18909_3_gram50_run64_eq : (box18909_3_gram50_run32.bind (run row18909Orientation.signs 1 0x2196)) = box18909_3_gram50_run64 := by decide +kernel

private theorem box18909_3_gram50_run : box18909_3_gram46_right.bind (run row18909Orientation.signs 65 0x21966183814386314321865085402130321054964296649563958143647261726532603276914251432185302130321054967296429621966395729392536472617265327691923142312130321072964296219661956493729392536392615265326390438021303210659392532153605240515031502163902130321021535391) = box18909_3_gram50_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x21966183814386314321865085402130321054964296649563958143647261726532603276914251432185302130321054967296429621966395729392536472617265327691923142312130321072964296219661956493729392536392615265326390438021303210659392532153605240515031502163902130321021535391 box18909_3_gram50_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x219661838143863143218650854021303210549642966495639581436472617265326032769142514321853021303210549672964296219663957293925364726172 box18909_3_gram50_run32_eq (box18909_3_gram50_run64_eq))

def box18909_3_gram50 : Tree 12 := .close 65 0x21966183814386314321865085402130321054964296649563958143647261726532603276914251432185302130321054967296429621966395729392536472617265327691923142312130321072964296219661956493729392536392615265326390438021303210659392532153605240515031502163902130321021535391
private theorem box18909_3_gram50_checked : box18909_3_gram50.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram46_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram50_run (by decide +kernel)

def box18909_3_gram46 : Tree 12 := .split 4 0x5491729192519051 3 9 (-76816665996574) box18909_3_gram47 box18909_3_gram50
private theorem box18909_3_gram46_checked : box18909_3_gram46.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram38_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram46_run box18909_3_gram46_left_eq box18909_3_gram46_right_eq box18909_3_gram47_checked box18909_3_gram50_checked

def box18909_3_gram38 : Tree 12 := .split 4 0x6194725375917491 5 9 (23564988038945) box18909_3_gram39 box18909_3_gram46
private theorem box18909_3_gram38_checked : box18909_3_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram38_run box18909_3_gram38_left_eq box18909_3_gram38_right_eq box18909_3_gram39_checked box18909_3_gram46_checked

private theorem box18909_3_gram51_run : box18909_3_gram37_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram37_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram37_right

private def box18909_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram37_right 0 0 5 9 (23564988038945) false).map Grid.toRows)
private def box18909_3_gram51_left : Option (Grid 12) := box18909_3_gram51_leftRows.map Grid.ofRows
private theorem box18909_3_gram51_left_eq : splitChild? row18909Orientation.signs box18909_3_gram37_right 0 0 5 9 (23564988038945) false = box18909_3_gram51_left := by decide +kernel

private def box18909_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram37_right 0 0 5 9 (23564988038945) true).map Grid.toRows)
private def box18909_3_gram51_right : Option (Grid 12) := box18909_3_gram51_rightRows.map Grid.ofRows
private theorem box18909_3_gram51_right_eq : splitChild? row18909Orientation.signs box18909_3_gram37_right 0 0 5 9 (23564988038945) true = box18909_3_gram51_right := by decide +kernel

private def box18909_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram51_left.bind (run row18909Orientation.signs 8 0x21536092435190515031925354915391))).map Grid.toRows)
private def box18909_3_gram52_run0 : Option (Grid 12) := box18909_3_gram52_run0Rows.map Grid.ofRows
private theorem box18909_3_gram52_run0_eq : (box18909_3_gram51_left.bind (run row18909Orientation.signs 8 0x21536092435190515031925354915391)) = box18909_3_gram52_run0 := by decide +kernel

private theorem box18909_3_gram52_run : box18909_3_gram51_left.bind (run row18909Orientation.signs 8 0x21536092435190515031925354915391) = box18909_3_gram52_run0 :=
  box18909_3_gram52_run0_eq

private def box18909_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram52_run0 0 0 3 9 (-76816665996574) false).map Grid.toRows)
private def box18909_3_gram52_left : Option (Grid 12) := box18909_3_gram52_leftRows.map Grid.ofRows
private theorem box18909_3_gram52_left_eq : splitChild? row18909Orientation.signs box18909_3_gram52_run0 0 0 3 9 (-76816665996574) false = box18909_3_gram52_left := by decide +kernel

private def box18909_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram52_run0 0 0 3 9 (-76816665996574) true).map Grid.toRows)
private def box18909_3_gram52_right : Option (Grid 12) := box18909_3_gram52_rightRows.map Grid.ofRows
private theorem box18909_3_gram52_right_eq : splitChild? row18909Orientation.signs box18909_3_gram52_run0 0 0 3 9 (-76816665996574) true = box18909_3_gram52_right := by decide +kernel

private def box18909_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram52_left.bind (run row18909Orientation.signs 10 0x6532659163916194649361936392925353916390))).map Grid.toRows)
private def box18909_3_gram53_run0 : Option (Grid 12) := box18909_3_gram53_run0Rows.map Grid.ofRows
private theorem box18909_3_gram53_run0_eq : (box18909_3_gram52_left.bind (run row18909Orientation.signs 10 0x6532659163916194649361936392925353916390)) = box18909_3_gram53_run0 := by decide +kernel

private theorem box18909_3_gram53_run : box18909_3_gram52_left.bind (run row18909Orientation.signs 10 0x6532659163916194649361936392925353916390) = box18909_3_gram53_run0 :=
  box18909_3_gram53_run0_eq

def box18909_3_gram53 : Tree 12 := .close 10 0x6532659163916194649361936392925353916390
private theorem box18909_3_gram53_checked : box18909_3_gram53.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram53_run (by decide +kernel)

private def box18909_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram52_right.bind (run row18909Orientation.signs 14 0x10636352615260526532639165946194659364936392439163903210))).map Grid.toRows)
private def box18909_3_gram54_run0 : Option (Grid 12) := box18909_3_gram54_run0Rows.map Grid.ofRows
private theorem box18909_3_gram54_run0_eq : (box18909_3_gram52_right.bind (run row18909Orientation.signs 14 0x10636352615260526532639165946194659364936392439163903210)) = box18909_3_gram54_run0 := by decide +kernel

private theorem box18909_3_gram54_run : box18909_3_gram52_right.bind (run row18909Orientation.signs 14 0x10636352615260526532639165946194659364936392439163903210) = box18909_3_gram54_run0 :=
  box18909_3_gram54_run0_eq

def box18909_3_gram54 : Tree 12 := .close 14 0x10636352615260526532639165946194659364936392439163903210
private theorem box18909_3_gram54_checked : box18909_3_gram54.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram54_run (by decide +kernel)

def box18909_3_gram52 : Tree 12 := .split 8 0x21536092435190515031925354915391 3 9 (-76816665996574) box18909_3_gram53 box18909_3_gram54
private theorem box18909_3_gram52_checked : box18909_3_gram52.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram52_run box18909_3_gram52_left_eq box18909_3_gram52_right_eq box18909_3_gram53_checked box18909_3_gram54_checked

private def box18909_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_3_gram55_run0 : Option (Grid 12) := box18909_3_gram55_run0Rows.map Grid.ofRows
private theorem box18909_3_gram55_run0_eq : (box18909_3_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_3_gram55_run0 := by decide +kernel

private theorem box18909_3_gram55_run : box18909_3_gram51_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_3_gram55_run0 :=
  box18909_3_gram55_run0_eq

private def box18909_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram55_run0 0 0 3 9 (-76816665996574) false).map Grid.toRows)
private def box18909_3_gram55_left : Option (Grid 12) := box18909_3_gram55_leftRows.map Grid.ofRows
private theorem box18909_3_gram55_left_eq : splitChild? row18909Orientation.signs box18909_3_gram55_run0 0 0 3 9 (-76816665996574) false = box18909_3_gram55_left := by decide +kernel

private def box18909_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram55_run0 0 0 3 9 (-76816665996574) true).map Grid.toRows)
private def box18909_3_gram55_right : Option (Grid 12) := box18909_3_gram55_rightRows.map Grid.ofRows
private theorem box18909_3_gram55_right_eq : splitChild? row18909Orientation.signs box18909_3_gram55_run0 0 0 3 9 (-76816665996574) true = box18909_3_gram55_right := by decide +kernel

private def box18909_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram55_left.bind (run row18909Orientation.signs 13 0x2196619591656594619464536152653263976593539143916390))).map Grid.toRows)
private def box18909_3_gram56_run0 : Option (Grid 12) := box18909_3_gram56_run0Rows.map Grid.ofRows
private theorem box18909_3_gram56_run0_eq : (box18909_3_gram55_left.bind (run row18909Orientation.signs 13 0x2196619591656594619464536152653263976593539143916390)) = box18909_3_gram56_run0 := by decide +kernel

private theorem box18909_3_gram56_run : box18909_3_gram55_left.bind (run row18909Orientation.signs 13 0x2196619591656594619464536152653263976593539143916390) = box18909_3_gram56_run0 :=
  box18909_3_gram56_run0_eq

def box18909_3_gram56 : Tree 12 := .close 13 0x2196619591656594619464536152653263976593539143916390
private theorem box18909_3_gram56_checked : box18909_3_gram56.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram56_run (by decide +kernel)

private def box18909_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram55_right.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_3_gram57_run0 : Option (Grid 12) := box18909_3_gram57_run0Rows.map Grid.ofRows
private theorem box18909_3_gram57_run0_eq : (box18909_3_gram55_right.bind (run row18909Orientation.signs 1 0x9253)) = box18909_3_gram57_run0 := by decide +kernel

private theorem box18909_3_gram57_run : box18909_3_gram55_right.bind (run row18909Orientation.signs 1 0x9253) = box18909_3_gram57_run0 :=
  box18909_3_gram57_run0_eq

private def box18909_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram57_run0 0 0 1 9 (64251450400300) false).map Grid.toRows)
private def box18909_3_gram57_left : Option (Grid 12) := box18909_3_gram57_leftRows.map Grid.ofRows
private theorem box18909_3_gram57_left_eq : splitChild? row18909Orientation.signs box18909_3_gram57_run0 0 0 1 9 (64251450400300) false = box18909_3_gram57_left := by decide +kernel

private def box18909_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram57_run0 0 0 1 9 (64251450400300) true).map Grid.toRows)
private def box18909_3_gram57_right : Option (Grid 12) := box18909_3_gram57_rightRows.map Grid.ofRows
private theorem box18909_3_gram57_right_eq : splitChild? row18909Orientation.signs box18909_3_gram57_run0 0 0 1 9 (64251450400300) true = box18909_3_gram57_right := by decide +kernel

private def box18909_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram57_left.bind (run row18909Orientation.signs 28 0x6532659163916120321021966194607476936493619363926092749163914031639032106194649371937093925321535391439190516390))).map Grid.toRows)
private def box18909_3_gram58_run0 : Option (Grid 12) := box18909_3_gram58_run0Rows.map Grid.ofRows
private theorem box18909_3_gram58_run0_eq : (box18909_3_gram57_left.bind (run row18909Orientation.signs 28 0x6532659163916120321021966194607476936493619363926092749163914031639032106194649371937093925321535391439190516390)) = box18909_3_gram58_run0 := by decide +kernel

private theorem box18909_3_gram58_run : box18909_3_gram57_left.bind (run row18909Orientation.signs 28 0x6532659163916120321021966194607476936493619363926092749163914031639032106194649371937093925321535391439190516390) = box18909_3_gram58_run0 :=
  box18909_3_gram58_run0_eq

def box18909_3_gram58 : Tree 12 := .close 28 0x6532659163916120321021966194607476936493619363926092749163914031639032106194649371937093925321535391439190516390
private theorem box18909_3_gram58_checked : box18909_3_gram58.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram58_run (by decide +kernel)

private def box18909_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram57_right.bind (run row18909Orientation.signs 16 0x6594645365326391639032106194659364932153609254915391439190316390))).map Grid.toRows)
private def box18909_3_gram59_run0 : Option (Grid 12) := box18909_3_gram59_run0Rows.map Grid.ofRows
private theorem box18909_3_gram59_run0_eq : (box18909_3_gram57_right.bind (run row18909Orientation.signs 16 0x6594645365326391639032106194659364932153609254915391439190316390)) = box18909_3_gram59_run0 := by decide +kernel

private theorem box18909_3_gram59_run : box18909_3_gram57_right.bind (run row18909Orientation.signs 16 0x6594645365326391639032106194659364932153609254915391439190316390) = box18909_3_gram59_run0 :=
  box18909_3_gram59_run0_eq

def box18909_3_gram59 : Tree 12 := .close 16 0x6594645365326391639032106194659364932153609254915391439190316390
private theorem box18909_3_gram59_checked : box18909_3_gram59.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram59_run (by decide +kernel)

def box18909_3_gram57 : Tree 12 := .split 1 0x9253 1 9 (64251450400300) box18909_3_gram58 box18909_3_gram59
private theorem box18909_3_gram57_checked : box18909_3_gram57.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram57_run box18909_3_gram57_left_eq box18909_3_gram57_right_eq box18909_3_gram58_checked box18909_3_gram59_checked

def box18909_3_gram55 : Tree 12 := .split 3 0x435154919051 3 9 (-76816665996574) box18909_3_gram56 box18909_3_gram57
private theorem box18909_3_gram55_checked : box18909_3_gram55.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram55_run box18909_3_gram55_left_eq box18909_3_gram55_right_eq box18909_3_gram56_checked box18909_3_gram57_checked

def box18909_3_gram51 : Tree 12 := .split 0 0x0 5 9 (23564988038945) box18909_3_gram52 box18909_3_gram55
private theorem box18909_3_gram51_checked : box18909_3_gram51.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram51_run box18909_3_gram51_left_eq box18909_3_gram51_right_eq box18909_3_gram52_checked box18909_3_gram55_checked

def box18909_3_gram37 : Tree 12 := .split 2 0x63979253 1 9 (48443721985747) box18909_3_gram38 box18909_3_gram51
private theorem box18909_3_gram37_checked : box18909_3_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram37_run box18909_3_gram37_left_eq box18909_3_gram37_right_eq box18909_3_gram38_checked box18909_3_gram51_checked

private theorem box18909_3_gram60_run : box18909_3_gram36_right.bind (run row18909Orientation.signs 0 0x0) = box18909_3_gram36_right :=
  run_from_zero row18909Orientation.signs 0 box18909_3_gram36_right

private def box18909_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram36_right 0 0 1 9 (48443721985747) false).map Grid.toRows)
private def box18909_3_gram60_left : Option (Grid 12) := box18909_3_gram60_leftRows.map Grid.ofRows
private theorem box18909_3_gram60_left_eq : splitChild? row18909Orientation.signs box18909_3_gram36_right 0 0 1 9 (48443721985747) false = box18909_3_gram60_left := by decide +kernel

private def box18909_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram36_right 0 0 1 9 (48443721985747) true).map Grid.toRows)
private def box18909_3_gram60_right : Option (Grid 12) := box18909_3_gram60_rightRows.map Grid.ofRows
private theorem box18909_3_gram60_right_eq : splitChild? row18909Orientation.signs box18909_3_gram36_right 0 0 1 9 (48443721985747) true = box18909_3_gram60_right := by decide +kernel

private def box18909_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram60_left.bind (run row18909Orientation.signs 16 0x7693215363926390213061203210609290519231503121303210619421535391))).map Grid.toRows)
private def box18909_3_gram61_run0 : Option (Grid 12) := box18909_3_gram61_run0Rows.map Grid.ofRows
private theorem box18909_3_gram61_run0_eq : (box18909_3_gram60_left.bind (run row18909Orientation.signs 16 0x7693215363926390213061203210609290519231503121303210619421535391)) = box18909_3_gram61_run0 := by decide +kernel

private theorem box18909_3_gram61_run : box18909_3_gram60_left.bind (run row18909Orientation.signs 16 0x7693215363926390213061203210609290519231503121303210619421535391) = box18909_3_gram61_run0 :=
  box18909_3_gram61_run0_eq

private def box18909_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram61_run0 0 0 5 9 (23564988038945) false).map Grid.toRows)
private def box18909_3_gram61_left : Option (Grid 12) := box18909_3_gram61_leftRows.map Grid.ofRows
private theorem box18909_3_gram61_left_eq : splitChild? row18909Orientation.signs box18909_3_gram61_run0 0 0 5 9 (23564988038945) false = box18909_3_gram61_left := by decide +kernel

private def box18909_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram61_run0 0 0 5 9 (23564988038945) true).map Grid.toRows)
private def box18909_3_gram61_right : Option (Grid 12) := box18909_3_gram61_rightRows.map Grid.ofRows
private theorem box18909_3_gram61_right_eq : splitChild? row18909Orientation.signs box18909_3_gram61_run0 0 0 5 9 (23564988038945) true = box18909_3_gram61_right := by decide +kernel

private def box18909_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram61_left.bind (run row18909Orientation.signs 4 0x6172769172917296))).map Grid.toRows)
private def box18909_3_gram62_run0 : Option (Grid 12) := box18909_3_gram62_run0Rows.map Grid.ofRows
private theorem box18909_3_gram62_run0_eq : (box18909_3_gram61_left.bind (run row18909Orientation.signs 4 0x6172769172917296)) = box18909_3_gram62_run0 := by decide +kernel

private theorem box18909_3_gram62_run : box18909_3_gram61_left.bind (run row18909Orientation.signs 4 0x6172769172917296) = box18909_3_gram62_run0 :=
  box18909_3_gram62_run0_eq

private def box18909_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram62_run0 0 0 3 9 (-36824398769953) false).map Grid.toRows)
private def box18909_3_gram62_left : Option (Grid 12) := box18909_3_gram62_leftRows.map Grid.ofRows
private theorem box18909_3_gram62_left_eq : splitChild? row18909Orientation.signs box18909_3_gram62_run0 0 0 3 9 (-36824398769953) false = box18909_3_gram62_left := by decide +kernel

private def box18909_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram62_run0 0 0 3 9 (-36824398769953) true).map Grid.toRows)
private def box18909_3_gram62_right : Option (Grid 12) := box18909_3_gram62_rightRows.map Grid.ofRows
private theorem box18909_3_gram62_right_eq : splitChild? row18909Orientation.signs box18909_3_gram62_run0 0 0 3 9 (-36824398769953) true = box18909_3_gram62_right := by decide +kernel

private def box18909_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram62_left.bind (run row18909Orientation.signs 16 0x2196617276912130321072962196729392536172769121303210729672939253))).map Grid.toRows)
private def box18909_3_gram63_run0 : Option (Grid 12) := box18909_3_gram63_run0Rows.map Grid.ofRows
private theorem box18909_3_gram63_run0_eq : (box18909_3_gram62_left.bind (run row18909Orientation.signs 16 0x2196617276912130321072962196729392536172769121303210729672939253)) = box18909_3_gram63_run0 := by decide +kernel

private theorem box18909_3_gram63_run : box18909_3_gram62_left.bind (run row18909Orientation.signs 16 0x2196617276912130321072962196729392536172769121303210729672939253) = box18909_3_gram63_run0 :=
  box18909_3_gram63_run0_eq

private def box18909_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram63_run0 0 0 1 9 (32635993571194) false).map Grid.toRows)
private def box18909_3_gram63_left : Option (Grid 12) := box18909_3_gram63_leftRows.map Grid.ofRows
private theorem box18909_3_gram63_left_eq : splitChild? row18909Orientation.signs box18909_3_gram63_run0 0 0 1 9 (32635993571194) false = box18909_3_gram63_left := by decide +kernel

private def box18909_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram63_run0 0 0 1 9 (32635993571194) true).map Grid.toRows)
private def box18909_3_gram63_right : Option (Grid 12) := box18909_3_gram63_rightRows.map Grid.ofRows
private theorem box18909_3_gram63_right_eq : splitChild? row18909Orientation.signs box18909_3_gram63_run0 0 0 1 9 (32635993571194) true = box18909_3_gram63_right := by decide +kernel

private def box18909_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram63_left.bind (run row18909Orientation.signs 22 0x2196619492536172916264917291923153212130321072962196619492536172769153917291923121303210))).map Grid.toRows)
private def box18909_3_gram64_run0 : Option (Grid 12) := box18909_3_gram64_run0Rows.map Grid.ofRows
private theorem box18909_3_gram64_run0_eq : (box18909_3_gram63_left.bind (run row18909Orientation.signs 22 0x2196619492536172916264917291923153212130321072962196619492536172769153917291923121303210)) = box18909_3_gram64_run0 := by decide +kernel

private theorem box18909_3_gram64_run : box18909_3_gram63_left.bind (run row18909Orientation.signs 22 0x2196619492536172916264917291923153212130321072962196619492536172769153917291923121303210) = box18909_3_gram64_run0 :=
  box18909_3_gram64_run0_eq

def box18909_3_gram64 : Tree 12 := .close 22 0x2196619492536172916264917291923153212130321072962196619492536172769153917291923121303210
private theorem box18909_3_gram64_checked : box18909_3_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram64_run (by decide +kernel)

private def box18909_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram63_right.bind (run row18909Orientation.signs 3 0x219661946491))).map Grid.toRows)
private def box18909_3_gram65_run0 : Option (Grid 12) := box18909_3_gram65_run0Rows.map Grid.ofRows
private theorem box18909_3_gram65_run0_eq : (box18909_3_gram63_right.bind (run row18909Orientation.signs 3 0x219661946491)) = box18909_3_gram65_run0 := by decide +kernel

private theorem box18909_3_gram65_run : box18909_3_gram63_right.bind (run row18909Orientation.signs 3 0x219661946491) = box18909_3_gram65_run0 :=
  box18909_3_gram65_run0_eq

def box18909_3_gram65 : Tree 12 := .close 3 0x219661946491
private theorem box18909_3_gram65_checked : box18909_3_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram65_run (by decide +kernel)

def box18909_3_gram63 : Tree 12 := .split 16 0x2196617276912130321072962196729392536172769121303210729672939253 1 9 (32635993571194) box18909_3_gram64 box18909_3_gram65
private theorem box18909_3_gram63_checked : box18909_3_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram63_run box18909_3_gram63_left_eq box18909_3_gram63_right_eq box18909_3_gram64_checked box18909_3_gram65_checked

private def box18909_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram62_right.bind (run row18909Orientation.signs 6 0x219661949173617276916491))).map Grid.toRows)
private def box18909_3_gram66_run0 : Option (Grid 12) := box18909_3_gram66_run0Rows.map Grid.ofRows
private theorem box18909_3_gram66_run0_eq : (box18909_3_gram62_right.bind (run row18909Orientation.signs 6 0x219661949173617276916491)) = box18909_3_gram66_run0 := by decide +kernel

private theorem box18909_3_gram66_run : box18909_3_gram62_right.bind (run row18909Orientation.signs 6 0x219661949173617276916491) = box18909_3_gram66_run0 :=
  box18909_3_gram66_run0_eq

def box18909_3_gram66 : Tree 12 := .close 6 0x219661949173617276916491
private theorem box18909_3_gram66_checked : box18909_3_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram66_run (by decide +kernel)

def box18909_3_gram62 : Tree 12 := .split 4 0x6172769172917296 3 9 (-36824398769953) box18909_3_gram63 box18909_3_gram66
private theorem box18909_3_gram62_checked : box18909_3_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram61_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram62_run box18909_3_gram62_left_eq box18909_3_gram62_right_eq box18909_3_gram63_checked box18909_3_gram66_checked

private def box18909_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram61_right.bind (run row18909Orientation.signs 22 0x2196619492536172913276916491729192312130321072969253215361727691539172919251923121303210))).map Grid.toRows)
private def box18909_3_gram67_run0 : Option (Grid 12) := box18909_3_gram67_run0Rows.map Grid.ofRows
private theorem box18909_3_gram67_run0_eq : (box18909_3_gram61_right.bind (run row18909Orientation.signs 22 0x2196619492536172913276916491729192312130321072969253215361727691539172919251923121303210)) = box18909_3_gram67_run0 := by decide +kernel

private theorem box18909_3_gram67_run : box18909_3_gram61_right.bind (run row18909Orientation.signs 22 0x2196619492536172913276916491729192312130321072969253215361727691539172919251923121303210) = box18909_3_gram67_run0 :=
  box18909_3_gram67_run0_eq

def box18909_3_gram67 : Tree 12 := .close 22 0x2196619492536172913276916491729192312130321072969253215361727691539172919251923121303210
private theorem box18909_3_gram67_checked : box18909_3_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram67_run (by decide +kernel)

def box18909_3_gram61 : Tree 12 := .split 16 0x7693215363926390213061203210609290519231503121303210619421535391 5 9 (23564988038945) box18909_3_gram62 box18909_3_gram67
private theorem box18909_3_gram61_checked : box18909_3_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram60_left = true :=
  Tree.checkToFrom_split_eq box18909_3_gram61_run box18909_3_gram61_left_eq box18909_3_gram61_right_eq box18909_3_gram62_checked box18909_3_gram67_checked

private def box18909_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram60_right.bind (run row18909Orientation.signs 4 0x4391439554919031))).map Grid.toRows)
private def box18909_3_gram68_run0 : Option (Grid 12) := box18909_3_gram68_run0Rows.map Grid.ofRows
private theorem box18909_3_gram68_run0_eq : (box18909_3_gram60_right.bind (run row18909Orientation.signs 4 0x4391439554919031)) = box18909_3_gram68_run0 := by decide +kernel

private theorem box18909_3_gram68_run : box18909_3_gram60_right.bind (run row18909Orientation.signs 4 0x4391439554919031) = box18909_3_gram68_run0 :=
  box18909_3_gram68_run0_eq

private def box18909_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram68_run0 0 0 5 9 (23564988038945) false).map Grid.toRows)
private def box18909_3_gram68_left : Option (Grid 12) := box18909_3_gram68_leftRows.map Grid.ofRows
private theorem box18909_3_gram68_left_eq : splitChild? row18909Orientation.signs box18909_3_gram68_run0 0 0 5 9 (23564988038945) false = box18909_3_gram68_left := by decide +kernel

private def box18909_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram68_run0 0 0 5 9 (23564988038945) true).map Grid.toRows)
private def box18909_3_gram68_right : Option (Grid 12) := box18909_3_gram68_rightRows.map Grid.ofRows
private theorem box18909_3_gram68_right_eq : splitChild? row18909Orientation.signs box18909_3_gram68_run0 0 0 5 9 (23564988038945) true = box18909_3_gram68_right := by decide +kernel

private def box18909_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram68_left.bind (run row18909Orientation.signs 32 0x726176317231632161302130631032107296219661946493619363526052659161203210619465936493635260526591639150216594619464936392639061206092213032109253215354915391))).map Grid.toRows)
private def box18909_3_gram69_run0 : Option (Grid 12) := box18909_3_gram69_run0Rows.map Grid.ofRows
private theorem box18909_3_gram69_run0_eq : (box18909_3_gram68_left.bind (run row18909Orientation.signs 32 0x726176317231632161302130631032107296219661946493619363526052659161203210619465936493635260526591639150216594619464936392639061206092213032109253215354915391)) = box18909_3_gram69_run0 := by decide +kernel

private def box18909_3_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram69_run0.bind (run row18909Orientation.signs 7 0x7261763172316321613021306310))).map Grid.toRows)
private def box18909_3_gram69_run32 : Option (Grid 12) := box18909_3_gram69_run32Rows.map Grid.ofRows
private theorem box18909_3_gram69_run32_eq : (box18909_3_gram69_run0.bind (run row18909Orientation.signs 7 0x7261763172316321613021306310)) = box18909_3_gram69_run32 := by decide +kernel

private theorem box18909_3_gram69_run : box18909_3_gram68_left.bind (run row18909Orientation.signs 39 0x726176317231632161302130631032107296219661946493619363526052659161203210619465936493635260526591639150216594619464936392639061206092213032109253215354915391) = box18909_3_gram69_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x726176317231632161302130631032107296219661946493619363526052659161203210619465936493635260526591639150216594619464936392639061206092213032109253215354915391 box18909_3_gram69_run0_eq (box18909_3_gram69_run32_eq)

def box18909_3_gram69 : Tree 12 := .close 39 0x726176317231632161302130631032107296219661946493619363526052659161203210619465936493635260526591639150216594619464936392639061206092213032109253215354915391
private theorem box18909_3_gram69_checked : box18909_3_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram69_run (by decide +kernel)

private def box18909_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram68_right.bind (run row18909Orientation.signs 3 0x609292539051))).map Grid.toRows)
private def box18909_3_gram70_run0 : Option (Grid 12) := box18909_3_gram70_run0Rows.map Grid.ofRows
private theorem box18909_3_gram70_run0_eq : (box18909_3_gram68_right.bind (run row18909Orientation.signs 3 0x609292539051)) = box18909_3_gram70_run0 := by decide +kernel

private theorem box18909_3_gram70_run : box18909_3_gram68_right.bind (run row18909Orientation.signs 3 0x609292539051) = box18909_3_gram70_run0 :=
  box18909_3_gram70_run0_eq

private def box18909_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram70_run0 0 0 3 9 (-36824398769953) false).map Grid.toRows)
private def box18909_3_gram70_left : Option (Grid 12) := box18909_3_gram70_leftRows.map Grid.ofRows
private theorem box18909_3_gram70_left_eq : splitChild? row18909Orientation.signs box18909_3_gram70_run0 0 0 3 9 (-36824398769953) false = box18909_3_gram70_left := by decide +kernel

private def box18909_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_3_gram70_run0 0 0 3 9 (-36824398769953) true).map Grid.toRows)
private def box18909_3_gram70_right : Option (Grid 12) := box18909_3_gram70_rightRows.map Grid.ofRows
private theorem box18909_3_gram70_right_eq : splitChild? row18909Orientation.signs box18909_3_gram70_run0 0 0 3 9 (-36824398769953) true = box18909_3_gram70_right := by decide +kernel

private def box18909_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram70_left.bind (run row18909Orientation.signs 26 0x61526532659163912130321021966194659364936193635265916120619464936352605265916194649361936392925343916390))).map Grid.toRows)
private def box18909_3_gram71_run0 : Option (Grid 12) := box18909_3_gram71_run0Rows.map Grid.ofRows
private theorem box18909_3_gram71_run0_eq : (box18909_3_gram70_left.bind (run row18909Orientation.signs 26 0x61526532659163912130321021966194659364936193635265916120619464936352605265916194649361936392925343916390)) = box18909_3_gram71_run0 := by decide +kernel

private theorem box18909_3_gram71_run : box18909_3_gram70_left.bind (run row18909Orientation.signs 26 0x61526532659163912130321021966194659364936193635265916120619464936352605265916194649361936392925343916390) = box18909_3_gram71_run0 :=
  box18909_3_gram71_run0_eq

def box18909_3_gram71 : Tree 12 := .close 26 0x61526532659163912130321021966194659364936193635265916120619464936352605265916194649361936392925343916390
private theorem box18909_3_gram71_checked : box18909_3_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box18909_3_gram71_run (by decide +kernel)

private def box18909_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_3_gram70_right.bind (run row18909Orientation.signs 20 0x91626152653265916391213032102196619465936493619363926390213032109253215353914391))).map Grid.toRows)
private def box18909_3_gram72_run0 : Option (Grid 12) := box18909_3_gram72_run0Rows.map Grid.ofRows
private theorem box18909_3_gram72_run0_eq : (box18909_3_gram70_right.bind (run row18909Orientation.signs 20 0x91626152653265916391213032102196619465936493619363926390213032109253215353914391)) = box18909_3_gram72_run0 := by decide +kernel

private theorem box18909_3_gram72_run : box18909_3_gram70_right.bind (run row18909Orientation.signs 20 0x91626152653265916391213032102196619465936493619363926390213032109253215353914391) = box18909_3_gram72_run0 :=
  box18909_3_gram72_run0_eq

def box18909_3_gram72 : Tree 12 := .close 20 0x91626152653265916391213032102196619465936493619363926390213032109253215353914391
private theorem box18909_3_gram72_checked : box18909_3_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box18909_3_gram72_run (by decide +kernel)

def box18909_3_gram70 : Tree 12 := .split 3 0x609292539051 3 9 (-36824398769953) box18909_3_gram71 box18909_3_gram72
private theorem box18909_3_gram70_checked : box18909_3_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram70_run box18909_3_gram70_left_eq box18909_3_gram70_right_eq box18909_3_gram71_checked box18909_3_gram72_checked

def box18909_3_gram68 : Tree 12 := .split 4 0x4391439554919031 5 9 (23564988038945) box18909_3_gram69 box18909_3_gram70
private theorem box18909_3_gram68_checked : box18909_3_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram60_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram68_run box18909_3_gram68_left_eq box18909_3_gram68_right_eq box18909_3_gram69_checked box18909_3_gram70_checked

def box18909_3_gram60 : Tree 12 := .split 0 0x0 1 9 (48443721985747) box18909_3_gram61 box18909_3_gram68
private theorem box18909_3_gram60_checked : box18909_3_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram60_run box18909_3_gram60_left_eq box18909_3_gram60_right_eq box18909_3_gram61_checked box18909_3_gram68_checked

def box18909_3_gram36 : Tree 12 := .split 0 0x0 3 9 (-56820532383263) box18909_3_gram37 box18909_3_gram60
theorem box18909_3_gram36_checked : box18909_3_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box18909_3_gram36_run box18909_3_gram36_left_eq box18909_3_gram36_right_eq box18909_3_gram37_checked box18909_3_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
