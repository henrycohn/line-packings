module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram381_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_14_gram382_run0 : Option (Grid 12) := box27686_14_gram382_run0Rows.map Grid.ofRows
private theorem box27686_14_gram382_run0_eq : (box27686_14_gram381_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_14_gram382_run0 := by decide +kernel

private theorem box27686_14_gram382_run : box27686_14_gram381_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_14_gram382_run0 :=
  box27686_14_gram382_run0_eq

private def box27686_14_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram382_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram382_left : Option (Grid 12) := box27686_14_gram382_leftRows.map Grid.ofRows
private theorem box27686_14_gram382_left_eq : splitChild? row27686Orientation.signs box27686_14_gram382_run0 0 0 3 7 (3140040204500) false = box27686_14_gram382_left := by decide +kernel

private def box27686_14_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram382_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram382_right : Option (Grid 12) := box27686_14_gram382_rightRows.map Grid.ofRows
private theorem box27686_14_gram382_right_eq : splitChild? row27686Orientation.signs box27686_14_gram382_run0 0 0 3 7 (3140040204500) true = box27686_14_gram382_right := by decide +kernel

private def box27686_14_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram382_left.bind (run row27686Orientation.signs 15 0x2130321021732130321021732130321075a3213032102173a37153713270))).map Grid.toRows)
private def box27686_14_gram383_run0 : Option (Grid 12) := box27686_14_gram383_run0Rows.map Grid.ofRows
private theorem box27686_14_gram383_run0_eq : (box27686_14_gram382_left.bind (run row27686Orientation.signs 15 0x2130321021732130321021732130321075a3213032102173a37153713270)) = box27686_14_gram383_run0 := by decide +kernel

private theorem box27686_14_gram383_run : box27686_14_gram382_left.bind (run row27686Orientation.signs 15 0x2130321021732130321021732130321075a3213032102173a37153713270) = box27686_14_gram383_run0 :=
  box27686_14_gram383_run0_eq

private def box27686_14_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram383_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram383_left : Option (Grid 12) := box27686_14_gram383_leftRows.map Grid.ofRows
private theorem box27686_14_gram383_left_eq : splitChild? row27686Orientation.signs box27686_14_gram383_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram383_left := by decide +kernel

private def box27686_14_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram383_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram383_right : Option (Grid 12) := box27686_14_gram383_rightRows.map Grid.ofRows
private theorem box27686_14_gram383_right_eq : splitChild? row27686Orientation.signs box27686_14_gram383_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram383_right := by decide +kernel

private def box27686_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram383_left.bind (run row27686Orientation.signs 32 0x527321733210217332102173874132102173321084932173984032108493217384715371632098103210847321738073605250314031321087a375a3527321735073914375a1a3715371437170313210))).map Grid.toRows)
private def box27686_14_gram384_run0 : Option (Grid 12) := box27686_14_gram384_run0Rows.map Grid.ofRows
private theorem box27686_14_gram384_run0_eq : (box27686_14_gram383_left.bind (run row27686Orientation.signs 32 0x527321733210217332102173874132102173321084932173984032108493217384715371632098103210847321738073605250314031321087a375a3527321735073914375a1a3715371437170313210)) = box27686_14_gram384_run0 := by decide +kernel

private def box27686_14_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram384_run0.bind (run row27686Orientation.signs 8 0x52732173321021733210217387413210))).map Grid.toRows)
private def box27686_14_gram384_run32 : Option (Grid 12) := box27686_14_gram384_run32Rows.map Grid.ofRows
private theorem box27686_14_gram384_run32_eq : (box27686_14_gram384_run0.bind (run row27686Orientation.signs 8 0x52732173321021733210217387413210)) = box27686_14_gram384_run32 := by decide +kernel

private theorem box27686_14_gram384_run : box27686_14_gram383_left.bind (run row27686Orientation.signs 40 0x527321733210217332102173874132102173321084932173984032108493217384715371632098103210847321738073605250314031321087a375a3527321735073914375a1a3715371437170313210) = box27686_14_gram384_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x527321733210217332102173874132102173321084932173984032108493217384715371632098103210847321738073605250314031321087a375a3527321735073914375a1a3715371437170313210 box27686_14_gram384_run0_eq (box27686_14_gram384_run32_eq)

private def box27686_14_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram384_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram384_left : Option (Grid 12) := box27686_14_gram384_leftRows.map Grid.ofRows
private theorem box27686_14_gram384_left_eq : splitChild? row27686Orientation.signs box27686_14_gram384_run32 0 0 1 10 (125440880142127) false = box27686_14_gram384_left := by decide +kernel

private def box27686_14_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram384_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram384_right : Option (Grid 12) := box27686_14_gram384_rightRows.map Grid.ofRows
private theorem box27686_14_gram384_right_eq : splitChild? row27686Orientation.signs box27686_14_gram384_run32 0 0 1 10 (125440880142127) true = box27686_14_gram384_right := by decide +kernel

private def box27686_14_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram384_left.bind (run row27686Orientation.signs 32 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a390a3a983978385735073a6536352605285715471537187418621a940984084a761a587a382a3a273827352738173a0738073a653635287a175a1a471a3713210))).map Grid.toRows)
private def box27686_14_gram385_run0 : Option (Grid 12) := box27686_14_gram385_run0Rows.map Grid.ofRows
private theorem box27686_14_gram385_run0_eq : (box27686_14_gram384_left.bind (run row27686Orientation.signs 32 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a390a3a983978385735073a6536352605285715471537187418621a940984084a761a587a382a3a273827352738173a0738073a653635287a175a1a471a3713210)) = box27686_14_gram385_run0 := by decide +kernel

private def box27686_14_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram385_run0.bind (run row27686Orientation.signs 15 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a3))).map Grid.toRows)
private def box27686_14_gram385_run32 : Option (Grid 12) := box27686_14_gram385_run32Rows.map Grid.ofRows
private theorem box27686_14_gram385_run32_eq : (box27686_14_gram385_run0.bind (run row27686Orientation.signs 15 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a3)) = box27686_14_gram385_run32 := by decide +kernel

private theorem box27686_14_gram385_run : box27686_14_gram384_left.bind (run row27686Orientation.signs 47 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a390a3a983978385735073a6536352605285715471537187418621a940984084a761a587a382a3a273827352738173a0738073a653635287a175a1a471a3713210) = box27686_14_gram385_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a390a3a983978385735073a6536352605285715471537187418621a940984084a761a587a382a3a273827352738173a0738073a653635287a175a1a471a3713210 box27686_14_gram385_run0_eq (box27686_14_gram385_run32_eq)

def box27686_14_gram385 : Tree 12 := .close 47 0x6431649061906450961063b961a960a996b8b39864a561a5a685917498a390a3a983978385735073a6536352605285715471537187418621a940984084a761a587a382a3a273827352738173a0738073a653635287a175a1a471a3713210
private theorem box27686_14_gram385_checked : box27686_14_gram385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram384_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram385_run (by decide +kernel)

private def box27686_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram384_right.bind (run row27686Orientation.signs 32 0x91749154549391739753956296a196b861a592a3a6218621a940984061a5957482a3a9839783a2738273527381738073a6536352847154715371a051a341a04187a3527375a1a471a371))).map Grid.toRows)
private def box27686_14_gram386_run0 : Option (Grid 12) := box27686_14_gram386_run0Rows.map Grid.ofRows
private theorem box27686_14_gram386_run0_eq : (box27686_14_gram384_right.bind (run row27686Orientation.signs 32 0x91749154549391739753956296a196b861a592a3a6218621a940984061a5957482a3a9839783a2738273527381738073a6536352847154715371a051a341a04187a3527375a1a471a371)) = box27686_14_gram386_run0 := by decide +kernel

private def box27686_14_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram386_run0.bind (run row27686Orientation.signs 5 0x91749154549391739753))).map Grid.toRows)
private def box27686_14_gram386_run32 : Option (Grid 12) := box27686_14_gram386_run32Rows.map Grid.ofRows
private theorem box27686_14_gram386_run32_eq : (box27686_14_gram386_run0.bind (run row27686Orientation.signs 5 0x91749154549391739753)) = box27686_14_gram386_run32 := by decide +kernel

private theorem box27686_14_gram386_run : box27686_14_gram384_right.bind (run row27686Orientation.signs 37 0x91749154549391739753956296a196b861a592a3a6218621a940984061a5957482a3a9839783a2738273527381738073a6536352847154715371a051a341a04187a3527375a1a471a371) = box27686_14_gram386_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x91749154549391739753956296a196b861a592a3a6218621a940984061a5957482a3a9839783a2738273527381738073a6536352847154715371a051a341a04187a3527375a1a471a371 box27686_14_gram386_run0_eq (box27686_14_gram386_run32_eq)

def box27686_14_gram386 : Tree 12 := .close 37 0x91749154549391739753956296a196b861a592a3a6218621a940984061a5957482a3a9839783a2738273527381738073a6536352847154715371a051a341a04187a3527375a1a471a371
private theorem box27686_14_gram386_checked : box27686_14_gram386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram384_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram386_run (by decide +kernel)

def box27686_14_gram384 : Tree 12 := .split 40 0x527321733210217332102173874132102173321084932173984032108493217384715371632098103210847321738073605250314031321087a375a3527321735073914375a1a3715371437170313210 1 10 (125440880142127) box27686_14_gram385 box27686_14_gram386
private theorem box27686_14_gram384_checked : box27686_14_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram383_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram384_run box27686_14_gram384_left_eq box27686_14_gram384_right_eq box27686_14_gram385_checked box27686_14_gram386_checked

private def box27686_14_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram383_right.bind (run row27686Orientation.signs 32 0x2130321061a5a2732173765363525031a621213032108573a2732130321061a552732173a6536352537197314031a94021306320321087a375a3527321739143a072607275a1a471a37153714371a0717031))).map Grid.toRows)
private def box27686_14_gram387_run0 : Option (Grid 12) := box27686_14_gram387_run0Rows.map Grid.ofRows
private theorem box27686_14_gram387_run0_eq : (box27686_14_gram383_right.bind (run row27686Orientation.signs 32 0x2130321061a5a2732173765363525031a621213032108573a2732130321061a552732173a6536352537197314031a94021306320321087a375a3527321739143a072607275a1a471a37153714371a0717031)) = box27686_14_gram387_run0 := by decide +kernel

private def box27686_14_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram387_run0.bind (run row27686Orientation.signs 9 0x2130321061a5a2732173765363525031a621))).map Grid.toRows)
private def box27686_14_gram387_run32 : Option (Grid 12) := box27686_14_gram387_run32Rows.map Grid.ofRows
private theorem box27686_14_gram387_run32_eq : (box27686_14_gram387_run0.bind (run row27686Orientation.signs 9 0x2130321061a5a2732173765363525031a621)) = box27686_14_gram387_run32 := by decide +kernel

private theorem box27686_14_gram387_run : box27686_14_gram383_right.bind (run row27686Orientation.signs 41 0x2130321061a5a2732173765363525031a621213032108573a2732130321061a552732173a6536352537197314031a94021306320321087a375a3527321739143a072607275a1a471a37153714371a0717031) = box27686_14_gram387_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x2130321061a5a2732173765363525031a621213032108573a2732130321061a552732173a6536352537197314031a94021306320321087a375a3527321739143a072607275a1a471a37153714371a0717031 box27686_14_gram387_run0_eq (box27686_14_gram387_run32_eq)

private def box27686_14_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram387_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram387_left : Option (Grid 12) := box27686_14_gram387_leftRows.map Grid.ofRows
private theorem box27686_14_gram387_left_eq : splitChild? row27686Orientation.signs box27686_14_gram387_run32 0 0 1 10 (125440880142127) false = box27686_14_gram387_left := by decide +kernel

private def box27686_14_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram387_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram387_right : Option (Grid 12) := box27686_14_gram387_rightRows.map Grid.ofRows
private theorem box27686_14_gram387_right_eq : splitChild? row27686Orientation.signs box27686_14_gram387_run32 0 0 1 10 (125440880142127) true = box27686_14_gram387_right := by decide +kernel

private def box27686_14_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram387_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957495a3a983978396715471a62186217621a940984084a761a587a382a380a384938273a07380739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_14_gram388_run0 : Option (Grid 12) := box27686_14_gram388_run0Rows.map Grid.ofRows
private theorem box27686_14_gram388_run0_eq : (box27686_14_gram387_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957495a3a983978396715471a62186217621a940984084a761a587a382a380a384938273a07380739853954387a175a154a1a471a371a621)) = box27686_14_gram388_run0 := by decide +kernel

private theorem box27686_14_gram388_run : box27686_14_gram387_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957495a3a983978396715471a62186217621a940984084a761a587a382a380a384938273a07380739853954387a175a154a1a471a371a621) = box27686_14_gram388_run0 :=
  box27686_14_gram388_run0_eq

def box27686_14_gram388 : Tree 12 := .close 32 0x86b996b898b696a5957495a3a983978396715471a62186217621a940984084a761a587a382a380a384938273a07380739853954387a175a154a1a471a371a621
private theorem box27686_14_gram388_checked : box27686_14_gram388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram387_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram388_run (by decide +kernel)

private def box27686_14_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram387_right.bind (run row27686Orientation.signs 32 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371a05170517621a940984091402130321084a761a597a387a390a380a38493a98352732173a0738073507398539543763287a175a154a1a471a371a62121303210))).map Grid.toRows)
private def box27686_14_gram389_run0 : Option (Grid 12) := box27686_14_gram389_run0Rows.map Grid.ofRows
private theorem box27686_14_gram389_run0_eq : (box27686_14_gram387_right.bind (run row27686Orientation.signs 32 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371a05170517621a940984091402130321084a761a597a387a390a380a38493a98352732173a0738073507398539543763287a175a154a1a471a371a62121303210)) = box27686_14_gram389_run0 := by decide +kernel

private def box27686_14_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram389_run0.bind (run row27686Orientation.signs 20 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371))).map Grid.toRows)
private def box27686_14_gram389_run32 : Option (Grid 12) := box27686_14_gram389_run32Rows.map Grid.ofRows
private theorem box27686_14_gram389_run32_eq : (box27686_14_gram389_run0.bind (run row27686Orientation.signs 20 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371)) = box27686_14_gram389_run32 := by decide +kernel

private theorem box27686_14_gram389_run : box27686_14_gram387_right.bind (run row27686Orientation.signs 52 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371a05170517621a940984091402130321084a761a597a387a390a380a38493a98352732173a0738073507398539543763287a175a154a1a471a371a62121303210) = box27686_14_gram389_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371a05170517621a940984091402130321084a761a597a387a390a380a38493a98352732173a0738073507398539543763287a175a154a1a471a371a62121303210 box27686_14_gram389_run0_eq (box27686_14_gram389_run32_eq)

def box27686_14_gram389 : Tree 12 := .close 52 0x86b996b898b686219840961061a590a3a6938493a983827381738073607263526052967184716371a05170517621a940984091402130321084a761a597a387a390a380a38493a98352732173a0738073507398539543763287a175a154a1a471a371a62121303210
private theorem box27686_14_gram389_checked : box27686_14_gram389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram387_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram389_run (by decide +kernel)

def box27686_14_gram387 : Tree 12 := .split 41 0x2130321061a5a2732173765363525031a621213032108573a2732130321061a552732173a6536352537197314031a94021306320321087a375a3527321739143a072607275a1a471a37153714371a0717031 1 10 (125440880142127) box27686_14_gram388 box27686_14_gram389
private theorem box27686_14_gram387_checked : box27686_14_gram387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram383_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram387_run box27686_14_gram387_left_eq box27686_14_gram387_right_eq box27686_14_gram388_checked box27686_14_gram389_checked

def box27686_14_gram383 : Tree 12 := .split 15 0x2130321021732130321021732130321075a3213032102173a37153713270 1 7 (-79087867400196) box27686_14_gram384 box27686_14_gram387
private theorem box27686_14_gram383_checked : box27686_14_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram382_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram383_run box27686_14_gram383_left_eq box27686_14_gram383_right_eq box27686_14_gram384_checked box27686_14_gram387_checked

private theorem box27686_14_gram390_run : box27686_14_gram382_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram382_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram382_right

private def box27686_14_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram382_right 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram390_left : Option (Grid 12) := box27686_14_gram390_leftRows.map Grid.ofRows
private theorem box27686_14_gram390_left_eq : splitChild? row27686Orientation.signs box27686_14_gram382_right 0 0 1 7 (-79087867400196) false = box27686_14_gram390_left := by decide +kernel

private def box27686_14_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram382_right 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram390_right : Option (Grid 12) := box27686_14_gram390_rightRows.map Grid.ofRows
private theorem box27686_14_gram390_right_eq : splitChild? row27686Orientation.signs box27686_14_gram382_right 0 0 1 7 (-79087867400196) true = box27686_14_gram390_right := by decide +kernel

private def box27686_14_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram390_left.bind (run row27686Orientation.signs 25 0x817353718741804175a384939840849380738471a94087a384732173a0736372a3414031327087a3a471a371537143717031))).map Grid.toRows)
private def box27686_14_gram391_run0 : Option (Grid 12) := box27686_14_gram391_run0Rows.map Grid.ofRows
private theorem box27686_14_gram391_run0_eq : (box27686_14_gram390_left.bind (run row27686Orientation.signs 25 0x817353718741804175a384939840849380738471a94087a384732173a0736372a3414031327087a3a471a371537143717031)) = box27686_14_gram391_run0 := by decide +kernel

private theorem box27686_14_gram391_run : box27686_14_gram390_left.bind (run row27686Orientation.signs 25 0x817353718741804175a384939840849380738471a94087a384732173a0736372a3414031327087a3a471a371537143717031) = box27686_14_gram391_run0 :=
  box27686_14_gram391_run0_eq

private def box27686_14_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram391_run0 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram391_left : Option (Grid 12) := box27686_14_gram391_leftRows.map Grid.ofRows
private theorem box27686_14_gram391_left_eq : splitChild? row27686Orientation.signs box27686_14_gram391_run0 0 0 1 10 (125440880142127) false = box27686_14_gram391_left := by decide +kernel

private def box27686_14_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram391_run0 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram391_right : Option (Grid 12) := box27686_14_gram391_rightRows.map Grid.ofRows
private theorem box27686_14_gram391_right_eq : splitChild? row27686Orientation.signs box27686_14_gram391_run0 0 0 1 10 (125440880142127) true = box27686_14_gram391_right := by decide +kernel

private def box27686_14_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram391_left.bind (run row27686Orientation.signs 27 0x80a4a084a073807387a184a180917051a49050a991a490a4a0949574917490a3a98397838173a073507387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_14_gram392_run0 : Option (Grid 12) := box27686_14_gram392_run0Rows.map Grid.ofRows
private theorem box27686_14_gram392_run0_eq : (box27686_14_gram391_left.bind (run row27686Orientation.signs 27 0x80a4a084a073807387a184a180917051a49050a991a490a4a0949574917490a3a98397838173a073507387a175a154a1a471a371a341)) = box27686_14_gram392_run0 := by decide +kernel

private theorem box27686_14_gram392_run : box27686_14_gram391_left.bind (run row27686Orientation.signs 27 0x80a4a084a073807387a184a180917051a49050a991a490a4a0949574917490a3a98397838173a073507387a175a154a1a471a371a341) = box27686_14_gram392_run0 :=
  box27686_14_gram392_run0_eq

def box27686_14_gram392 : Tree 12 := .close 27 0x80a4a084a073807387a184a180917051a49050a991a490a4a0949574917490a3a98397838173a073507387a175a154a1a471a371a341
private theorem box27686_14_gram392_checked : box27686_14_gram392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram391_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram392_run (by decide +kernel)

private def box27686_14_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram391_right.bind (run row27686Orientation.signs 32 0xa961a651a6906190a940961061a960a996b861a5917490a397839173605296a1a0515031a6218621a940984061a5917487a382a390a3a9839783a273827352738173a07380735073a653635284715371a341a67587a3527375a1a471a341))).map Grid.toRows)
private def box27686_14_gram393_run0 : Option (Grid 12) := box27686_14_gram393_run0Rows.map Grid.ofRows
private theorem box27686_14_gram393_run0_eq : (box27686_14_gram391_right.bind (run row27686Orientation.signs 32 0xa961a651a6906190a940961061a960a996b861a5917490a397839173605296a1a0515031a6218621a940984061a5917487a382a390a3a9839783a273827352738173a07380735073a653635284715371a341a67587a3527375a1a471a341)) = box27686_14_gram393_run0 := by decide +kernel

private def box27686_14_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram393_run0.bind (run row27686Orientation.signs 15 0xa961a651a6906190a940961061a960a996b861a5917490a3978391736052))).map Grid.toRows)
private def box27686_14_gram393_run32 : Option (Grid 12) := box27686_14_gram393_run32Rows.map Grid.ofRows
private theorem box27686_14_gram393_run32_eq : (box27686_14_gram393_run0.bind (run row27686Orientation.signs 15 0xa961a651a6906190a940961061a960a996b861a5917490a3978391736052)) = box27686_14_gram393_run32 := by decide +kernel

private theorem box27686_14_gram393_run : box27686_14_gram391_right.bind (run row27686Orientation.signs 47 0xa961a651a6906190a940961061a960a996b861a5917490a397839173605296a1a0515031a6218621a940984061a5917487a382a390a3a9839783a273827352738173a07380735073a653635284715371a341a67587a3527375a1a471a341) = box27686_14_gram393_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa961a651a6906190a940961061a960a996b861a5917490a397839173605296a1a0515031a6218621a940984061a5917487a382a390a3a9839783a273827352738173a07380735073a653635284715371a341a67587a3527375a1a471a341 box27686_14_gram393_run0_eq (box27686_14_gram393_run32_eq)

def box27686_14_gram393 : Tree 12 := .close 47 0xa961a651a6906190a940961061a960a996b861a5917490a397839173605296a1a0515031a6218621a940984061a5917487a382a390a3a9839783a273827352738173a07380735073a653635284715371a341a67587a3527375a1a471a341
private theorem box27686_14_gram393_checked : box27686_14_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram391_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram393_run (by decide +kernel)

def box27686_14_gram391 : Tree 12 := .split 25 0x817353718741804175a384939840849380738471a94087a384732173a0736372a3414031327087a3a471a371537143717031 1 10 (125440880142127) box27686_14_gram392 box27686_14_gram393
private theorem box27686_14_gram391_checked : box27686_14_gram391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram390_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram391_run box27686_14_gram391_left_eq box27686_14_gram391_right_eq box27686_14_gram392_checked box27686_14_gram393_checked

private def box27686_14_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram390_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a273217332102173a6536352984032108493527321736372981032108473217380734031a9402130321087a375a32173a073914375a1a471a3715371437170312130))).map Grid.toRows)
private def box27686_14_gram394_run0 : Option (Grid 12) := box27686_14_gram394_run0Rows.map Grid.ofRows
private theorem box27686_14_gram394_run0_eq : (box27686_14_gram390_right.bind (run row27686Orientation.signs 32 0x61a52173a621321061a5a273217332102173a6536352984032108493527321736372981032108473217380734031a9402130321087a375a32173a073914375a1a471a3715371437170312130)) = box27686_14_gram394_run0 := by decide +kernel

private def box27686_14_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram394_run0.bind (run row27686Orientation.signs 6 0x61a52173a621321061a5a273))).map Grid.toRows)
private def box27686_14_gram394_run32 : Option (Grid 12) := box27686_14_gram394_run32Rows.map Grid.ofRows
private theorem box27686_14_gram394_run32_eq : (box27686_14_gram394_run0.bind (run row27686Orientation.signs 6 0x61a52173a621321061a5a273)) = box27686_14_gram394_run32 := by decide +kernel

private theorem box27686_14_gram394_run : box27686_14_gram390_right.bind (run row27686Orientation.signs 38 0x61a52173a621321061a5a273217332102173a6536352984032108493527321736372981032108473217380734031a9402130321087a375a32173a073914375a1a471a3715371437170312130) = box27686_14_gram394_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a52173a621321061a5a273217332102173a6536352984032108493527321736372981032108473217380734031a9402130321087a375a32173a073914375a1a471a3715371437170312130 box27686_14_gram394_run0_eq (box27686_14_gram394_run32_eq)

private def box27686_14_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram394_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram394_left : Option (Grid 12) := box27686_14_gram394_leftRows.map Grid.ofRows
private theorem box27686_14_gram394_left_eq : splitChild? row27686Orientation.signs box27686_14_gram394_run32 0 0 1 10 (125440880142127) false = box27686_14_gram394_left := by decide +kernel

private def box27686_14_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram394_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram394_right : Option (Grid 12) := box27686_14_gram394_rightRows.map Grid.ofRows
private theorem box27686_14_gram394_right_eq : splitChild? row27686Orientation.signs box27686_14_gram394_run32 0 0 1 10 (125440880142127) true = box27686_14_gram394_right := by decide +kernel

private def box27686_14_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram394_left.bind (run row27686Orientation.signs 32 0x61a996b891a898b696a561a59574917495a3a9839783987381739671547153719741a341a6218621a9409840914084a761a5a67597a387a382a390a380a3a983a2738273a0738073765387a175a1a471a371a621))).map Grid.toRows)
private def box27686_14_gram395_run0 : Option (Grid 12) := box27686_14_gram395_run0Rows.map Grid.ofRows
private theorem box27686_14_gram395_run0_eq : (box27686_14_gram394_left.bind (run row27686Orientation.signs 32 0x61a996b891a898b696a561a59574917495a3a9839783987381739671547153719741a341a6218621a9409840914084a761a5a67597a387a382a390a380a3a983a2738273a0738073765387a175a1a471a371a621)) = box27686_14_gram395_run0 := by decide +kernel

private def box27686_14_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram395_run0.bind (run row27686Orientation.signs 10 0x61a996b891a898b696a561a59574917495a3a983))).map Grid.toRows)
private def box27686_14_gram395_run32 : Option (Grid 12) := box27686_14_gram395_run32Rows.map Grid.ofRows
private theorem box27686_14_gram395_run32_eq : (box27686_14_gram395_run0.bind (run row27686Orientation.signs 10 0x61a996b891a898b696a561a59574917495a3a983)) = box27686_14_gram395_run32 := by decide +kernel

private theorem box27686_14_gram395_run : box27686_14_gram394_left.bind (run row27686Orientation.signs 42 0x61a996b891a898b696a561a59574917495a3a9839783987381739671547153719741a341a6218621a9409840914084a761a5a67597a387a382a390a380a3a983a2738273a0738073765387a175a1a471a371a621) = box27686_14_gram395_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a996b891a898b696a561a59574917495a3a9839783987381739671547153719741a341a6218621a9409840914084a761a5a67597a387a382a390a380a3a983a2738273a0738073765387a175a1a471a371a621 box27686_14_gram395_run0_eq (box27686_14_gram395_run32_eq)

def box27686_14_gram395 : Tree 12 := .close 42 0x61a996b891a898b696a561a59574917495a3a9839783987381739671547153719741a341a6218621a9409840914084a761a5a67597a387a382a390a380a3a983a2738273a0738073765387a175a1a471a371a621
private theorem box27686_14_gram395_checked : box27686_14_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram395_run (by decide +kernel)

private def box27686_14_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram394_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493a9839783a2738273527381732173807376a284715371a051a341a621a9409840321084a761a587a390a380a3a983a273a0738073507387a175a1a471a371a621))).map Grid.toRows)
private def box27686_14_gram396_run0 : Option (Grid 12) := box27686_14_gram396_run0Rows.map Grid.ofRows
private theorem box27686_14_gram396_run0_eq : (box27686_14_gram394_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493a9839783a2738273527381732173807376a284715371a051a341a621a9409840321084a761a587a390a380a3a983a273a0738073507387a175a1a471a371a621)) = box27686_14_gram396_run0 := by decide +kernel

private def box27686_14_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram396_run0.bind (run row27686Orientation.signs 19 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493))).map Grid.toRows)
private def box27686_14_gram396_run32 : Option (Grid 12) := box27686_14_gram396_run32Rows.map Grid.ofRows
private theorem box27686_14_gram396_run32_eq : (box27686_14_gram396_run0.bind (run row27686Orientation.signs 19 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493)) = box27686_14_gram396_run32 := by decide +kernel

private theorem box27686_14_gram396_run : box27686_14_gram394_right.bind (run row27686Orientation.signs 51 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493a9839783a2738273527381732173807376a284715371a051a341a621a9409840321084a761a587a390a380a3a983a273a0738073507387a175a1a471a371a621) = box27686_14_gram396_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493a9839783a2738273527381732173807376a284715371a051a341a621a9409840321084a761a587a390a380a3a983a273a0738073507387a175a1a471a371a621 box27686_14_gram396_run0_eq (box27686_14_gram396_run32_eq)

def box27686_14_gram396 : Tree 12 := .close 51 0x63a996b863b8b39898b6635296719741a62186217621a94098409140321061a582a390a38493a9839783a2738273527381732173807376a284715371a051a341a621a9409840321084a761a587a390a380a3a983a273a0738073507387a175a1a471a371a621
private theorem box27686_14_gram396_checked : box27686_14_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram396_run (by decide +kernel)

def box27686_14_gram394 : Tree 12 := .split 38 0x61a52173a621321061a5a273217332102173a6536352984032108493527321736372981032108473217380734031a9402130321087a375a32173a073914375a1a471a3715371437170312130 1 10 (125440880142127) box27686_14_gram395 box27686_14_gram396
private theorem box27686_14_gram394_checked : box27686_14_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram390_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram394_run box27686_14_gram394_left_eq box27686_14_gram394_right_eq box27686_14_gram395_checked box27686_14_gram396_checked

def box27686_14_gram390 : Tree 12 := .split 0 0x0 1 7 (-79087867400196) box27686_14_gram391 box27686_14_gram394
private theorem box27686_14_gram390_checked : box27686_14_gram390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram382_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram390_run box27686_14_gram390_left_eq box27686_14_gram390_right_eq box27686_14_gram391_checked box27686_14_gram394_checked

def box27686_14_gram382 : Tree 12 := .split 2 0x75a1a941 3 7 (3140040204500) box27686_14_gram383 box27686_14_gram390
theorem box27686_14_gram382_checked : box27686_14_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram381_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram382_run box27686_14_gram382_left_eq box27686_14_gram382_right_eq box27686_14_gram383_checked box27686_14_gram390_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
