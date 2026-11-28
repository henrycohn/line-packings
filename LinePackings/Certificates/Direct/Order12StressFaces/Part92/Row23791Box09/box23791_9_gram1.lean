module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box09.Bounds

/-! # Gram checks for row 23791 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram0_left.bind (run row23791Orientation.signs 6 0x321061522130321021602130))).map Grid.toRows)
private def box23791_9_gram1_run0 : Option (Grid 12) := box23791_9_gram1_run0Rows.map Grid.ofRows
private theorem box23791_9_gram1_run0_eq : (box23791_9_gram0_left.bind (run row23791Orientation.signs 6 0x321061522130321021602130)) = box23791_9_gram1_run0 := by decide +kernel

private theorem box23791_9_gram1_run : box23791_9_gram0_left.bind (run row23791Orientation.signs 6 0x321061522130321021602130) = box23791_9_gram1_run0 :=
  box23791_9_gram1_run0_eq

private def box23791_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram1_run0 0 0 0 7 (79811937893275) false).map Grid.toRows)
private def box23791_9_gram1_left : Option (Grid 12) := box23791_9_gram1_leftRows.map Grid.ofRows
private theorem box23791_9_gram1_left_eq : splitChild? row23791Orientation.signs box23791_9_gram1_run0 0 0 0 7 (79811937893275) false = box23791_9_gram1_left := by decide +kernel

private def box23791_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram1_run0 0 0 0 7 (79811937893275) true).map Grid.toRows)
private def box23791_9_gram1_right : Option (Grid 12) := box23791_9_gram1_rightRows.map Grid.ofRows
private theorem box23791_9_gram1_right_eq : splitChild? row23791Orientation.signs box23791_9_gram1_run0 0 0 0 7 (79811937893275) true = box23791_9_gram1_right := by decide +kernel

private def box23791_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram1_left.bind (run row23791Orientation.signs 32 0x94a77480a597a56284b1876180617180a697a2979276b1849253756250626152847097602160213076206072706287617690976076208072607250727681975071307320))).map Grid.toRows)
private def box23791_9_gram2_run0 : Option (Grid 12) := box23791_9_gram2_run0Rows.map Grid.ofRows
private theorem box23791_9_gram2_run0_eq : (box23791_9_gram1_left.bind (run row23791Orientation.signs 32 0x94a77480a597a56284b1876180617180a697a2979276b1849253756250626152847097602160213076206072706287617690976076208072607250727681975071307320)) = box23791_9_gram2_run0 := by decide +kernel

private def box23791_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram2_run0.bind (run row23791Orientation.signs 2 0x94a77480))).map Grid.toRows)
private def box23791_9_gram2_run32 : Option (Grid 12) := box23791_9_gram2_run32Rows.map Grid.ofRows
private theorem box23791_9_gram2_run32_eq : (box23791_9_gram2_run0.bind (run row23791Orientation.signs 2 0x94a77480)) = box23791_9_gram2_run32 := by decide +kernel

private theorem box23791_9_gram2_run : box23791_9_gram1_left.bind (run row23791Orientation.signs 34 0x94a77480a597a56284b1876180617180a697a2979276b1849253756250626152847097602160213076206072706287617690976076208072607250727681975071307320) = box23791_9_gram2_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x94a77480a597a56284b1876180617180a697a2979276b1849253756250626152847097602160213076206072706287617690976076208072607250727681975071307320 box23791_9_gram2_run0_eq (box23791_9_gram2_run32_eq)

private def box23791_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram2_run32 0 0 1 2 (85826771362892) false).map Grid.toRows)
private def box23791_9_gram2_left : Option (Grid 12) := box23791_9_gram2_leftRows.map Grid.ofRows
private theorem box23791_9_gram2_left_eq : splitChild? row23791Orientation.signs box23791_9_gram2_run32 0 0 1 2 (85826771362892) false = box23791_9_gram2_left := by decide +kernel

private def box23791_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram2_run32 0 0 1 2 (85826771362892) true).map Grid.toRows)
private def box23791_9_gram2_right : Option (Grid 12) := box23791_9_gram2_rightRows.map Grid.ofRows
private theorem box23791_9_gram2_right_eq : splitChild? row23791Orientation.signs box23791_9_gram2_run32 0 0 1 2 (85826771362892) true = box23791_9_gram2_right := by decide +kernel

private def box23791_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram2_left.bind (run row23791Orientation.signs 11 0x709697a5a5415470a17671a4a1627162615250217490))).map Grid.toRows)
private def box23791_9_gram3_run0 : Option (Grid 12) := box23791_9_gram3_run0Rows.map Grid.ofRows
private theorem box23791_9_gram3_run0_eq : (box23791_9_gram2_left.bind (run row23791Orientation.signs 11 0x709697a5a5415470a17671a4a1627162615250217490)) = box23791_9_gram3_run0 := by decide +kernel

private theorem box23791_9_gram3_run : box23791_9_gram2_left.bind (run row23791Orientation.signs 11 0x709697a5a5415470a17671a4a1627162615250217490) = box23791_9_gram3_run0 :=
  box23791_9_gram3_run0_eq

def box23791_9_gram3 : Tree 12 := .close 11 0x709697a5a5415470a17671a4a1627162615250217490
private theorem box23791_9_gram3_checked : box23791_9_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram3_run (by decide +kernel)

private def box23791_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram2_right.bind (run row23791Orientation.signs 19 0xa395a3757562a54176905470762073105310a176716270626152605250217180213073203210))).map Grid.toRows)
private def box23791_9_gram4_run0 : Option (Grid 12) := box23791_9_gram4_run0Rows.map Grid.ofRows
private theorem box23791_9_gram4_run0_eq : (box23791_9_gram2_right.bind (run row23791Orientation.signs 19 0xa395a3757562a54176905470762073105310a176716270626152605250217180213073203210)) = box23791_9_gram4_run0 := by decide +kernel

private theorem box23791_9_gram4_run : box23791_9_gram2_right.bind (run row23791Orientation.signs 19 0xa395a3757562a54176905470762073105310a176716270626152605250217180213073203210) = box23791_9_gram4_run0 :=
  box23791_9_gram4_run0_eq

def box23791_9_gram4 : Tree 12 := .close 19 0xa395a3757562a54176905470762073105310a176716270626152605250217180213073203210
private theorem box23791_9_gram4_checked : box23791_9_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram4_run (by decide +kernel)

def box23791_9_gram2 : Tree 12 := .split 34 0x94a77480a597a56284b1876180617180a697a2979276b1849253756250626152847097602160213076206072706287617690976076208072607250727681975071307320 1 2 (85826771362892) box23791_9_gram3 box23791_9_gram4
private theorem box23791_9_gram2_checked : box23791_9_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram2_run box23791_9_gram2_left_eq box23791_9_gram2_right_eq box23791_9_gram3_checked box23791_9_gram4_checked

private theorem box23791_9_gram5_run : box23791_9_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_9_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_9_gram1_right

private def box23791_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram1_right 0 0 1 2 (84572268921192) false).map Grid.toRows)
private def box23791_9_gram5_left : Option (Grid 12) := box23791_9_gram5_leftRows.map Grid.ofRows
private theorem box23791_9_gram5_left_eq : splitChild? row23791Orientation.signs box23791_9_gram1_right 0 0 1 2 (84572268921192) false = box23791_9_gram5_left := by decide +kernel

private def box23791_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram1_right 0 0 1 2 (84572268921192) true).map Grid.toRows)
private def box23791_9_gram5_right : Option (Grid 12) := box23791_9_gram5_rightRows.map Grid.ofRows
private theorem box23791_9_gram5_right_eq : splitChild? row23791Orientation.signs box23791_9_gram1_right 0 0 1 2 (84572268921192) true = box23791_9_gram5_right := by decide +kernel

private def box23791_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram5_left.bind (run row23791Orientation.signs 9 0x615264815481216060528532813250213210))).map Grid.toRows)
private def box23791_9_gram6_run0 : Option (Grid 12) := box23791_9_gram6_run0Rows.map Grid.ofRows
private theorem box23791_9_gram6_run0_eq : (box23791_9_gram5_left.bind (run row23791Orientation.signs 9 0x615264815481216060528532813250213210)) = box23791_9_gram6_run0 := by decide +kernel

private theorem box23791_9_gram6_run : box23791_9_gram5_left.bind (run row23791Orientation.signs 9 0x615264815481216060528532813250213210) = box23791_9_gram6_run0 :=
  box23791_9_gram6_run0_eq

private def box23791_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram6_run0 0 0 0 7 (101090311737324) false).map Grid.toRows)
private def box23791_9_gram6_left : Option (Grid 12) := box23791_9_gram6_leftRows.map Grid.ofRows
private theorem box23791_9_gram6_left_eq : splitChild? row23791Orientation.signs box23791_9_gram6_run0 0 0 0 7 (101090311737324) false = box23791_9_gram6_left := by decide +kernel

private def box23791_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram6_run0 0 0 0 7 (101090311737324) true).map Grid.toRows)
private def box23791_9_gram6_right : Option (Grid 12) := box23791_9_gram6_rightRows.map Grid.ofRows
private theorem box23791_9_gram6_right_eq : splitChild? row23791Orientation.signs box23791_9_gram6_run0 0 0 0 7 (101090311737324) true = box23791_9_gram6_right := by decide +kernel

private def box23791_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram6_left.bind (run row23791Orientation.signs 3 0x813282617620))).map Grid.toRows)
private def box23791_9_gram7_run0 : Option (Grid 12) := box23791_9_gram7_run0Rows.map Grid.ofRows
private theorem box23791_9_gram7_run0_eq : (box23791_9_gram6_left.bind (run row23791Orientation.signs 3 0x813282617620)) = box23791_9_gram7_run0 := by decide +kernel

private theorem box23791_9_gram7_run : box23791_9_gram6_left.bind (run row23791Orientation.signs 3 0x813282617620) = box23791_9_gram7_run0 :=
  box23791_9_gram7_run0_eq

private def box23791_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram7_run0 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23791_9_gram7_left : Option (Grid 12) := box23791_9_gram7_leftRows.map Grid.ofRows
private theorem box23791_9_gram7_left_eq : splitChild? row23791Orientation.signs box23791_9_gram7_run0 0 0 1 2 (71324576779348) false = box23791_9_gram7_left := by decide +kernel

private def box23791_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram7_run0 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23791_9_gram7_right : Option (Grid 12) := box23791_9_gram7_rightRows.map Grid.ofRows
private theorem box23791_9_gram7_right_eq : splitChild? row23791Orientation.signs box23791_9_gram7_run0 0 0 1 2 (71324576779348) true = box23791_9_gram7_right := by decide +kernel

private def box23791_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram7_left.bind (run row23791Orientation.signs 30 0x91a7a197a17671b4b18297627162813282619231746021607620b2879186b18498636352605281328761826132518421642163215021712061204210))).map Grid.toRows)
private def box23791_9_gram8_run0 : Option (Grid 12) := box23791_9_gram8_run0Rows.map Grid.ofRows
private theorem box23791_9_gram8_run0_eq : (box23791_9_gram7_left.bind (run row23791Orientation.signs 30 0x91a7a197a17671b4b18297627162813282619231746021607620b2879186b18498636352605281328761826132518421642163215021712061204210)) = box23791_9_gram8_run0 := by decide +kernel

private theorem box23791_9_gram8_run : box23791_9_gram7_left.bind (run row23791Orientation.signs 30 0x91a7a197a17671b4b18297627162813282619231746021607620b2879186b18498636352605281328761826132518421642163215021712061204210) = box23791_9_gram8_run0 :=
  box23791_9_gram8_run0_eq

def box23791_9_gram8 : Tree 12 := .close 30 0x91a7a197a17671b4b18297627162813282619231746021607620b2879186b18498636352605281328761826132518421642163215021712061204210
private theorem box23791_9_gram8_checked : box23791_9_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram8_run (by decide +kernel)

private def box23791_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram7_right.bind (run row23791Orientation.signs 32 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a8969186739592839762956291627532813282619231928391628132438182619231847076207410a8b7918692839863635261526052873281328032826153215021732071203210))).map Grid.toRows)
private def box23791_9_gram9_run0 : Option (Grid 12) := box23791_9_gram9_run0Rows.map Grid.ofRows
private theorem box23791_9_gram9_run0_eq : (box23791_9_gram7_right.bind (run row23791Orientation.signs 32 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a8969186739592839762956291627532813282619231928391628132438182619231847076207410a8b7918692839863635261526052873281328032826153215021732071203210)) = box23791_9_gram9_run0 := by decide +kernel

private def box23791_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram9_run0.bind (run row23791Orientation.signs 28 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a896918673959283))).map Grid.toRows)
private def box23791_9_gram9_run32 : Option (Grid 12) := box23791_9_gram9_run32Rows.map Grid.ofRows
private theorem box23791_9_gram9_run32_eq : (box23791_9_gram9_run0.bind (run row23791Orientation.signs 28 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a896918673959283)) = box23791_9_gram9_run32 := by decide +kernel

private theorem box23791_9_gram9_run : box23791_9_gram7_right.bind (run row23791Orientation.signs 60 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a8969186739592839762956291627532813282619231928391628132438182619231847076207410a8b7918692839863635261526052873281328032826153215021732071203210) = box23791_9_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 28 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a8969186739592839762956291627532813282619231928391628132438182619231847076207410a8b7918692839863635261526052873281328032826153215021732071203210 box23791_9_gram9_run0_eq (box23791_9_gram9_run32_eq)

private def box23791_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram9_run32 0 0 0 7 (90451124815299) false).map Grid.toRows)
private def box23791_9_gram9_left : Option (Grid 12) := box23791_9_gram9_leftRows.map Grid.ofRows
private theorem box23791_9_gram9_left_eq : splitChild? row23791Orientation.signs box23791_9_gram9_run32 0 0 0 7 (90451124815299) false = box23791_9_gram9_left := by decide +kernel

private def box23791_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram9_run32 0 0 0 7 (90451124815299) true).map Grid.toRows)
private def box23791_9_gram9_right : Option (Grid 12) := box23791_9_gram9_rightRows.map Grid.ofRows
private theorem box23791_9_gram9_right_eq : splitChild? row23791Orientation.signs box23791_9_gram9_run32 0 0 0 7 (90451124815299) true = box23791_9_gram9_right := by decide +kernel

private def box23791_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram9_left.bind (run row23791Orientation.signs 7 0x71a991a7a197a176976276207120))).map Grid.toRows)
private def box23791_9_gram10_run0 : Option (Grid 12) := box23791_9_gram10_run0Rows.map Grid.ofRows
private theorem box23791_9_gram10_run0_eq : (box23791_9_gram9_left.bind (run row23791Orientation.signs 7 0x71a991a7a197a176976276207120)) = box23791_9_gram10_run0 := by decide +kernel

private theorem box23791_9_gram10_run : box23791_9_gram9_left.bind (run row23791Orientation.signs 7 0x71a991a7a197a176976276207120) = box23791_9_gram10_run0 :=
  box23791_9_gram10_run0_eq

def box23791_9_gram10 : Tree 12 := .close 7 0x71a991a7a197a176976276207120
private theorem box23791_9_gram10_checked : box23791_9_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram10_run (by decide +kernel)

private def box23791_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram9_right.bind (run row23791Orientation.signs 32 0x217071a991a7a18771a4a893a8729762a39198617451a24154319231432191a7a176a37571a4a1934273a572753274324371426143514251a541547091a7a697a297a1767395a3759762647187617451a5416470547076207120))).map Grid.toRows)
private def box23791_9_gram11_run0 : Option (Grid 12) := box23791_9_gram11_run0Rows.map Grid.ofRows
private theorem box23791_9_gram11_run0_eq : (box23791_9_gram9_right.bind (run row23791Orientation.signs 32 0x217071a991a7a18771a4a893a8729762a39198617451a24154319231432191a7a176a37571a4a1934273a572753274324371426143514251a541547091a7a697a297a1767395a3759762647187617451a5416470547076207120)) = box23791_9_gram11_run0 := by decide +kernel

private def box23791_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram11_run0.bind (run row23791Orientation.signs 13 0x217071a991a7a18771a4a893a8729762a39198617451a2415431))).map Grid.toRows)
private def box23791_9_gram11_run32 : Option (Grid 12) := box23791_9_gram11_run32Rows.map Grid.ofRows
private theorem box23791_9_gram11_run32_eq : (box23791_9_gram11_run0.bind (run row23791Orientation.signs 13 0x217071a991a7a18771a4a893a8729762a39198617451a2415431)) = box23791_9_gram11_run32 := by decide +kernel

private theorem box23791_9_gram11_run : box23791_9_gram9_right.bind (run row23791Orientation.signs 45 0x217071a991a7a18771a4a893a8729762a39198617451a24154319231432191a7a176a37571a4a1934273a572753274324371426143514251a541547091a7a697a297a1767395a3759762647187617451a5416470547076207120) = box23791_9_gram11_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x217071a991a7a18771a4a893a8729762a39198617451a24154319231432191a7a176a37571a4a1934273a572753274324371426143514251a541547091a7a697a297a1767395a3759762647187617451a5416470547076207120 box23791_9_gram11_run0_eq (box23791_9_gram11_run32_eq)

def box23791_9_gram11 : Tree 12 := .close 45 0x217071a991a7a18771a4a893a8729762a39198617451a24154319231432191a7a176a37571a4a1934273a572753274324371426143514251a541547091a7a697a297a1767395a3759762647187617451a5416470547076207120
private theorem box23791_9_gram11_checked : box23791_9_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram11_run (by decide +kernel)

def box23791_9_gram9 : Tree 12 := .split 60 0x7432428184717432435142515470a176a5727532a697a29773959283a18271829762956275327681428182619231a297a8969186739592839762956291627532813282619231928391628132438182619231847076207410a8b7918692839863635261526052873281328032826153215021732071203210 0 7 (90451124815299) box23791_9_gram10 box23791_9_gram11
private theorem box23791_9_gram9_checked : box23791_9_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram9_run box23791_9_gram9_left_eq box23791_9_gram9_right_eq box23791_9_gram10_checked box23791_9_gram11_checked

def box23791_9_gram7 : Tree 12 := .split 3 0x813282617620 1 2 (71324576779348) box23791_9_gram8 box23791_9_gram9
private theorem box23791_9_gram7_checked : box23791_9_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram7_run box23791_9_gram7_left_eq box23791_9_gram7_right_eq box23791_9_gram8_checked box23791_9_gram9_checked

private def box23791_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram6_right.bind (run row23791Orientation.signs 3 0x813282617620))).map Grid.toRows)
private def box23791_9_gram12_run0 : Option (Grid 12) := box23791_9_gram12_run0Rows.map Grid.ofRows
private theorem box23791_9_gram12_run0_eq : (box23791_9_gram6_right.bind (run row23791Orientation.signs 3 0x813282617620)) = box23791_9_gram12_run0 := by decide +kernel

private theorem box23791_9_gram12_run : box23791_9_gram6_right.bind (run row23791Orientation.signs 3 0x813282617620) = box23791_9_gram12_run0 :=
  box23791_9_gram12_run0_eq

private def box23791_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram12_run0 0 0 1 2 (71324576779348) false).map Grid.toRows)
private def box23791_9_gram12_left : Option (Grid 12) := box23791_9_gram12_leftRows.map Grid.ofRows
private theorem box23791_9_gram12_left_eq : splitChild? row23791Orientation.signs box23791_9_gram12_run0 0 0 1 2 (71324576779348) false = box23791_9_gram12_left := by decide +kernel

private def box23791_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram12_run0 0 0 1 2 (71324576779348) true).map Grid.toRows)
private def box23791_9_gram12_right : Option (Grid 12) := box23791_9_gram12_rightRows.map Grid.ofRows
private theorem box23791_9_gram12_right_eq : splitChild? row23791Orientation.signs box23791_9_gram12_run0 0 0 1 2 (71324576779348) true = box23791_9_gram12_right := by decide +kernel

private def box23791_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram12_left.bind (run row23791Orientation.signs 32 0xa287a896a2969863a692a6718761716076206310a297a17671b4b18492839863a692b18297626052843281328471826192315021746071602160762064106310b28791869283986363526052813287618261325163215021712061204210))).map Grid.toRows)
private def box23791_9_gram13_run0 : Option (Grid 12) := box23791_9_gram13_run0Rows.map Grid.ofRows
private theorem box23791_9_gram13_run0_eq : (box23791_9_gram12_left.bind (run row23791Orientation.signs 32 0xa287a896a2969863a692a6718761716076206310a297a17671b4b18492839863a692b18297626052843281328471826192315021746071602160762064106310b28791869283986363526052813287618261325163215021712061204210)) = box23791_9_gram13_run0 := by decide +kernel

private def box23791_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram13_run0.bind (run row23791Orientation.signs 15 0xa287a896a2969863a692a6718761716076206310a297a17671b4b1849283))).map Grid.toRows)
private def box23791_9_gram13_run32 : Option (Grid 12) := box23791_9_gram13_run32Rows.map Grid.ofRows
private theorem box23791_9_gram13_run32_eq : (box23791_9_gram13_run0.bind (run row23791Orientation.signs 15 0xa287a896a2969863a692a6718761716076206310a297a17671b4b1849283)) = box23791_9_gram13_run32 := by decide +kernel

private theorem box23791_9_gram13_run : box23791_9_gram12_left.bind (run row23791Orientation.signs 47 0xa287a896a2969863a692a6718761716076206310a297a17671b4b18492839863a692b18297626052843281328471826192315021746071602160762064106310b28791869283986363526052813287618261325163215021712061204210) = box23791_9_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 15 0xa287a896a2969863a692a6718761716076206310a297a17671b4b18492839863a692b18297626052843281328471826192315021746071602160762064106310b28791869283986363526052813287618261325163215021712061204210 box23791_9_gram13_run0_eq (box23791_9_gram13_run32_eq)

def box23791_9_gram13 : Tree 12 := .close 47 0xa287a896a2969863a692a6718761716076206310a297a17671b4b18492839863a692b18297626052843281328471826192315021746071602160762064106310b28791869283986363526052813287618261325163215021712061204210
private theorem box23791_9_gram13_checked : box23791_9_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram13_run (by decide +kernel)

private def box23791_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram12_right.bind (run row23791Orientation.signs 25 0x54819283b382826191628532813282619231813282616410b287918692839863635261526052813287216321502171203210))).map Grid.toRows)
private def box23791_9_gram14_run0 : Option (Grid 12) := box23791_9_gram14_run0Rows.map Grid.ofRows
private theorem box23791_9_gram14_run0_eq : (box23791_9_gram12_right.bind (run row23791Orientation.signs 25 0x54819283b382826191628532813282619231813282616410b287918692839863635261526052813287216321502171203210)) = box23791_9_gram14_run0 := by decide +kernel

private theorem box23791_9_gram14_run : box23791_9_gram12_right.bind (run row23791Orientation.signs 25 0x54819283b382826191628532813282619231813282616410b287918692839863635261526052813287216321502171203210) = box23791_9_gram14_run0 :=
  box23791_9_gram14_run0_eq

private def box23791_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram14_run0 0 0 0 7 (111729498659348) false).map Grid.toRows)
private def box23791_9_gram14_left : Option (Grid 12) := box23791_9_gram14_leftRows.map Grid.ofRows
private theorem box23791_9_gram14_left_eq : splitChild? row23791Orientation.signs box23791_9_gram14_run0 0 0 0 7 (111729498659348) false = box23791_9_gram14_left := by decide +kernel

private def box23791_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram14_run0 0 0 0 7 (111729498659348) true).map Grid.toRows)
private def box23791_9_gram14_right : Option (Grid 12) := box23791_9_gram14_rightRows.map Grid.ofRows
private theorem box23791_9_gram14_right_eq : splitChild? row23791Orientation.signs box23791_9_gram14_run0 0 0 0 7 (111729498659348) true = box23791_9_gram14_right := by decide +kernel

private def box23791_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram14_left.bind (run row23791Orientation.signs 21 0x427354314321427343214273437143214261647174516470547075326481438184717460762073207120))).map Grid.toRows)
private def box23791_9_gram15_run0 : Option (Grid 12) := box23791_9_gram15_run0Rows.map Grid.ofRows
private theorem box23791_9_gram15_run0_eq : (box23791_9_gram14_left.bind (run row23791Orientation.signs 21 0x427354314321427343214273437143214261647174516470547075326481438184717460762073207120)) = box23791_9_gram15_run0 := by decide +kernel

private theorem box23791_9_gram15_run : box23791_9_gram14_left.bind (run row23791Orientation.signs 21 0x427354314321427343214273437143214261647174516470547075326481438184717460762073207120) = box23791_9_gram15_run0 :=
  box23791_9_gram15_run0_eq

private def box23791_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram15_run0 0 0 1 2 (77948422850270) false).map Grid.toRows)
private def box23791_9_gram15_left : Option (Grid 12) := box23791_9_gram15_leftRows.map Grid.ofRows
private theorem box23791_9_gram15_left_eq : splitChild? row23791Orientation.signs box23791_9_gram15_run0 0 0 1 2 (77948422850270) false = box23791_9_gram15_left := by decide +kernel

private def box23791_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram15_run0 0 0 1 2 (77948422850270) true).map Grid.toRows)
private def box23791_9_gram15_right : Option (Grid 12) := box23791_9_gram15_rightRows.map Grid.ofRows
private theorem box23791_9_gram15_right_eq : splitChild? row23791Orientation.signs box23791_9_gram15_run0 0 0 1 2 (77948422850270) true = box23791_9_gram15_right := by decide +kernel

private def box23791_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram15_left.bind (run row23791Orientation.signs 16 0x81b4b1828432813282614321b287427361528132425187214321732071203210))).map Grid.toRows)
private def box23791_9_gram16_run0 : Option (Grid 12) := box23791_9_gram16_run0Rows.map Grid.ofRows
private theorem box23791_9_gram16_run0_eq : (box23791_9_gram15_left.bind (run row23791Orientation.signs 16 0x81b4b1828432813282614321b287427361528132425187214321732071203210)) = box23791_9_gram16_run0 := by decide +kernel

private theorem box23791_9_gram16_run : box23791_9_gram15_left.bind (run row23791Orientation.signs 16 0x81b4b1828432813282614321b287427361528132425187214321732071203210) = box23791_9_gram16_run0 :=
  box23791_9_gram16_run0_eq

def box23791_9_gram16 : Tree 12 := .close 16 0x81b4b1828432813282614321b287427361528132425187214321732071203210
private theorem box23791_9_gram16_checked : box23791_9_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram16_run (by decide +kernel)

private def box23791_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram15_right.bind (run row23791Orientation.signs 32 0x217071a991a79186a17671a4a1939863a69297629162a3427432813282619231632143217620a2979186928342739863975395629162635261526052753242519231532143215021732071203210))).map Grid.toRows)
private def box23791_9_gram17_run0 : Option (Grid 12) := box23791_9_gram17_run0Rows.map Grid.ofRows
private theorem box23791_9_gram17_run0_eq : (box23791_9_gram15_right.bind (run row23791Orientation.signs 32 0x217071a991a79186a17671a4a1939863a69297629162a3427432813282619231632143217620a2979186928342739863975395629162635261526052753242519231532143215021732071203210)) = box23791_9_gram17_run0 := by decide +kernel

private def box23791_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram17_run0.bind (run row23791Orientation.signs 7 0x217071a991a79186a17671a4a193))).map Grid.toRows)
private def box23791_9_gram17_run32 : Option (Grid 12) := box23791_9_gram17_run32Rows.map Grid.ofRows
private theorem box23791_9_gram17_run32_eq : (box23791_9_gram17_run0.bind (run row23791Orientation.signs 7 0x217071a991a79186a17671a4a193)) = box23791_9_gram17_run32 := by decide +kernel

private theorem box23791_9_gram17_run : box23791_9_gram15_right.bind (run row23791Orientation.signs 39 0x217071a991a79186a17671a4a1939863a69297629162a3427432813282619231632143217620a2979186928342739863975395629162635261526052753242519231532143215021732071203210) = box23791_9_gram17_run32 :=
  run_from_eq row23791Orientation.signs 32 7 0x217071a991a79186a17671a4a1939863a69297629162a3427432813282619231632143217620a2979186928342739863975395629162635261526052753242519231532143215021732071203210 box23791_9_gram17_run0_eq (box23791_9_gram17_run32_eq)

def box23791_9_gram17 : Tree 12 := .close 39 0x217071a991a79186a17671a4a1939863a69297629162a3427432813282619231632143217620a2979186928342739863975395629162635261526052753242519231532143215021732071203210
private theorem box23791_9_gram17_checked : box23791_9_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram17_run (by decide +kernel)

def box23791_9_gram15 : Tree 12 := .split 21 0x427354314321427343214273437143214261647174516470547075326481438184717460762073207120 1 2 (77948422850270) box23791_9_gram16 box23791_9_gram17
private theorem box23791_9_gram15_checked : box23791_9_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram15_run box23791_9_gram15_left_eq box23791_9_gram15_right_eq box23791_9_gram16_checked box23791_9_gram17_checked

private def box23791_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram14_right.bind (run row23791Orientation.signs 26 0x217071b4b184b18284b184717451872171b4b184b273b382b182548184717451b273b38284324251b27375327460762073207120))).map Grid.toRows)
private def box23791_9_gram18_run0 : Option (Grid 12) := box23791_9_gram18_run0Rows.map Grid.ofRows
private theorem box23791_9_gram18_run0_eq : (box23791_9_gram14_right.bind (run row23791Orientation.signs 26 0x217071b4b184b18284b184717451872171b4b184b273b382b182548184717451b273b38284324251b27375327460762073207120)) = box23791_9_gram18_run0 := by decide +kernel

private theorem box23791_9_gram18_run : box23791_9_gram14_right.bind (run row23791Orientation.signs 26 0x217071b4b184b18284b184717451872171b4b184b273b382b182548184717451b273b38284324251b27375327460762073207120) = box23791_9_gram18_run0 :=
  box23791_9_gram18_run0_eq

def box23791_9_gram18 : Tree 12 := .close 26 0x217071b4b184b18284b184717451872171b4b184b273b382b182548184717451b273b38284324251b27375327460762073207120
private theorem box23791_9_gram18_checked : box23791_9_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram18_run (by decide +kernel)

def box23791_9_gram14 : Tree 12 := .split 25 0x54819283b382826191628532813282619231813282616410b287918692839863635261526052813287216321502171203210 0 7 (111729498659348) box23791_9_gram15 box23791_9_gram18
private theorem box23791_9_gram14_checked : box23791_9_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram14_run box23791_9_gram14_left_eq box23791_9_gram14_right_eq box23791_9_gram15_checked box23791_9_gram18_checked

def box23791_9_gram12 : Tree 12 := .split 3 0x813282617620 1 2 (71324576779348) box23791_9_gram13 box23791_9_gram14
private theorem box23791_9_gram12_checked : box23791_9_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram12_run box23791_9_gram12_left_eq box23791_9_gram12_right_eq box23791_9_gram13_checked box23791_9_gram14_checked

def box23791_9_gram6 : Tree 12 := .split 9 0x615264815481216060528532813250213210 0 7 (101090311737324) box23791_9_gram7 box23791_9_gram12
private theorem box23791_9_gram6_checked : box23791_9_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram6_run box23791_9_gram6_left_eq box23791_9_gram6_right_eq box23791_9_gram7_checked box23791_9_gram12_checked

private def box23791_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram5_right.bind (run row23791Orientation.signs 32 0x8432548143818261806142518720918692839863718263528532813280325481428185618261806191603210605285328132826150212130321061522130321021303210))).map Grid.toRows)
private def box23791_9_gram19_run0 : Option (Grid 12) := box23791_9_gram19_run0Rows.map Grid.ofRows
private theorem box23791_9_gram19_run0_eq : (box23791_9_gram5_right.bind (run row23791Orientation.signs 32 0x8432548143818261806142518720918692839863718263528532813280325481428185618261806191603210605285328132826150212130321061522130321021303210)) = box23791_9_gram19_run0 := by decide +kernel

private def box23791_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram19_run0.bind (run row23791Orientation.signs 2 0x84325481))).map Grid.toRows)
private def box23791_9_gram19_run32 : Option (Grid 12) := box23791_9_gram19_run32Rows.map Grid.ofRows
private theorem box23791_9_gram19_run32_eq : (box23791_9_gram19_run0.bind (run row23791Orientation.signs 2 0x84325481)) = box23791_9_gram19_run32 := by decide +kernel

private theorem box23791_9_gram19_run : box23791_9_gram5_right.bind (run row23791Orientation.signs 34 0x8432548143818261806142518720918692839863718263528532813280325481428185618261806191603210605285328132826150212130321061522130321021303210) = box23791_9_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 2 0x8432548143818261806142518720918692839863718263528532813280325481428185618261806191603210605285328132826150212130321061522130321021303210 box23791_9_gram19_run0_eq (box23791_9_gram19_run32_eq)

private def box23791_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram19_run32 0 0 0 7 (101090311737324) false).map Grid.toRows)
private def box23791_9_gram19_left : Option (Grid 12) := box23791_9_gram19_leftRows.map Grid.ofRows
private theorem box23791_9_gram19_left_eq : splitChild? row23791Orientation.signs box23791_9_gram19_run32 0 0 0 7 (101090311737324) false = box23791_9_gram19_left := by decide +kernel

private def box23791_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram19_run32 0 0 0 7 (101090311737324) true).map Grid.toRows)
private def box23791_9_gram19_right : Option (Grid 12) := box23791_9_gram19_rightRows.map Grid.ofRows
private theorem box23791_9_gram19_right_eq : splitChild? row23791Orientation.signs box23791_9_gram19_run32 0 0 0 7 (101090311737324) true = box23791_9_gram19_right := by decide +kernel

private def box23791_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram19_left.bind (run row23791Orientation.signs 4 0xa8b7768187207120))).map Grid.toRows)
private def box23791_9_gram20_run0 : Option (Grid 12) := box23791_9_gram20_run0Rows.map Grid.ofRows
private theorem box23791_9_gram20_run0_eq : (box23791_9_gram19_left.bind (run row23791Orientation.signs 4 0xa8b7768187207120)) = box23791_9_gram20_run0 := by decide +kernel

private theorem box23791_9_gram20_run : box23791_9_gram19_left.bind (run row23791Orientation.signs 4 0xa8b7768187207120) = box23791_9_gram20_run0 :=
  box23791_9_gram20_run0_eq

private def box23791_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram20_run0 0 0 0 7 (90451124815299) false).map Grid.toRows)
private def box23791_9_gram20_left : Option (Grid 12) := box23791_9_gram20_leftRows.map Grid.ofRows
private theorem box23791_9_gram20_left_eq : splitChild? row23791Orientation.signs box23791_9_gram20_run0 0 0 0 7 (90451124815299) false = box23791_9_gram20_left := by decide +kernel

private def box23791_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram20_run0 0 0 0 7 (90451124815299) true).map Grid.toRows)
private def box23791_9_gram20_right : Option (Grid 12) := box23791_9_gram20_rightRows.map Grid.ofRows
private theorem box23791_9_gram20_right_eq : splitChild? row23791Orientation.signs box23791_9_gram20_run0 0 0 0 7 (90451124815299) true = box23791_9_gram20_right := by decide +kernel

private def box23791_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram20_left.bind (run row23791Orientation.signs 19 0x709697a5a5415470a597a176a5624051547097607620a697a297607275627681976076207120))).map Grid.toRows)
private def box23791_9_gram21_run0 : Option (Grid 12) := box23791_9_gram21_run0Rows.map Grid.ofRows
private theorem box23791_9_gram21_run0_eq : (box23791_9_gram20_left.bind (run row23791Orientation.signs 19 0x709697a5a5415470a597a176a5624051547097607620a697a297607275627681976076207120)) = box23791_9_gram21_run0 := by decide +kernel

private theorem box23791_9_gram21_run : box23791_9_gram20_left.bind (run row23791Orientation.signs 19 0x709697a5a5415470a597a176a5624051547097607620a697a297607275627681976076207120) = box23791_9_gram21_run0 :=
  box23791_9_gram21_run0_eq

def box23791_9_gram21 : Tree 12 := .close 19 0x709697a5a5415470a597a176a5624051547097607620a697a297607275627681976076207120
private theorem box23791_9_gram21_checked : box23791_9_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram21_run (by decide +kernel)

private def box23791_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram20_right.bind (run row23791Orientation.signs 7 0xa896a697a2979760768176207120))).map Grid.toRows)
private def box23791_9_gram22_run0 : Option (Grid 12) := box23791_9_gram22_run0Rows.map Grid.ofRows
private theorem box23791_9_gram22_run0_eq : (box23791_9_gram20_right.bind (run row23791Orientation.signs 7 0xa896a697a2979760768176207120)) = box23791_9_gram22_run0 := by decide +kernel

private theorem box23791_9_gram22_run : box23791_9_gram20_right.bind (run row23791Orientation.signs 7 0xa896a697a2979760768176207120) = box23791_9_gram22_run0 :=
  box23791_9_gram22_run0_eq

private def box23791_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram22_run0 0 0 1 2 (94010632572382) false).map Grid.toRows)
private def box23791_9_gram22_left : Option (Grid 12) := box23791_9_gram22_leftRows.map Grid.ofRows
private theorem box23791_9_gram22_left_eq : splitChild? row23791Orientation.signs box23791_9_gram22_run0 0 0 1 2 (94010632572382) false = box23791_9_gram22_left := by decide +kernel

private def box23791_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram22_run0 0 0 1 2 (94010632572382) true).map Grid.toRows)
private def box23791_9_gram22_right : Option (Grid 12) := box23791_9_gram22_rightRows.map Grid.ofRows
private theorem box23791_9_gram22_right_eq : splitChild? row23791Orientation.signs box23791_9_gram22_run0 0 0 1 2 (94010632572382) true = box23791_9_gram22_right := by decide +kernel

private def box23791_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram22_left.bind (run row23791Orientation.signs 32 0x91a7a19771a49762743243714251923143215470762071a991a79186a1767395928398639753a182718263526152605275328132768142818261532150218470732071203210))).map Grid.toRows)
private def box23791_9_gram23_run0 : Option (Grid 12) := box23791_9_gram23_run0Rows.map Grid.ofRows
private theorem box23791_9_gram23_run0_eq : (box23791_9_gram22_left.bind (run row23791Orientation.signs 32 0x91a7a19771a49762743243714251923143215470762071a991a79186a1767395928398639753a182718263526152605275328132768142818261532150218470732071203210)) = box23791_9_gram23_run0 := by decide +kernel

private def box23791_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram23_run0.bind (run row23791Orientation.signs 3 0x91a7a19771a4))).map Grid.toRows)
private def box23791_9_gram23_run32 : Option (Grid 12) := box23791_9_gram23_run32Rows.map Grid.ofRows
private theorem box23791_9_gram23_run32_eq : (box23791_9_gram23_run0.bind (run row23791Orientation.signs 3 0x91a7a19771a4)) = box23791_9_gram23_run32 := by decide +kernel

private theorem box23791_9_gram23_run : box23791_9_gram22_left.bind (run row23791Orientation.signs 35 0x91a7a19771a49762743243714251923143215470762071a991a79186a1767395928398639753a182718263526152605275328132768142818261532150218470732071203210) = box23791_9_gram23_run32 :=
  run_from_eq row23791Orientation.signs 32 3 0x91a7a19771a49762743243714251923143215470762071a991a79186a1767395928398639753a182718263526152605275328132768142818261532150218470732071203210 box23791_9_gram23_run0_eq (box23791_9_gram23_run32_eq)

def box23791_9_gram23 : Tree 12 := .close 35 0x91a7a19771a49762743243714251923143215470762071a991a79186a1767395928398639753a182718263526152605275328132768142818261532150218470732071203210
private theorem box23791_9_gram23_checked : box23791_9_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram23_run (by decide +kernel)

private def box23791_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram22_right.bind (run row23791Orientation.signs 20 0x317071a991a7a1979186a17673959863916397537182635261527532732153212130732071203210))).map Grid.toRows)
private def box23791_9_gram24_run0 : Option (Grid 12) := box23791_9_gram24_run0Rows.map Grid.ofRows
private theorem box23791_9_gram24_run0_eq : (box23791_9_gram22_right.bind (run row23791Orientation.signs 20 0x317071a991a7a1979186a17673959863916397537182635261527532732153212130732071203210)) = box23791_9_gram24_run0 := by decide +kernel

private theorem box23791_9_gram24_run : box23791_9_gram22_right.bind (run row23791Orientation.signs 20 0x317071a991a7a1979186a17673959863916397537182635261527532732153212130732071203210) = box23791_9_gram24_run0 :=
  box23791_9_gram24_run0_eq

def box23791_9_gram24 : Tree 12 := .close 20 0x317071a991a7a1979186a17673959863916397537182635261527532732153212130732071203210
private theorem box23791_9_gram24_checked : box23791_9_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram24_run (by decide +kernel)

def box23791_9_gram22 : Tree 12 := .split 7 0xa896a697a2979760768176207120 1 2 (94010632572382) box23791_9_gram23 box23791_9_gram24
private theorem box23791_9_gram22_checked : box23791_9_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram22_run box23791_9_gram22_left_eq box23791_9_gram22_right_eq box23791_9_gram23_checked box23791_9_gram24_checked

def box23791_9_gram20 : Tree 12 := .split 4 0xa8b7768187207120 0 7 (90451124815299) box23791_9_gram21 box23791_9_gram22
private theorem box23791_9_gram20_checked : box23791_9_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram20_run box23791_9_gram20_left_eq box23791_9_gram20_right_eq box23791_9_gram21_checked box23791_9_gram22_checked

private def box23791_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram19_right.bind (run row23791Orientation.signs 1 0x7480))).map Grid.toRows)
private def box23791_9_gram25_run0 : Option (Grid 12) := box23791_9_gram25_run0Rows.map Grid.ofRows
private theorem box23791_9_gram25_run0_eq : (box23791_9_gram19_right.bind (run row23791Orientation.signs 1 0x7480)) = box23791_9_gram25_run0 := by decide +kernel

private theorem box23791_9_gram25_run : box23791_9_gram19_right.bind (run row23791Orientation.signs 1 0x7480) = box23791_9_gram25_run0 :=
  box23791_9_gram25_run0_eq

private def box23791_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram25_run0 0 0 0 7 (111729498659348) false).map Grid.toRows)
private def box23791_9_gram25_left : Option (Grid 12) := box23791_9_gram25_leftRows.map Grid.ofRows
private theorem box23791_9_gram25_left_eq : splitChild? row23791Orientation.signs box23791_9_gram25_run0 0 0 0 7 (111729498659348) false = box23791_9_gram25_left := by decide +kernel

private def box23791_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram25_run0 0 0 0 7 (111729498659348) true).map Grid.toRows)
private def box23791_9_gram25_right : Option (Grid 12) := box23791_9_gram25_rightRows.map Grid.ofRows
private theorem box23791_9_gram25_right_eq : splitChild? row23791Orientation.signs box23791_9_gram25_run0 0 0 0 7 (111729498659348) true = box23791_9_gram25_right := by decide +kernel

private def box23791_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram25_left.bind (run row23791Orientation.signs 4 0x5470753274327320))).map Grid.toRows)
private def box23791_9_gram26_run0 : Option (Grid 12) := box23791_9_gram26_run0Rows.map Grid.ofRows
private theorem box23791_9_gram26_run0_eq : (box23791_9_gram25_left.bind (run row23791Orientation.signs 4 0x5470753274327320)) = box23791_9_gram26_run0 := by decide +kernel

private theorem box23791_9_gram26_run : box23791_9_gram25_left.bind (run row23791Orientation.signs 4 0x5470753274327320) = box23791_9_gram26_run0 :=
  box23791_9_gram26_run0_eq

private def box23791_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram26_run0 0 0 1 2 (94010632572382) false).map Grid.toRows)
private def box23791_9_gram26_left : Option (Grid 12) := box23791_9_gram26_leftRows.map Grid.ofRows
private theorem box23791_9_gram26_left_eq : splitChild? row23791Orientation.signs box23791_9_gram26_run0 0 0 1 2 (94010632572382) false = box23791_9_gram26_left := by decide +kernel

private def box23791_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram26_run0 0 0 1 2 (94010632572382) true).map Grid.toRows)
private def box23791_9_gram26_right : Option (Grid 12) := box23791_9_gram26_rightRows.map Grid.ofRows
private theorem box23791_9_gram26_right_eq : splitChild? row23791Orientation.signs box23791_9_gram26_run0 0 0 1 2 (94010632572382) true = box23791_9_gram26_right := by decide +kernel

private def box23791_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram26_left.bind (run row23791Orientation.signs 32 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a17654734273a69297629162813243718261923143217620a29791869283986397539162635261526052753281324281847174514251923173215321502171203210))).map Grid.toRows)
private def box23791_9_gram27_run0 : Option (Grid 12) := box23791_9_gram27_run0Rows.map Grid.ofRows
private theorem box23791_9_gram27_run0_eq : (box23791_9_gram26_left.bind (run row23791Orientation.signs 32 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a17654734273a69297629162813243718261923143217620a29791869283986397539162635261526052753281324281847174514251923173215321502171203210)) = box23791_9_gram27_run0 := by decide +kernel

private def box23791_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram27_run0.bind (run row23791Orientation.signs 15 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a176))).map Grid.toRows)
private def box23791_9_gram27_run32 : Option (Grid 12) := box23791_9_gram27_run32Rows.map Grid.ofRows
private theorem box23791_9_gram27_run32_eq : (box23791_9_gram27_run0.bind (run row23791Orientation.signs 15 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a176)) = box23791_9_gram27_run32 := by decide +kernel

private theorem box23791_9_gram27_run : box23791_9_gram26_left.bind (run row23791Orientation.signs 47 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a17654734273a69297629162813243718261923143217620a29791869283986397539162635261526052753281324281847174514251923173215321502171203210) = box23791_9_gram27_run32 :=
  run_from_eq row23791Orientation.signs 32 15 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a17654734273a69297629162813243718261923143217620a29791869283986397539162635261526052753281324281847174514251923173215321502171203210 box23791_9_gram27_run0_eq (box23791_9_gram27_run32_eq)

def box23791_9_gram27 : Tree 12 := .close 47 0x73a5a395a375a573a3729562a532a391a541a241923191a7a1979186a17654734273a69297629162813243718261923143217620a29791869283986397539162635261526052753281324281847174514251923173215321502171203210
private theorem box23791_9_gram27_checked : box23791_9_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram27_run (by decide +kernel)

private def box23791_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram26_right.bind (run row23791Orientation.signs 32 0x91a7a187918697a471a4a893a19398639453976295626352a3428132547143718761826174514251923173215321432154909160213076207120321094a7a2979586918692839083986397536352615260528532753281328032428184718261745142517321532180215021213071203210))).map Grid.toRows)
private def box23791_9_gram28_run0 : Option (Grid 12) := box23791_9_gram28_run0Rows.map Grid.ofRows
private theorem box23791_9_gram28_run0_eq : (box23791_9_gram26_right.bind (run row23791Orientation.signs 32 0x91a7a187918697a471a4a893a19398639453976295626352a3428132547143718761826174514251923173215321432154909160213076207120321094a7a2979586918692839083986397536352615260528532753281328032428184718261745142517321532180215021213071203210)) = box23791_9_gram28_run0 := by decide +kernel

private def box23791_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram28_run0.bind (run row23791Orientation.signs 25 0x91a7a187918697a471a4a893a19398639453976295626352a342813254714371876182617451425192317321532143215490))).map Grid.toRows)
private def box23791_9_gram28_run32 : Option (Grid 12) := box23791_9_gram28_run32Rows.map Grid.ofRows
private theorem box23791_9_gram28_run32_eq : (box23791_9_gram28_run0.bind (run row23791Orientation.signs 25 0x91a7a187918697a471a4a893a19398639453976295626352a342813254714371876182617451425192317321532143215490)) = box23791_9_gram28_run32 := by decide +kernel

private theorem box23791_9_gram28_run : box23791_9_gram26_right.bind (run row23791Orientation.signs 57 0x91a7a187918697a471a4a893a19398639453976295626352a3428132547143718761826174514251923173215321432154909160213076207120321094a7a2979586918692839083986397536352615260528532753281328032428184718261745142517321532180215021213071203210) = box23791_9_gram28_run32 :=
  run_from_eq row23791Orientation.signs 32 25 0x91a7a187918697a471a4a893a19398639453976295626352a3428132547143718761826174514251923173215321432154909160213076207120321094a7a2979586918692839083986397536352615260528532753281328032428184718261745142517321532180215021213071203210 box23791_9_gram28_run0_eq (box23791_9_gram28_run32_eq)

def box23791_9_gram28 : Tree 12 := .close 57 0x91a7a187918697a471a4a893a19398639453976295626352a3428132547143718761826174514251923173215321432154909160213076207120321094a7a2979586918692839083986397536352615260528532753281328032428184718261745142517321532180215021213071203210
private theorem box23791_9_gram28_checked : box23791_9_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram28_run (by decide +kernel)

def box23791_9_gram26 : Tree 12 := .split 4 0x5470753274327320 1 2 (94010632572382) box23791_9_gram27 box23791_9_gram28
private theorem box23791_9_gram26_checked : box23791_9_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram26_run box23791_9_gram26_left_eq box23791_9_gram26_right_eq box23791_9_gram27_checked box23791_9_gram28_checked

private def box23791_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram25_right.bind (run row23791Orientation.signs 7 0xb287873275327432732173207120))).map Grid.toRows)
private def box23791_9_gram29_run0 : Option (Grid 12) := box23791_9_gram29_run0Rows.map Grid.ofRows
private theorem box23791_9_gram29_run0_eq : (box23791_9_gram25_right.bind (run row23791Orientation.signs 7 0xb287873275327432732173207120)) = box23791_9_gram29_run0 := by decide +kernel

private theorem box23791_9_gram29_run : box23791_9_gram25_right.bind (run row23791Orientation.signs 7 0xb287873275327432732173207120) = box23791_9_gram29_run0 :=
  box23791_9_gram29_run0_eq

private def box23791_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram29_run0 0 0 1 2 (94010632572382) false).map Grid.toRows)
private def box23791_9_gram29_left : Option (Grid 12) := box23791_9_gram29_leftRows.map Grid.ofRows
private theorem box23791_9_gram29_left_eq : splitChild? row23791Orientation.signs box23791_9_gram29_run0 0 0 1 2 (94010632572382) false = box23791_9_gram29_left := by decide +kernel

private def box23791_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_9_gram29_run0 0 0 1 2 (94010632572382) true).map Grid.toRows)
private def box23791_9_gram29_right : Option (Grid 12) := box23791_9_gram29_rightRows.map Grid.ofRows
private theorem box23791_9_gram29_right_eq : splitChild? row23791Orientation.signs box23791_9_gram29_run0 0 0 1 2 (94010632572382) true = box23791_9_gram29_right := by decide +kernel

private def box23791_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram29_left.bind (run row23791Orientation.signs 32 0x71b4b18484b2b1828432437182614261425143216490549042b894a79083b2739753b382956281328471826180617451923191869283b2739863b382635261526052873275328132648154818471826173215321502171203210))).map Grid.toRows)
private def box23791_9_gram30_run0 : Option (Grid 12) := box23791_9_gram30_run0Rows.map Grid.ofRows
private theorem box23791_9_gram30_run0_eq : (box23791_9_gram29_left.bind (run row23791Orientation.signs 32 0x71b4b18484b2b1828432437182614261425143216490549042b894a79083b2739753b382956281328471826180617451923191869283b2739863b382635261526052873275328132648154818471826173215321502171203210)) = box23791_9_gram30_run0 := by decide +kernel

private def box23791_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram30_run0.bind (run row23791Orientation.signs 13 0x71b4b18484b2b1828432437182614261425143216490549042b8))).map Grid.toRows)
private def box23791_9_gram30_run32 : Option (Grid 12) := box23791_9_gram30_run32Rows.map Grid.ofRows
private theorem box23791_9_gram30_run32_eq : (box23791_9_gram30_run0.bind (run row23791Orientation.signs 13 0x71b4b18484b2b1828432437182614261425143216490549042b8)) = box23791_9_gram30_run32 := by decide +kernel

private theorem box23791_9_gram30_run : box23791_9_gram29_left.bind (run row23791Orientation.signs 45 0x71b4b18484b2b1828432437182614261425143216490549042b894a79083b2739753b382956281328471826180617451923191869283b2739863b382635261526052873275328132648154818471826173215321502171203210) = box23791_9_gram30_run32 :=
  run_from_eq row23791Orientation.signs 32 13 0x71b4b18484b2b1828432437182614261425143216490549042b894a79083b2739753b382956281328471826180617451923191869283b2739863b382635261526052873275328132648154818471826173215321502171203210 box23791_9_gram30_run0_eq (box23791_9_gram30_run32_eq)

def box23791_9_gram30 : Tree 12 := .close 45 0x71b4b18484b2b1828432437182614261425143216490549042b894a79083b2739753b382956281328471826180617451923191869283b2739863b382635261526052873275328132648154818471826173215321502171203210
private theorem box23791_9_gram30_checked : box23791_9_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box23791_9_gram30_run (by decide +kernel)

private def box23791_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram29_right.bind (run row23791Orientation.signs 32 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321649054909160213076207120321094a7a29795869186928390839863975363526152605285327532803264814281847174517321532180215021213071203210))).map Grid.toRows)
private def box23791_9_gram31_run0 : Option (Grid 12) := box23791_9_gram31_run0Rows.map Grid.ofRows
private theorem box23791_9_gram31_run0_eq : (box23791_9_gram29_right.bind (run row23791Orientation.signs 32 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321649054909160213076207120321094a7a29795869186928390839863975363526152605285327532803264814281847174517321532180215021213071203210)) = box23791_9_gram31_run0 := by decide +kernel

private def box23791_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_9_gram31_run0.bind (run row23791Orientation.signs 28 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321))).map Grid.toRows)
private def box23791_9_gram31_run32 : Option (Grid 12) := box23791_9_gram31_run32Rows.map Grid.ofRows
private theorem box23791_9_gram31_run32_eq : (box23791_9_gram31_run0.bind (run row23791Orientation.signs 28 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321)) = box23791_9_gram31_run32 := by decide +kernel

private theorem box23791_9_gram31_run : box23791_9_gram29_right.bind (run row23791Orientation.signs 60 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321649054909160213076207120321094a7a29795869186928390839863975363526152605285327532803264814281847174517321532180215021213071203210) = box23791_9_gram31_run32 :=
  run_from_eq row23791Orientation.signs 32 28 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321649054909160213076207120321094a7a29795869186928390839863975363526152605285327532803264814281847174517321532180215021213071203210 box23791_9_gram31_run0_eq (box23791_9_gram31_run32_eq)

def box23791_9_gram31 : Tree 12 := .close 60 0x7541712074a971a994a791a79186a17697a4a693986397539453956263526152a34275327432547143714261745142519231732153214321649054909160213076207120321094a7a29795869186928390839863975363526152605285327532803264814281847174517321532180215021213071203210
private theorem box23791_9_gram31_checked : box23791_9_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box23791_9_gram31_run (by decide +kernel)

def box23791_9_gram29 : Tree 12 := .split 7 0xb287873275327432732173207120 1 2 (94010632572382) box23791_9_gram30 box23791_9_gram31
private theorem box23791_9_gram29_checked : box23791_9_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram29_run box23791_9_gram29_left_eq box23791_9_gram29_right_eq box23791_9_gram30_checked box23791_9_gram31_checked

def box23791_9_gram25 : Tree 12 := .split 1 0x7480 0 7 (111729498659348) box23791_9_gram26 box23791_9_gram29
private theorem box23791_9_gram25_checked : box23791_9_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram25_run box23791_9_gram25_left_eq box23791_9_gram25_right_eq box23791_9_gram26_checked box23791_9_gram29_checked

def box23791_9_gram19 : Tree 12 := .split 34 0x8432548143818261806142518720918692839863718263528532813280325481428185618261806191603210605285328132826150212130321061522130321021303210 0 7 (101090311737324) box23791_9_gram20 box23791_9_gram25
private theorem box23791_9_gram19_checked : box23791_9_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram19_run box23791_9_gram19_left_eq box23791_9_gram19_right_eq box23791_9_gram20_checked box23791_9_gram25_checked

def box23791_9_gram5 : Tree 12 := .split 0 0x0 1 2 (84572268921192) box23791_9_gram6 box23791_9_gram19
private theorem box23791_9_gram5_checked : box23791_9_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_9_gram5_run box23791_9_gram5_left_eq box23791_9_gram5_right_eq box23791_9_gram6_checked box23791_9_gram19_checked

def box23791_9_gram1 : Tree 12 := .split 6 0x321061522130321021602130 0 7 (79811937893275) box23791_9_gram2 box23791_9_gram5
theorem box23791_9_gram1_checked : box23791_9_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_9_gram1_run box23791_9_gram1_left_eq box23791_9_gram1_right_eq box23791_9_gram2_checked box23791_9_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
