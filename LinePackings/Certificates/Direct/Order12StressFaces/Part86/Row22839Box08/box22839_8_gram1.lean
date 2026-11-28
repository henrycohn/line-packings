module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box08.Bounds

/-! # Gram checks for row 22839 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram0_left.bind (run row22839Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153954121303210))).map Grid.toRows)
private def box22839_8_gram1_run0 : Option (Grid 12) := box22839_8_gram1_run0Rows.map Grid.ofRows
private theorem box22839_8_gram1_run0_eq : (box22839_8_gram0_left.bind (run row22839Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153954121303210)) = box22839_8_gram1_run0 := by decide +kernel

private theorem box22839_8_gram1_run : box22839_8_gram0_left.bind (run row22839Orientation.signs 16 0x5021213032102153213032102153213032102153213032102153954121303210) = box22839_8_gram1_run0 :=
  box22839_8_gram1_run0_eq

private def box22839_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram1_run0 0 0 4 5 (71693881273668) false).map Grid.toRows)
private def box22839_8_gram1_left : Option (Grid 12) := box22839_8_gram1_leftRows.map Grid.ofRows
private theorem box22839_8_gram1_left_eq : splitChild? row22839Orientation.signs box22839_8_gram1_run0 0 0 4 5 (71693881273668) false = box22839_8_gram1_left := by decide +kernel

private def box22839_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram1_run0 0 0 4 5 (71693881273668) true).map Grid.toRows)
private def box22839_8_gram1_right : Option (Grid 12) := box22839_8_gram1_rightRows.map Grid.ofRows
private theorem box22839_8_gram1_right_eq : splitChild? row22839Orientation.signs box22839_8_gram1_run0 0 0 4 5 (71693881273668) true = box22839_8_gram1_right := by decide +kernel

private def box22839_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_8_gram2_run0 : Option (Grid 12) := box22839_8_gram2_run0Rows.map Grid.ofRows
private theorem box22839_8_gram2_run0_eq : (box22839_8_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_8_gram2_run0 := by decide +kernel

private theorem box22839_8_gram2_run : box22839_8_gram1_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_8_gram2_run0 :=
  box22839_8_gram2_run0_eq

private def box22839_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram2_run0 0 0 0 5 (167317906664884) false).map Grid.toRows)
private def box22839_8_gram2_left : Option (Grid 12) := box22839_8_gram2_leftRows.map Grid.ofRows
private theorem box22839_8_gram2_left_eq : splitChild? row22839Orientation.signs box22839_8_gram2_run0 0 0 0 5 (167317906664884) false = box22839_8_gram2_left := by decide +kernel

private def box22839_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram2_run0 0 0 0 5 (167317906664884) true).map Grid.toRows)
private def box22839_8_gram2_right : Option (Grid 12) := box22839_8_gram2_rightRows.map Grid.ofRows
private theorem box22839_8_gram2_right_eq : splitChild? row22839Orientation.signs box22839_8_gram2_run0 0 0 0 5 (167317906664884) true = box22839_8_gram2_right := by decide +kernel

private def box22839_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram2_left.bind (run row22839Orientation.signs 3 0x406540516540))).map Grid.toRows)
private def box22839_8_gram3_run0 : Option (Grid 12) := box22839_8_gram3_run0Rows.map Grid.ofRows
private theorem box22839_8_gram3_run0_eq : (box22839_8_gram2_left.bind (run row22839Orientation.signs 3 0x406540516540)) = box22839_8_gram3_run0 := by decide +kernel

private theorem box22839_8_gram3_run : box22839_8_gram2_left.bind (run row22839Orientation.signs 3 0x406540516540) = box22839_8_gram3_run0 :=
  box22839_8_gram3_run0_eq

def box22839_8_gram3 : Tree 12 := .close 3 0x406540516540
private theorem box22839_8_gram3_checked : box22839_8_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram3_run (by decide +kernel)

private theorem box22839_8_gram4_run : box22839_8_gram2_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram2_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram2_right

private def box22839_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram2_right 0 0 4 5 (49124060435795) false).map Grid.toRows)
private def box22839_8_gram4_left : Option (Grid 12) := box22839_8_gram4_leftRows.map Grid.ofRows
private theorem box22839_8_gram4_left_eq : splitChild? row22839Orientation.signs box22839_8_gram2_right 0 0 4 5 (49124060435795) false = box22839_8_gram4_left := by decide +kernel

private def box22839_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram2_right 0 0 4 5 (49124060435795) true).map Grid.toRows)
private def box22839_8_gram4_right : Option (Grid 12) := box22839_8_gram4_rightRows.map Grid.ofRows
private theorem box22839_8_gram4_right_eq : splitChild? row22839Orientation.signs box22839_8_gram2_right 0 0 4 5 (49124060435795) true = box22839_8_gram4_right := by decide +kernel

private def box22839_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_8_gram5_run0 : Option (Grid 12) := box22839_8_gram5_run0Rows.map Grid.ofRows
private theorem box22839_8_gram5_run0_eq : (box22839_8_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_8_gram5_run0 := by decide +kernel

private theorem box22839_8_gram5_run : box22839_8_gram4_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_8_gram5_run0 :=
  box22839_8_gram5_run0_eq

def box22839_8_gram5 : Tree 12 := .close 2 0xa7434351
private theorem box22839_8_gram5_checked : box22839_8_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram5_run (by decide +kernel)

private def box22839_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram4_right.bind (run row22839Orientation.signs 3 0xa57475327354))).map Grid.toRows)
private def box22839_8_gram6_run0 : Option (Grid 12) := box22839_8_gram6_run0Rows.map Grid.ofRows
private theorem box22839_8_gram6_run0_eq : (box22839_8_gram4_right.bind (run row22839Orientation.signs 3 0xa57475327354)) = box22839_8_gram6_run0 := by decide +kernel

private theorem box22839_8_gram6_run : box22839_8_gram4_right.bind (run row22839Orientation.signs 3 0xa57475327354) = box22839_8_gram6_run0 :=
  box22839_8_gram6_run0_eq

private def box22839_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram6_run0 0 0 0 5 (187215356482896) false).map Grid.toRows)
private def box22839_8_gram6_left : Option (Grid 12) := box22839_8_gram6_leftRows.map Grid.ofRows
private theorem box22839_8_gram6_left_eq : splitChild? row22839Orientation.signs box22839_8_gram6_run0 0 0 0 5 (187215356482896) false = box22839_8_gram6_left := by decide +kernel

private def box22839_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram6_run0 0 0 0 5 (187215356482896) true).map Grid.toRows)
private def box22839_8_gram6_right : Option (Grid 12) := box22839_8_gram6_rightRows.map Grid.ofRows
private theorem box22839_8_gram6_right_eq : splitChild? row22839Orientation.signs box22839_8_gram6_run0 0 0 0 5 (187215356482896) true = box22839_8_gram6_right := by decide +kernel

private def box22839_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram6_left.bind (run row22839Orientation.signs 10 0x54bab465a5747532649073546052435165405310))).map Grid.toRows)
private def box22839_8_gram7_run0 : Option (Grid 12) := box22839_8_gram7_run0Rows.map Grid.ofRows
private theorem box22839_8_gram7_run0_eq : (box22839_8_gram6_left.bind (run row22839Orientation.signs 10 0x54bab465a5747532649073546052435165405310)) = box22839_8_gram7_run0 := by decide +kernel

private theorem box22839_8_gram7_run : box22839_8_gram6_left.bind (run row22839Orientation.signs 10 0x54bab465a5747532649073546052435165405310) = box22839_8_gram7_run0 :=
  box22839_8_gram7_run0_eq

def box22839_8_gram7 : Tree 12 := .close 10 0x54bab465a5747532649073546052435165405310
private theorem box22839_8_gram7_checked : box22839_8_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram7_run (by decide +kernel)

private def box22839_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram6_right.bind (run row22839Orientation.signs 31 0x54bab460a574b054b06260527532a5b6a6b5b4a5b465b265a5747354a5b6a6b575324031a690649065403210a0542153a043605243514051215065405310))).map Grid.toRows)
private def box22839_8_gram8_run0 : Option (Grid 12) := box22839_8_gram8_run0Rows.map Grid.ofRows
private theorem box22839_8_gram8_run0_eq : (box22839_8_gram6_right.bind (run row22839Orientation.signs 31 0x54bab460a574b054b06260527532a5b6a6b5b4a5b465b265a5747354a5b6a6b575324031a690649065403210a0542153a043605243514051215065405310)) = box22839_8_gram8_run0 := by decide +kernel

private theorem box22839_8_gram8_run : box22839_8_gram6_right.bind (run row22839Orientation.signs 31 0x54bab460a574b054b06260527532a5b6a6b5b4a5b465b265a5747354a5b6a6b575324031a690649065403210a0542153a043605243514051215065405310) = box22839_8_gram8_run0 :=
  box22839_8_gram8_run0_eq

def box22839_8_gram8 : Tree 12 := .close 31 0x54bab460a574b054b06260527532a5b6a6b5b4a5b465b265a5747354a5b6a6b575324031a690649065403210a0542153a043605243514051215065405310
private theorem box22839_8_gram8_checked : box22839_8_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram8_run (by decide +kernel)

def box22839_8_gram6 : Tree 12 := .split 3 0xa57475327354 0 5 (187215356482896) box22839_8_gram7 box22839_8_gram8
private theorem box22839_8_gram6_checked : box22839_8_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram6_run box22839_8_gram6_left_eq box22839_8_gram6_right_eq box22839_8_gram7_checked box22839_8_gram8_checked

def box22839_8_gram4 : Tree 12 := .split 0 0x0 4 5 (49124060435795) box22839_8_gram5 box22839_8_gram6
private theorem box22839_8_gram4_checked : box22839_8_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram4_run box22839_8_gram4_left_eq box22839_8_gram4_right_eq box22839_8_gram5_checked box22839_8_gram6_checked

def box22839_8_gram2 : Tree 12 := .split 2 0xa7434351 0 5 (167317906664884) box22839_8_gram3 box22839_8_gram4
private theorem box22839_8_gram2_checked : box22839_8_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram2_run box22839_8_gram2_left_eq box22839_8_gram2_right_eq box22839_8_gram3_checked box22839_8_gram4_checked

private theorem box22839_8_gram9_run : box22839_8_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram1_right

private def box22839_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram1_right 0 0 0 5 (164432082183782) false).map Grid.toRows)
private def box22839_8_gram9_left : Option (Grid 12) := box22839_8_gram9_leftRows.map Grid.ofRows
private theorem box22839_8_gram9_left_eq : splitChild? row22839Orientation.signs box22839_8_gram1_right 0 0 0 5 (164432082183782) false = box22839_8_gram9_left := by decide +kernel

private def box22839_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram1_right 0 0 0 5 (164432082183782) true).map Grid.toRows)
private def box22839_8_gram9_right : Option (Grid 12) := box22839_8_gram9_rightRows.map Grid.ofRows
private theorem box22839_8_gram9_right_eq : splitChild? row22839Orientation.signs box22839_8_gram1_right 0 0 0 5 (164432082183782) true = box22839_8_gram9_right := by decide +kernel

private def box22839_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram9_left.bind (run row22839Orientation.signs 32 0x645065baa587a5b6a6b5a6748573a7436052764275325371735140518531423150216490426021506540213053203210a587738543752153a74360527532735143514051502164902150853021305320321060528051502121506540))).map Grid.toRows)
private def box22839_8_gram10_run0 : Option (Grid 12) := box22839_8_gram10_run0Rows.map Grid.ofRows
private theorem box22839_8_gram10_run0_eq : (box22839_8_gram9_left.bind (run row22839Orientation.signs 32 0x645065baa587a5b6a6b5a6748573a7436052764275325371735140518531423150216490426021506540213053203210a587738543752153a74360527532735143514051502164902150853021305320321060528051502121506540)) = box22839_8_gram10_run0 := by decide +kernel

private def box22839_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram10_run0.bind (run row22839Orientation.signs 14 0x645065baa587a5b6a6b5a6748573a743605276427532537173514051))).map Grid.toRows)
private def box22839_8_gram10_run32 : Option (Grid 12) := box22839_8_gram10_run32Rows.map Grid.ofRows
private theorem box22839_8_gram10_run32_eq : (box22839_8_gram10_run0.bind (run row22839Orientation.signs 14 0x645065baa587a5b6a6b5a6748573a743605276427532537173514051)) = box22839_8_gram10_run32 := by decide +kernel

private theorem box22839_8_gram10_run : box22839_8_gram9_left.bind (run row22839Orientation.signs 46 0x645065baa587a5b6a6b5a6748573a7436052764275325371735140518531423150216490426021506540213053203210a587738543752153a74360527532735143514051502164902150853021305320321060528051502121506540) = box22839_8_gram10_run32 :=
  run_from_eq row22839Orientation.signs 32 14 0x645065baa587a5b6a6b5a6748573a7436052764275325371735140518531423150216490426021506540213053203210a587738543752153a74360527532735143514051502164902150853021305320321060528051502121506540 box22839_8_gram10_run0_eq (box22839_8_gram10_run32_eq)

def box22839_8_gram10 : Tree 12 := .close 46 0x645065baa587a5b6a6b5a6748573a7436052764275325371735140518531423150216490426021506540213053203210a587738543752153a74360527532735143514051502164902150853021305320321060528051502121506540
private theorem box22839_8_gram10_checked : box22839_8_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram10_run (by decide +kernel)

private def box22839_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram9_right.bind (run row22839Orientation.signs 1 0x7532))).map Grid.toRows)
private def box22839_8_gram11_run0 : Option (Grid 12) := box22839_8_gram11_run0Rows.map Grid.ofRows
private theorem box22839_8_gram11_run0_eq : (box22839_8_gram9_right.bind (run row22839Orientation.signs 1 0x7532)) = box22839_8_gram11_run0 := by decide +kernel

private theorem box22839_8_gram11_run : box22839_8_gram9_right.bind (run row22839Orientation.signs 1 0x7532) = box22839_8_gram11_run0 :=
  box22839_8_gram11_run0_eq

private def box22839_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram11_run0 0 0 4 5 (94263702111541) false).map Grid.toRows)
private def box22839_8_gram11_left : Option (Grid 12) := box22839_8_gram11_leftRows.map Grid.ofRows
private theorem box22839_8_gram11_left_eq : splitChild? row22839Orientation.signs box22839_8_gram11_run0 0 0 4 5 (94263702111541) false = box22839_8_gram11_left := by decide +kernel

private def box22839_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram11_run0 0 0 4 5 (94263702111541) true).map Grid.toRows)
private def box22839_8_gram11_right : Option (Grid 12) := box22839_8_gram11_rightRows.map Grid.ofRows
private theorem box22839_8_gram11_right_eq : splitChild? row22839Orientation.signs box22839_8_gram11_run0 0 0 4 5 (94263702111541) true = box22839_8_gram11_right := by decide +kernel

private def box22839_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram11_left.bind (run row22839Orientation.signs 3 0xa587a7434351))).map Grid.toRows)
private def box22839_8_gram12_run0 : Option (Grid 12) := box22839_8_gram12_run0Rows.map Grid.ofRows
private theorem box22839_8_gram12_run0_eq : (box22839_8_gram11_left.bind (run row22839Orientation.signs 3 0xa587a7434351)) = box22839_8_gram12_run0 := by decide +kernel

private theorem box22839_8_gram12_run : box22839_8_gram11_left.bind (run row22839Orientation.signs 3 0xa587a7434351) = box22839_8_gram12_run0 :=
  box22839_8_gram12_run0_eq

private def box22839_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram12_run0 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22839_8_gram12_left : Option (Grid 12) := box22839_8_gram12_leftRows.map Grid.ofRows
private theorem box22839_8_gram12_left_eq : splitChild? row22839Orientation.signs box22839_8_gram12_run0 0 0 0 5 (185772444242345) false = box22839_8_gram12_left := by decide +kernel

private def box22839_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram12_run0 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22839_8_gram12_right : Option (Grid 12) := box22839_8_gram12_rightRows.map Grid.ofRows
private theorem box22839_8_gram12_right_eq : splitChild? row22839Orientation.signs box22839_8_gram12_run0 0 0 0 5 (185772444242345) true = box22839_8_gram12_right := by decide +kernel

private def box22839_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram12_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5a574a690b4606540b054a05460527532b46065403210b4a5a574a754b054b062605275326490654021303210b265a5746052753273514051215065405310))).map Grid.toRows)
private def box22839_8_gram13_run0 : Option (Grid 12) := box22839_8_gram13_run0Rows.map Grid.ofRows
private theorem box22839_8_gram13_run0_eq : (box22839_8_gram12_left.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5a574a690b4606540b054a05460527532b46065403210b4a5a574a754b054b062605275326490654021303210b265a5746052753273514051215065405310)) = box22839_8_gram13_run0 := by decide +kernel

private def box22839_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram13_run0.bind (run row22839Orientation.signs 2 0x54baa5b6))).map Grid.toRows)
private def box22839_8_gram13_run32 : Option (Grid 12) := box22839_8_gram13_run32Rows.map Grid.ofRows
private theorem box22839_8_gram13_run32_eq : (box22839_8_gram13_run0.bind (run row22839Orientation.signs 2 0x54baa5b6)) = box22839_8_gram13_run32 := by decide +kernel

private theorem box22839_8_gram13_run : box22839_8_gram12_left.bind (run row22839Orientation.signs 34 0x54baa5b6a6b5a574a690b4606540b054a05460527532b46065403210b4a5a574a754b054b062605275326490654021303210b265a5746052753273514051215065405310) = box22839_8_gram13_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x54baa5b6a6b5a574a690b4606540b054a05460527532b46065403210b4a5a574a754b054b062605275326490654021303210b265a5746052753273514051215065405310 box22839_8_gram13_run0_eq (box22839_8_gram13_run32_eq)

def box22839_8_gram13 : Tree 12 := .close 34 0x54baa5b6a6b5a574a690b4606540b054a05460527532b46065403210b4a5a574a754b054b062605275326490654021303210b265a5746052753273514051215065405310
private theorem box22839_8_gram13_checked : box22839_8_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram13_run (by decide +kernel)

private def box22839_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram12_right.bind (run row22839Orientation.signs 7 0xa574753232102153405121505310))).map Grid.toRows)
private def box22839_8_gram14_run0 : Option (Grid 12) := box22839_8_gram14_run0Rows.map Grid.ofRows
private theorem box22839_8_gram14_run0_eq : (box22839_8_gram12_right.bind (run row22839Orientation.signs 7 0xa574753232102153405121505310)) = box22839_8_gram14_run0 := by decide +kernel

private theorem box22839_8_gram14_run : box22839_8_gram12_right.bind (run row22839Orientation.signs 7 0xa574753232102153405121505310) = box22839_8_gram14_run0 :=
  box22839_8_gram14_run0_eq

private def box22839_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram14_run0 0 0 4 5 (82978791692604) false).map Grid.toRows)
private def box22839_8_gram14_left : Option (Grid 12) := box22839_8_gram14_leftRows.map Grid.ofRows
private theorem box22839_8_gram14_left_eq : splitChild? row22839Orientation.signs box22839_8_gram14_run0 0 0 4 5 (82978791692604) false = box22839_8_gram14_left := by decide +kernel

private def box22839_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram14_run0 0 0 4 5 (82978791692604) true).map Grid.toRows)
private def box22839_8_gram14_right : Option (Grid 12) := box22839_8_gram14_rightRows.map Grid.ofRows
private theorem box22839_8_gram14_right_eq : splitChild? row22839Orientation.signs box22839_8_gram14_run0 0 0 4 5 (82978791692604) true = box22839_8_gram14_right := by decide +kernel

private def box22839_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram14_left.bind (run row22839Orientation.signs 8 0x54bab460b054b062b4a5b265a5746540))).map Grid.toRows)
private def box22839_8_gram15_run0 : Option (Grid 12) := box22839_8_gram15_run0Rows.map Grid.ofRows
private theorem box22839_8_gram15_run0_eq : (box22839_8_gram14_left.bind (run row22839Orientation.signs 8 0x54bab460b054b062b4a5b265a5746540)) = box22839_8_gram15_run0 := by decide +kernel

private theorem box22839_8_gram15_run : box22839_8_gram14_left.bind (run row22839Orientation.signs 8 0x54bab460b054b062b4a5b265a5746540) = box22839_8_gram15_run0 :=
  box22839_8_gram15_run0_eq

def box22839_8_gram15 : Tree 12 := .close 8 0x54bab460b054b062b4a5b265a5746540
private theorem box22839_8_gram15_checked : box22839_8_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram15_run (by decide +kernel)

private def box22839_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram14_right.bind (run row22839Orientation.signs 16 0x54bab460b054b062b4a5a5b6a6406540a6b5b265a05464906540a574a7544051))).map Grid.toRows)
private def box22839_8_gram16_run0 : Option (Grid 12) := box22839_8_gram16_run0Rows.map Grid.ofRows
private theorem box22839_8_gram16_run0_eq : (box22839_8_gram14_right.bind (run row22839Orientation.signs 16 0x54bab460b054b062b4a5a5b6a6406540a6b5b265a05464906540a574a7544051)) = box22839_8_gram16_run0 := by decide +kernel

private theorem box22839_8_gram16_run : box22839_8_gram14_right.bind (run row22839Orientation.signs 16 0x54bab460b054b062b4a5a5b6a6406540a6b5b265a05464906540a574a7544051) = box22839_8_gram16_run0 :=
  box22839_8_gram16_run0_eq

def box22839_8_gram16 : Tree 12 := .close 16 0x54bab460b054b062b4a5a5b6a6406540a6b5b265a05464906540a574a7544051
private theorem box22839_8_gram16_checked : box22839_8_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram16_run (by decide +kernel)

def box22839_8_gram14 : Tree 12 := .split 7 0xa574753232102153405121505310 4 5 (82978791692604) box22839_8_gram15 box22839_8_gram16
private theorem box22839_8_gram14_checked : box22839_8_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram14_run box22839_8_gram14_left_eq box22839_8_gram14_right_eq box22839_8_gram15_checked box22839_8_gram16_checked

def box22839_8_gram12 : Tree 12 := .split 3 0xa587a7434351 0 5 (185772444242345) box22839_8_gram13 box22839_8_gram14
private theorem box22839_8_gram12_checked : box22839_8_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram12_run box22839_8_gram12_left_eq box22839_8_gram12_right_eq box22839_8_gram13_checked box22839_8_gram14_checked

private theorem box22839_8_gram17_run : box22839_8_gram11_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram11_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram11_right

private def box22839_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram11_right 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22839_8_gram17_left : Option (Grid 12) := box22839_8_gram17_leftRows.map Grid.ofRows
private theorem box22839_8_gram17_left_eq : splitChild? row22839Orientation.signs box22839_8_gram11_right 0 0 0 5 (185772444242345) false = box22839_8_gram17_left := by decide +kernel

private def box22839_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram11_right 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22839_8_gram17_right : Option (Grid 12) := box22839_8_gram17_rightRows.map Grid.ofRows
private theorem box22839_8_gram17_right_eq : splitChild? row22839Orientation.signs box22839_8_gram11_right 0 0 0 5 (185772444242345) true = box22839_8_gram17_right := by decide +kernel

private def box22839_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram17_left.bind (run row22839Orientation.signs 32 0xa78484bab895b960b054b460b0548571b4607154b054b460b05475326490b4603210b0546052b460654021303210b9a6b054b062a587b265753264909540654021303210a74360527351435140518531215065405310))).map Grid.toRows)
private def box22839_8_gram18_run0 : Option (Grid 12) := box22839_8_gram18_run0Rows.map Grid.ofRows
private theorem box22839_8_gram18_run0_eq : (box22839_8_gram17_left.bind (run row22839Orientation.signs 32 0xa78484bab895b960b054b460b0548571b4607154b054b460b05475326490b4603210b0546052b460654021303210b9a6b054b062a587b265753264909540654021303210a74360527351435140518531215065405310)) = box22839_8_gram18_run0 := by decide +kernel

private def box22839_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram18_run0.bind (run row22839Orientation.signs 11 0xa78484bab895b960b054b460b0548571b4607154b054))).map Grid.toRows)
private def box22839_8_gram18_run32 : Option (Grid 12) := box22839_8_gram18_run32Rows.map Grid.ofRows
private theorem box22839_8_gram18_run32_eq : (box22839_8_gram18_run0.bind (run row22839Orientation.signs 11 0xa78484bab895b960b054b460b0548571b4607154b054)) = box22839_8_gram18_run32 := by decide +kernel

private theorem box22839_8_gram18_run : box22839_8_gram17_left.bind (run row22839Orientation.signs 43 0xa78484bab895b960b054b460b0548571b4607154b054b460b05475326490b4603210b0546052b460654021303210b9a6b054b062a587b265753264909540654021303210a74360527351435140518531215065405310) = box22839_8_gram18_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0xa78484bab895b960b054b460b0548571b4607154b054b460b05475326490b4603210b0546052b460654021303210b9a6b054b062a587b265753264909540654021303210a74360527351435140518531215065405310 box22839_8_gram18_run0_eq (box22839_8_gram18_run32_eq)

private def box22839_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram18_run32 0 0 4 5 (105548612530478) false).map Grid.toRows)
private def box22839_8_gram18_left : Option (Grid 12) := box22839_8_gram18_leftRows.map Grid.ofRows
private theorem box22839_8_gram18_left_eq : splitChild? row22839Orientation.signs box22839_8_gram18_run32 0 0 4 5 (105548612530478) false = box22839_8_gram18_left := by decide +kernel

private def box22839_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram18_run32 0 0 4 5 (105548612530478) true).map Grid.toRows)
private def box22839_8_gram18_right : Option (Grid 12) := box22839_8_gram18_rightRows.map Grid.ofRows
private theorem box22839_8_gram18_right_eq : splitChild? row22839Orientation.signs box22839_8_gram18_run32 0 0 4 5 (105548612530478) true = box22839_8_gram18_right := by decide +kernel

private def box22839_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram18_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054))).map Grid.toRows)
private def box22839_8_gram19_run0 : Option (Grid 12) := box22839_8_gram19_run0Rows.map Grid.ofRows
private theorem box22839_8_gram19_run0_eq : (box22839_8_gram18_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054)) = box22839_8_gram19_run0 := by decide +kernel

private theorem box22839_8_gram19_run : box22839_8_gram18_left.bind (run row22839Orientation.signs 4 0x54baa574b460b054) = box22839_8_gram19_run0 :=
  box22839_8_gram19_run0_eq

def box22839_8_gram19 : Tree 12 := .close 4 0x54baa574b460b054
private theorem box22839_8_gram19_checked : box22839_8_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram19_run (by decide +kernel)

private def box22839_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram18_right.bind (run row22839Orientation.signs 23 0x8574854184ba54baa5b6b8a4b8548541b460a64084baa6b5b854b054a054b46084bab8958475a574b05440519540))).map Grid.toRows)
private def box22839_8_gram20_run0 : Option (Grid 12) := box22839_8_gram20_run0Rows.map Grid.ofRows
private theorem box22839_8_gram20_run0_eq : (box22839_8_gram18_right.bind (run row22839Orientation.signs 23 0x8574854184ba54baa5b6b8a4b8548541b460a64084baa6b5b854b054a054b46084bab8958475a574b05440519540)) = box22839_8_gram20_run0 := by decide +kernel

private theorem box22839_8_gram20_run : box22839_8_gram18_right.bind (run row22839Orientation.signs 23 0x8574854184ba54baa5b6b8a4b8548541b460a64084baa6b5b854b054a054b46084bab8958475a574b05440519540) = box22839_8_gram20_run0 :=
  box22839_8_gram20_run0_eq

def box22839_8_gram20 : Tree 12 := .close 23 0x8574854184ba54baa5b6b8a4b8548541b460a64084baa6b5b854b054a054b46084bab8958475a574b05440519540
private theorem box22839_8_gram20_checked : box22839_8_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram20_run (by decide +kernel)

def box22839_8_gram18 : Tree 12 := .split 43 0xa78484bab895b960b054b460b0548571b4607154b054b460b05475326490b4603210b0546052b460654021303210b9a6b054b062a587b265753264909540654021303210a74360527351435140518531215065405310 4 5 (105548612530478) box22839_8_gram19 box22839_8_gram20
private theorem box22839_8_gram18_checked : box22839_8_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram18_run box22839_8_gram18_left_eq box22839_8_gram18_right_eq box22839_8_gram19_checked box22839_8_gram20_checked

private theorem box22839_8_gram21_run : box22839_8_gram17_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram17_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram17_right

private def box22839_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram17_right 0 0 4 5 (105548612530478) false).map Grid.toRows)
private def box22839_8_gram21_left : Option (Grid 12) := box22839_8_gram21_leftRows.map Grid.ofRows
private theorem box22839_8_gram21_left_eq : splitChild? row22839Orientation.signs box22839_8_gram17_right 0 0 4 5 (105548612530478) false = box22839_8_gram21_left := by decide +kernel

private def box22839_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram17_right 0 0 4 5 (105548612530478) true).map Grid.toRows)
private def box22839_8_gram21_right : Option (Grid 12) := box22839_8_gram21_rightRows.map Grid.ofRows
private theorem box22839_8_gram21_right_eq : splitChild? row22839Orientation.signs box22839_8_gram17_right 0 0 4 5 (105548612530478) true = box22839_8_gram21_right := by decide +kernel

private def box22839_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram21_left.bind (run row22839Orientation.signs 3 0xa74343514051))).map Grid.toRows)
private def box22839_8_gram22_run0 : Option (Grid 12) := box22839_8_gram22_run0Rows.map Grid.ofRows
private theorem box22839_8_gram22_run0_eq : (box22839_8_gram21_left.bind (run row22839Orientation.signs 3 0xa74343514051)) = box22839_8_gram22_run0 := by decide +kernel

private theorem box22839_8_gram22_run : box22839_8_gram21_left.bind (run row22839Orientation.signs 3 0xa74343514051) = box22839_8_gram22_run0 :=
  box22839_8_gram22_run0_eq

private def box22839_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram22_run0 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22839_8_gram22_left : Option (Grid 12) := box22839_8_gram22_leftRows.map Grid.ofRows
private theorem box22839_8_gram22_left_eq : splitChild? row22839Orientation.signs box22839_8_gram22_run0 0 0 0 5 (196442625271626) false = box22839_8_gram22_left := by decide +kernel

private def box22839_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram22_run0 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22839_8_gram22_right : Option (Grid 12) := box22839_8_gram22_rightRows.map Grid.ofRows
private theorem box22839_8_gram22_right_eq : splitChild? row22839Orientation.signs box22839_8_gram22_run0 0 0 0 5 (196442625271626) true = box22839_8_gram22_right := by decide +kernel

private def box22839_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram22_left.bind (run row22839Orientation.signs 20 0x54baa574b460b054b062753264903210a587b265a573a74360527532735143514051215065405310))).map Grid.toRows)
private def box22839_8_gram23_run0 : Option (Grid 12) := box22839_8_gram23_run0Rows.map Grid.ofRows
private theorem box22839_8_gram23_run0_eq : (box22839_8_gram22_left.bind (run row22839Orientation.signs 20 0x54baa574b460b054b062753264903210a587b265a573a74360527532735143514051215065405310)) = box22839_8_gram23_run0 := by decide +kernel

private theorem box22839_8_gram23_run : box22839_8_gram22_left.bind (run row22839Orientation.signs 20 0x54baa574b460b054b062753264903210a587b265a573a74360527532735143514051215065405310) = box22839_8_gram23_run0 :=
  box22839_8_gram23_run0_eq

def box22839_8_gram23 : Tree 12 := .close 20 0x54baa574b460b054b062753264903210a587b265a573a74360527532735143514051215065405310
private theorem box22839_8_gram23_checked : box22839_8_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram23_run (by decide +kernel)

private def box22839_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram22_right.bind (run row22839Orientation.signs 21 0xa532753264903210a274a354425321536052654032102153a24360524351405142503250215065405310))).map Grid.toRows)
private def box22839_8_gram24_run0 : Option (Grid 12) := box22839_8_gram24_run0Rows.map Grid.ofRows
private theorem box22839_8_gram24_run0_eq : (box22839_8_gram22_right.bind (run row22839Orientation.signs 21 0xa532753264903210a274a354425321536052654032102153a24360524351405142503250215065405310)) = box22839_8_gram24_run0 := by decide +kernel

private theorem box22839_8_gram24_run : box22839_8_gram22_right.bind (run row22839Orientation.signs 21 0xa532753264903210a274a354425321536052654032102153a24360524351405142503250215065405310) = box22839_8_gram24_run0 :=
  box22839_8_gram24_run0_eq

private def box22839_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram24_run0 0 0 4 5 (99906157321009) false).map Grid.toRows)
private def box22839_8_gram24_left : Option (Grid 12) := box22839_8_gram24_leftRows.map Grid.ofRows
private theorem box22839_8_gram24_left_eq : splitChild? row22839Orientation.signs box22839_8_gram24_run0 0 0 4 5 (99906157321009) false = box22839_8_gram24_left := by decide +kernel

private def box22839_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram24_run0 0 0 4 5 (99906157321009) true).map Grid.toRows)
private def box22839_8_gram24_right : Option (Grid 12) := box22839_8_gram24_rightRows.map Grid.ofRows
private theorem box22839_8_gram24_right_eq : splitChild? row22839Orientation.signs box22839_8_gram24_run0 0 0 4 5 (99906157321009) true = box22839_8_gram24_right := by decide +kernel

private def box22839_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram24_left.bind (run row22839Orientation.signs 26 0x6054649363526052645065baa5b6a6b5a674a574a754764264906540a5b6a6b5a674a5744253a743605276424351405142506540))).map Grid.toRows)
private def box22839_8_gram25_run0 : Option (Grid 12) := box22839_8_gram25_run0Rows.map Grid.ofRows
private theorem box22839_8_gram25_run0_eq : (box22839_8_gram24_left.bind (run row22839Orientation.signs 26 0x6054649363526052645065baa5b6a6b5a674a574a754764264906540a5b6a6b5a674a5744253a743605276424351405142506540)) = box22839_8_gram25_run0 := by decide +kernel

private theorem box22839_8_gram25_run : box22839_8_gram24_left.bind (run row22839Orientation.signs 26 0x6054649363526052645065baa5b6a6b5a674a574a754764264906540a5b6a6b5a674a5744253a743605276424351405142506540) = box22839_8_gram25_run0 :=
  box22839_8_gram25_run0_eq

def box22839_8_gram25 : Tree 12 := .close 26 0x6054649363526052645065baa5b6a6b5a674a574a754764264906540a5b6a6b5a674a5744253a743605276424351405142506540
private theorem box22839_8_gram25_checked : box22839_8_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram25_run (by decide +kernel)

private def box22839_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram24_right.bind (run row22839Orientation.signs 32 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052a6406540a5b6a6b5a674a054605276426540a5b6a6b5a674a574a53264906540a274a354a743a24360527642a5326540a274a354735442536052435140516540))).map Grid.toRows)
private def box22839_8_gram26_run0 : Option (Grid 12) := box22839_8_gram26_run0Rows.map Grid.ofRows
private theorem box22839_8_gram26_run0_eq : (box22839_8_gram24_right.bind (run row22839Orientation.signs 32 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052a6406540a5b6a6b5a674a054605276426540a5b6a6b5a674a574a53264906540a274a354a743a24360527642a5326540a274a354735442536052435140516540)) = box22839_8_gram26_run0 := by decide +kernel

private def box22839_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram26_run0.bind (run row22839Orientation.signs 16 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052))).map Grid.toRows)
private def box22839_8_gram26_run32 : Option (Grid 12) := box22839_8_gram26_run32Rows.map Grid.ofRows
private theorem box22839_8_gram26_run32_eq : (box22839_8_gram26_run0.bind (run row22839Orientation.signs 16 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052)) = box22839_8_gram26_run32 := by decide +kernel

private theorem box22839_8_gram26_run : box22839_8_gram24_right.bind (run row22839Orientation.signs 48 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052a6406540a5b6a6b5a674a054605276426540a5b6a6b5a674a574a53264906540a274a354a743a24360527642a5326540a274a354735442536052435140516540) = box22839_8_gram26_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052a6406540a5b6a6b5a674a054605276426540a5b6a6b5a674a574a53264906540a274a354a743a24360527642a5326540a274a354735442536052435140516540 box22839_8_gram26_run0_eq (box22839_8_gram26_run32_eq)

def box22839_8_gram26 : Tree 12 := .close 48 0x6490645065baa5b6a6b5a674a574a754605276426490654065baa5b6a6b56052a6406540a5b6a6b5a674a054605276426540a5b6a6b5a674a574a53264906540a274a354a743a24360527642a5326540a274a354735442536052435140516540
private theorem box22839_8_gram26_checked : box22839_8_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram26_run (by decide +kernel)

def box22839_8_gram24 : Tree 12 := .split 21 0xa532753264903210a274a354425321536052654032102153a24360524351405142503250215065405310 4 5 (99906157321009) box22839_8_gram25 box22839_8_gram26
private theorem box22839_8_gram24_checked : box22839_8_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram24_run box22839_8_gram24_left_eq box22839_8_gram24_right_eq box22839_8_gram25_checked box22839_8_gram26_checked

def box22839_8_gram22 : Tree 12 := .split 3 0xa74343514051 0 5 (196442625271626) box22839_8_gram23 box22839_8_gram24
private theorem box22839_8_gram22_checked : box22839_8_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram22_run box22839_8_gram22_left_eq box22839_8_gram22_right_eq box22839_8_gram23_checked box22839_8_gram24_checked

private theorem box22839_8_gram27_run : box22839_8_gram21_right.bind (run row22839Orientation.signs 0 0x0) = box22839_8_gram21_right :=
  run_from_zero row22839Orientation.signs 0 box22839_8_gram21_right

private def box22839_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram21_right 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22839_8_gram27_left : Option (Grid 12) := box22839_8_gram27_leftRows.map Grid.ofRows
private theorem box22839_8_gram27_left_eq : splitChild? row22839Orientation.signs box22839_8_gram21_right 0 0 0 5 (196442625271626) false = box22839_8_gram27_left := by decide +kernel

private def box22839_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram21_right 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22839_8_gram27_right : Option (Grid 12) := box22839_8_gram27_rightRows.map Grid.ofRows
private theorem box22839_8_gram27_right_eq : splitChild? row22839Orientation.signs box22839_8_gram21_right 0 0 0 5 (196442625271626) true = box22839_8_gram27_right := by decide +kernel

private def box22839_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram27_left.bind (run row22839Orientation.signs 32 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054b960b460b9a6b054b0626490b460b2659853b062605280328571827165408475b265649095406540715442536052753273514351405185313250215065405310))).map Grid.toRows)
private def box22839_8_gram28_run0 : Option (Grid 12) := box22839_8_gram28_run0Rows.map Grid.ofRows
private theorem box22839_8_gram28_run0_eq : (box22839_8_gram27_left.bind (run row22839Orientation.signs 32 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054b960b460b9a6b054b0626490b460b2659853b062605280328571827165408475b265649095406540715442536052753273514351405185313250215065405310)) = box22839_8_gram28_run0 := by decide +kernel

private def box22839_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram28_run0.bind (run row22839Orientation.signs 16 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054))).map Grid.toRows)
private def box22839_8_gram28_run32 : Option (Grid 12) := box22839_8_gram28_run32Rows.map Grid.ofRows
private theorem box22839_8_gram28_run32_eq : (box22839_8_gram28_run0.bind (run row22839Orientation.signs 16 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054)) = box22839_8_gram28_run32 := by decide +kernel

private theorem box22839_8_gram28_run : box22839_8_gram27_left.bind (run row22839Orientation.signs 48 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054b960b460b9a6b054b0626490b460b2659853b062605280328571827165408475b265649095406540715442536052753273514351405185313250215065405310) = box22839_8_gram28_run32 :=
  run_from_eq row22839Orientation.signs 32 16 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054b960b460b9a6b054b0626490b460b2659853b062605280328571827165408475b265649095406540715442536052753273514351405185313250215065405310 box22839_8_gram28_run0_eq (box22839_8_gram28_run32_eq)

def box22839_8_gram28 : Tree 12 := .close 48 0x82434351824084ba54baa5878475b8a4a7848574b8548541b46084bab895b054b960b460b9a6b054b0626490b460b2659853b062605280328571827165408475b265649095406540715442536052753273514351405185313250215065405310
private theorem box22839_8_gram28_checked : box22839_8_gram28.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram28_run (by decide +kernel)

private def box22839_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram27_right.bind (run row22839Orientation.signs 3 0x325021505310))).map Grid.toRows)
private def box22839_8_gram29_run0 : Option (Grid 12) := box22839_8_gram29_run0Rows.map Grid.ofRows
private theorem box22839_8_gram29_run0_eq : (box22839_8_gram27_right.bind (run row22839Orientation.signs 3 0x325021505310)) = box22839_8_gram29_run0 := by decide +kernel

private theorem box22839_8_gram29_run : box22839_8_gram27_right.bind (run row22839Orientation.signs 3 0x325021505310) = box22839_8_gram29_run0 :=
  box22839_8_gram29_run0_eq

private def box22839_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram29_run0 0 0 4 5 (111191067739946) false).map Grid.toRows)
private def box22839_8_gram29_left : Option (Grid 12) := box22839_8_gram29_leftRows.map Grid.ofRows
private theorem box22839_8_gram29_left_eq : splitChild? row22839Orientation.signs box22839_8_gram29_run0 0 0 4 5 (111191067739946) false = box22839_8_gram29_left := by decide +kernel

private def box22839_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram29_run0 0 0 4 5 (111191067739946) true).map Grid.toRows)
private def box22839_8_gram29_right : Option (Grid 12) := box22839_8_gram29_rightRows.map Grid.ofRows
private theorem box22839_8_gram29_right_eq : splitChild? row22839Orientation.signs box22839_8_gram29_run0 0 0 4 5 (111191067739946) true = box22839_8_gram29_right := by decide +kernel

private def box22839_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram29_left.bind (run row22839Orientation.signs 7 0xa274a354a2434253a74343514051))).map Grid.toRows)
private def box22839_8_gram30_run0 : Option (Grid 12) := box22839_8_gram30_run0Rows.map Grid.ofRows
private theorem box22839_8_gram30_run0_eq : (box22839_8_gram29_left.bind (run row22839Orientation.signs 7 0xa274a354a2434253a74343514051)) = box22839_8_gram30_run0 := by decide +kernel

private theorem box22839_8_gram30_run : box22839_8_gram29_left.bind (run row22839Orientation.signs 7 0xa274a354a2434253a74343514051) = box22839_8_gram30_run0 :=
  box22839_8_gram30_run0_eq

private def box22839_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram30_run0 0 0 0 5 (201777715786267) false).map Grid.toRows)
private def box22839_8_gram30_left : Option (Grid 12) := box22839_8_gram30_leftRows.map Grid.ofRows
private theorem box22839_8_gram30_left_eq : splitChild? row22839Orientation.signs box22839_8_gram30_run0 0 0 0 5 (201777715786267) false = box22839_8_gram30_left := by decide +kernel

private def box22839_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram30_run0 0 0 0 5 (201777715786267) true).map Grid.toRows)
private def box22839_8_gram30_right : Option (Grid 12) := box22839_8_gram30_rightRows.map Grid.ofRows
private theorem box22839_8_gram30_right_eq : splitChild? row22839Orientation.signs box22839_8_gram30_run0 0 0 0 5 (201777715786267) true = box22839_8_gram30_right := by decide +kernel

private def box22839_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram30_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a754654065baa5b6a6b5a674a574a74360527642a532649042506540a240a274a3547354a0544253a0436052a5327532735143514051325065405310))).map Grid.toRows)
private def box22839_8_gram31_run0 : Option (Grid 12) := box22839_8_gram31_run0Rows.map Grid.ofRows
private theorem box22839_8_gram31_run0_eq : (box22839_8_gram30_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a754654065baa5b6a6b5a674a574a74360527642a532649042506540a240a274a3547354a0544253a0436052a5327532735143514051325065405310)) = box22839_8_gram31_run0 := by decide +kernel

private def box22839_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram31_run0.bind (run row22839Orientation.signs 2 0xa5b6a6b5))).map Grid.toRows)
private def box22839_8_gram31_run32 : Option (Grid 12) := box22839_8_gram31_run32Rows.map Grid.ofRows
private theorem box22839_8_gram31_run32_eq : (box22839_8_gram31_run0.bind (run row22839Orientation.signs 2 0xa5b6a6b5)) = box22839_8_gram31_run32 := by decide +kernel

private theorem box22839_8_gram31_run : box22839_8_gram30_left.bind (run row22839Orientation.signs 34 0xa5b6a6b5a674a574a754654065baa5b6a6b5a674a574a74360527642a532649042506540a240a274a3547354a0544253a0436052a5327532735143514051325065405310) = box22839_8_gram31_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0xa5b6a6b5a674a574a754654065baa5b6a6b5a674a574a74360527642a532649042506540a240a274a3547354a0544253a0436052a5327532735143514051325065405310 box22839_8_gram31_run0_eq (box22839_8_gram31_run32_eq)

def box22839_8_gram31 : Tree 12 := .close 34 0xa5b6a6b5a674a574a754654065baa5b6a6b5a674a574a74360527642a532649042506540a240a274a3547354a0544253a0436052a5327532735143514051325065405310
private theorem box22839_8_gram31_checked : box22839_8_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram31_run (by decide +kernel)

private def box22839_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram30_right.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5a674a574a7437642a532b460a240a274a3547354b054a054a743b0436052a532753264903210b495a274b35473549543a243a0439043435140514250215065405310))).map Grid.toRows)
private def box22839_8_gram32_run0 : Option (Grid 12) := box22839_8_gram32_run0Rows.map Grid.ofRows
private theorem box22839_8_gram32_run0_eq : (box22839_8_gram30_right.bind (run row22839Orientation.signs 32 0x54baa5b6a6b5a674a574a7437642a532b460a240a274a3547354b054a054a743b0436052a532753264903210b495a274b35473549543a243a0439043435140514250215065405310)) = box22839_8_gram32_run0 := by decide +kernel

private def box22839_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram32_run0.bind (run row22839Orientation.signs 4 0x54baa5b6a6b5a674))).map Grid.toRows)
private def box22839_8_gram32_run32 : Option (Grid 12) := box22839_8_gram32_run32Rows.map Grid.ofRows
private theorem box22839_8_gram32_run32_eq : (box22839_8_gram32_run0.bind (run row22839Orientation.signs 4 0x54baa5b6a6b5a674)) = box22839_8_gram32_run32 := by decide +kernel

private theorem box22839_8_gram32_run : box22839_8_gram30_right.bind (run row22839Orientation.signs 36 0x54baa5b6a6b5a674a574a7437642a532b460a240a274a3547354b054a054a743b0436052a532753264903210b495a274b35473549543a243a0439043435140514250215065405310) = box22839_8_gram32_run32 :=
  run_from_eq row22839Orientation.signs 32 4 0x54baa5b6a6b5a674a574a7437642a532b460a240a274a3547354b054a054a743b0436052a532753264903210b495a274b35473549543a243a0439043435140514250215065405310 box22839_8_gram32_run0_eq (box22839_8_gram32_run32_eq)

def box22839_8_gram32 : Tree 12 := .close 36 0x54baa5b6a6b5a674a574a7437642a532b460a240a274a3547354b054a054a743b0436052a532753264903210b495a274b35473549543a243a0439043435140514250215065405310
private theorem box22839_8_gram32_checked : box22839_8_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram32_run (by decide +kernel)

def box22839_8_gram30 : Tree 12 := .split 7 0xa274a354a2434253a74343514051 0 5 (201777715786267) box22839_8_gram31 box22839_8_gram32
private theorem box22839_8_gram30_checked : box22839_8_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram30_run box22839_8_gram30_left_eq box22839_8_gram30_right_eq box22839_8_gram31_checked box22839_8_gram32_checked

private def box22839_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram29_right.bind (run row22839Orientation.signs 4 0x8032827171544051))).map Grid.toRows)
private def box22839_8_gram33_run0 : Option (Grid 12) := box22839_8_gram33_run0Rows.map Grid.ofRows
private theorem box22839_8_gram33_run0_eq : (box22839_8_gram29_right.bind (run row22839Orientation.signs 4 0x8032827171544051)) = box22839_8_gram33_run0 := by decide +kernel

private theorem box22839_8_gram33_run : box22839_8_gram29_right.bind (run row22839Orientation.signs 4 0x8032827171544051) = box22839_8_gram33_run0 :=
  box22839_8_gram33_run0_eq

private def box22839_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram33_run0 0 0 0 5 (201777715786267) false).map Grid.toRows)
private def box22839_8_gram33_left : Option (Grid 12) := box22839_8_gram33_leftRows.map Grid.ofRows
private theorem box22839_8_gram33_left_eq : splitChild? row22839Orientation.signs box22839_8_gram33_run0 0 0 0 5 (201777715786267) false = box22839_8_gram33_left := by decide +kernel

private def box22839_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_8_gram33_run0 0 0 0 5 (201777715786267) true).map Grid.toRows)
private def box22839_8_gram33_right : Option (Grid 12) := box22839_8_gram33_rightRows.map Grid.ofRows
private theorem box22839_8_gram33_right_eq : splitChild? row22839Orientation.signs box22839_8_gram33_run0 0 0 0 5 (201777715786267) true = box22839_8_gram33_right := by decide +kernel

private def box22839_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram33_left.bind (run row22839Orientation.signs 32 0x8432824184bab895b8a49853853284328271b960b4608430b0957154b05442538053b043853275328271954164903210b9a6b495b354954391439043605273514351405180212150954065405310))).map Grid.toRows)
private def box22839_8_gram34_run0 : Option (Grid 12) := box22839_8_gram34_run0Rows.map Grid.ofRows
private theorem box22839_8_gram34_run0_eq : (box22839_8_gram33_left.bind (run row22839Orientation.signs 32 0x8432824184bab895b8a49853853284328271b960b4608430b0957154b05442538053b043853275328271954164903210b9a6b495b354954391439043605273514351405180212150954065405310)) = box22839_8_gram34_run0 := by decide +kernel

private def box22839_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram34_run0.bind (run row22839Orientation.signs 7 0x8432824184bab895b8a498538532))).map Grid.toRows)
private def box22839_8_gram34_run32 : Option (Grid 12) := box22839_8_gram34_run32Rows.map Grid.ofRows
private theorem box22839_8_gram34_run32_eq : (box22839_8_gram34_run0.bind (run row22839Orientation.signs 7 0x8432824184bab895b8a498538532)) = box22839_8_gram34_run32 := by decide +kernel

private theorem box22839_8_gram34_run : box22839_8_gram33_left.bind (run row22839Orientation.signs 39 0x8432824184bab895b8a49853853284328271b960b4608430b0957154b05442538053b043853275328271954164903210b9a6b495b354954391439043605273514351405180212150954065405310) = box22839_8_gram34_run32 :=
  run_from_eq row22839Orientation.signs 32 7 0x8432824184bab895b8a49853853284328271b960b4608430b0957154b05442538053b043853275328271954164903210b9a6b495b354954391439043605273514351405180212150954065405310 box22839_8_gram34_run0_eq (box22839_8_gram34_run32_eq)

def box22839_8_gram34 : Tree 12 := .close 39 0x8432824184bab895b8a49853853284328271b960b4608430b0957154b05442538053b043853275328271954164903210b9a6b495b354954391439043605273514351405180212150954065405310
private theorem box22839_8_gram34_checked : box22839_8_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box22839_8_gram34_run (by decide +kernel)

private def box22839_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram33_right.bind (run row22839Orientation.signs 32 0x8432824184bab895b8a4853284328271b960b4608430b0957154b054985342538053b043605285327532827164903210b9a6b354715475324351405180212150954065405310))).map Grid.toRows)
private def box22839_8_gram35_run0 : Option (Grid 12) := box22839_8_gram35_run0Rows.map Grid.ofRows
private theorem box22839_8_gram35_run0_eq : (box22839_8_gram33_right.bind (run row22839Orientation.signs 32 0x8432824184bab895b8a4853284328271b960b4608430b0957154b054985342538053b043605285327532827164903210b9a6b354715475324351405180212150954065405310)) = box22839_8_gram35_run0 := by decide +kernel

private def box22839_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_8_gram35_run0.bind (run row22839Orientation.signs 3 0x8432824184ba))).map Grid.toRows)
private def box22839_8_gram35_run32 : Option (Grid 12) := box22839_8_gram35_run32Rows.map Grid.ofRows
private theorem box22839_8_gram35_run32_eq : (box22839_8_gram35_run0.bind (run row22839Orientation.signs 3 0x8432824184ba)) = box22839_8_gram35_run32 := by decide +kernel

private theorem box22839_8_gram35_run : box22839_8_gram33_right.bind (run row22839Orientation.signs 35 0x8432824184bab895b8a4853284328271b960b4608430b0957154b054985342538053b043605285327532827164903210b9a6b354715475324351405180212150954065405310) = box22839_8_gram35_run32 :=
  run_from_eq row22839Orientation.signs 32 3 0x8432824184bab895b8a4853284328271b960b4608430b0957154b054985342538053b043605285327532827164903210b9a6b354715475324351405180212150954065405310 box22839_8_gram35_run0_eq (box22839_8_gram35_run32_eq)

def box22839_8_gram35 : Tree 12 := .close 35 0x8432824184bab895b8a4853284328271b960b4608430b0957154b054985342538053b043605285327532827164903210b9a6b354715475324351405180212150954065405310
private theorem box22839_8_gram35_checked : box22839_8_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box22839_8_gram35_run (by decide +kernel)

def box22839_8_gram33 : Tree 12 := .split 4 0x8032827171544051 0 5 (201777715786267) box22839_8_gram34 box22839_8_gram35
private theorem box22839_8_gram33_checked : box22839_8_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram33_run box22839_8_gram33_left_eq box22839_8_gram33_right_eq box22839_8_gram34_checked box22839_8_gram35_checked

def box22839_8_gram29 : Tree 12 := .split 3 0x325021505310 4 5 (111191067739946) box22839_8_gram30 box22839_8_gram33
private theorem box22839_8_gram29_checked : box22839_8_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram29_run box22839_8_gram29_left_eq box22839_8_gram29_right_eq box22839_8_gram30_checked box22839_8_gram33_checked

def box22839_8_gram27 : Tree 12 := .split 0 0x0 0 5 (196442625271626) box22839_8_gram28 box22839_8_gram29
private theorem box22839_8_gram27_checked : box22839_8_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram27_run box22839_8_gram27_left_eq box22839_8_gram27_right_eq box22839_8_gram28_checked box22839_8_gram29_checked

def box22839_8_gram21 : Tree 12 := .split 0 0x0 4 5 (105548612530478) box22839_8_gram22 box22839_8_gram27
private theorem box22839_8_gram21_checked : box22839_8_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram21_run box22839_8_gram21_left_eq box22839_8_gram21_right_eq box22839_8_gram22_checked box22839_8_gram27_checked

def box22839_8_gram17 : Tree 12 := .split 0 0x0 0 5 (185772444242345) box22839_8_gram18 box22839_8_gram21
private theorem box22839_8_gram17_checked : box22839_8_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram17_run box22839_8_gram17_left_eq box22839_8_gram17_right_eq box22839_8_gram18_checked box22839_8_gram21_checked

def box22839_8_gram11 : Tree 12 := .split 1 0x7532 4 5 (94263702111541) box22839_8_gram12 box22839_8_gram17
private theorem box22839_8_gram11_checked : box22839_8_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram11_run box22839_8_gram11_left_eq box22839_8_gram11_right_eq box22839_8_gram12_checked box22839_8_gram17_checked

def box22839_8_gram9 : Tree 12 := .split 0 0x0 0 5 (164432082183782) box22839_8_gram10 box22839_8_gram11
private theorem box22839_8_gram9_checked : box22839_8_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_8_gram9_run box22839_8_gram9_left_eq box22839_8_gram9_right_eq box22839_8_gram10_checked box22839_8_gram11_checked

def box22839_8_gram1 : Tree 12 := .split 16 0x5021213032102153213032102153213032102153213032102153954121303210 4 5 (71693881273668) box22839_8_gram2 box22839_8_gram9
theorem box22839_8_gram1_checked : box22839_8_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_8_gram1_run box22839_8_gram1_left_eq box22839_8_gram1_right_eq box22839_8_gram2_checked box22839_8_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
