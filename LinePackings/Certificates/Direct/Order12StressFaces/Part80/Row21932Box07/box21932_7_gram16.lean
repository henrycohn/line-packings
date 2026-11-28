module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box07.Bounds

/-! # Gram checks for row 21932 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram15_left.bind (run row21932Orientation.signs 10 0x3210215370515321502132102153321021533210))).map Grid.toRows)
private def box21932_7_gram16_run0 : Option (Grid 12) := box21932_7_gram16_run0Rows.map Grid.ofRows
private theorem box21932_7_gram16_run0_eq : (box21932_7_gram15_left.bind (run row21932Orientation.signs 10 0x3210215370515321502132102153321021533210)) = box21932_7_gram16_run0 := by decide +kernel

private theorem box21932_7_gram16_run : box21932_7_gram15_left.bind (run row21932Orientation.signs 10 0x3210215370515321502132102153321021533210) = box21932_7_gram16_run0 :=
  box21932_7_gram16_run0_eq

private def box21932_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram16_run0 0 0 2 4 (-85085031512430) false).map Grid.toRows)
private def box21932_7_gram16_left : Option (Grid 12) := box21932_7_gram16_leftRows.map Grid.ofRows
private theorem box21932_7_gram16_left_eq : splitChild? row21932Orientation.signs box21932_7_gram16_run0 0 0 2 4 (-85085031512430) false = box21932_7_gram16_left := by decide +kernel

private def box21932_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram16_run0 0 0 2 4 (-85085031512430) true).map Grid.toRows)
private def box21932_7_gram16_right : Option (Grid 12) := box21932_7_gram16_rightRows.map Grid.ofRows
private theorem box21932_7_gram16_right_eq : splitChild? row21932Orientation.signs box21932_7_gram16_run0 0 0 2 4 (-85085031512430) true = box21932_7_gram16_right := by decide +kernel

private def box21932_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram16_left.bind (run row21932Orientation.signs 6 0x543143214372607276427042))).map Grid.toRows)
private def box21932_7_gram17_run0 : Option (Grid 12) := box21932_7_gram17_run0Rows.map Grid.ofRows
private theorem box21932_7_gram17_run0_eq : (box21932_7_gram16_left.bind (run row21932Orientation.signs 6 0x543143214372607276427042)) = box21932_7_gram17_run0 := by decide +kernel

private theorem box21932_7_gram17_run : box21932_7_gram16_left.bind (run row21932Orientation.signs 6 0x543143214372607276427042) = box21932_7_gram17_run0 :=
  box21932_7_gram17_run0_eq

private def box21932_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram17_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21932_7_gram17_left : Option (Grid 12) := box21932_7_gram17_leftRows.map Grid.ofRows
private theorem box21932_7_gram17_left_eq : splitChild? row21932Orientation.signs box21932_7_gram17_run0 0 0 1 2 (66603767591565) false = box21932_7_gram17_left := by decide +kernel

private def box21932_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram17_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21932_7_gram17_right : Option (Grid 12) := box21932_7_gram17_rightRows.map Grid.ofRows
private theorem box21932_7_gram17_right_eq : splitChild? row21932Orientation.signs box21932_7_gram17_run0 0 0 1 2 (66603767591565) true = box21932_7_gram17_right := by decide +kernel

private def box21932_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram17_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_7_gram18_run0 : Option (Grid 12) := box21932_7_gram18_run0Rows.map Grid.ofRows
private theorem box21932_7_gram18_run0_eq : (box21932_7_gram17_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_7_gram18_run0 := by decide +kernel

private theorem box21932_7_gram18_run : box21932_7_gram17_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_7_gram18_run0 :=
  box21932_7_gram18_run0_eq

def box21932_7_gram18 : Tree 12 := .close 2 0x31203251
private theorem box21932_7_gram18_checked : box21932_7_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram18_run (by decide +kernel)

private def box21932_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram17_right.bind (run row21932Orientation.signs 4 0x9460617240213210))).map Grid.toRows)
private def box21932_7_gram19_run0 : Option (Grid 12) := box21932_7_gram19_run0Rows.map Grid.ofRows
private theorem box21932_7_gram19_run0_eq : (box21932_7_gram17_right.bind (run row21932Orientation.signs 4 0x9460617240213210)) = box21932_7_gram19_run0 := by decide +kernel

private theorem box21932_7_gram19_run : box21932_7_gram17_right.bind (run row21932Orientation.signs 4 0x9460617240213210) = box21932_7_gram19_run0 :=
  box21932_7_gram19_run0_eq

private def box21932_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram19_run0 0 0 2 4 (-95741436519038) false).map Grid.toRows)
private def box21932_7_gram19_left : Option (Grid 12) := box21932_7_gram19_leftRows.map Grid.ofRows
private theorem box21932_7_gram19_left_eq : splitChild? row21932Orientation.signs box21932_7_gram19_run0 0 0 2 4 (-95741436519038) false = box21932_7_gram19_left := by decide +kernel

private def box21932_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram19_run0 0 0 2 4 (-95741436519038) true).map Grid.toRows)
private def box21932_7_gram19_right : Option (Grid 12) := box21932_7_gram19_rightRows.map Grid.ofRows
private theorem box21932_7_gram19_right_eq : splitChild? row21932Orientation.signs box21932_7_gram19_run0 0 0 2 4 (-95741436519038) true = box21932_7_gram19_right := by decide +kernel

private def box21932_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram19_left.bind (run row21932Orientation.signs 26 0x9871a960a342a0429760a086a674a274a74380328671827173217164914386728271946060729762764261427042432140219240))).map Grid.toRows)
private def box21932_7_gram20_run0 : Option (Grid 12) := box21932_7_gram20_run0Rows.map Grid.ofRows
private theorem box21932_7_gram20_run0_eq : (box21932_7_gram19_left.bind (run row21932Orientation.signs 26 0x9871a960a342a0429760a086a674a274a74380328671827173217164914386728271946060729762764261427042432140219240)) = box21932_7_gram20_run0 := by decide +kernel

private theorem box21932_7_gram20_run : box21932_7_gram19_left.bind (run row21932Orientation.signs 26 0x9871a960a342a0429760a086a674a274a74380328671827173217164914386728271946060729762764261427042432140219240) = box21932_7_gram20_run0 :=
  box21932_7_gram20_run0_eq

private def box21932_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram20_run0 0 0 1 2 (74314712295697) false).map Grid.toRows)
private def box21932_7_gram20_left : Option (Grid 12) := box21932_7_gram20_leftRows.map Grid.ofRows
private theorem box21932_7_gram20_left_eq : splitChild? row21932Orientation.signs box21932_7_gram20_run0 0 0 1 2 (74314712295697) false = box21932_7_gram20_left := by decide +kernel

private def box21932_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram20_run0 0 0 1 2 (74314712295697) true).map Grid.toRows)
private def box21932_7_gram20_right : Option (Grid 12) := box21932_7_gram20_rightRows.map Grid.ofRows
private theorem box21932_7_gram20_right_eq : splitChild? row21932Orientation.signs box21932_7_gram20_run0 0 0 1 2 (74314712295697) true = box21932_7_gram20_right := by decide +kernel

private def box21932_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram20_left.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5a6748693a743954365726372a53285327532867182717321a96094609510a5b9a086a9b5a674a574a27471648693a7439543a24390436372a3426142a532753281328032827165415421732153214321502140213210))).map Grid.toRows)
private def box21932_7_gram21_run0 : Option (Grid 12) := box21932_7_gram21_run0Rows.map Grid.ofRows
private theorem box21932_7_gram21_run0_eq : (box21932_7_gram20_left.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5a6748693a743954365726372a53285327532867182717321a96094609510a5b9a086a9b5a674a574a27471648693a7439543a24390436372a3426142a532753281328032827165415421732153214321502140213210)) = box21932_7_gram21_run0 := by decide +kernel

private def box21932_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram21_run0.bind (run row21932Orientation.signs 15 0x95baa5b9a586a9b5a6748693a743954365726372a5328532753286718271))).map Grid.toRows)
private def box21932_7_gram21_run32 : Option (Grid 12) := box21932_7_gram21_run32Rows.map Grid.ofRows
private theorem box21932_7_gram21_run32_eq : (box21932_7_gram21_run0.bind (run row21932Orientation.signs 15 0x95baa5b9a586a9b5a6748693a743954365726372a5328532753286718271)) = box21932_7_gram21_run32 := by decide +kernel

private theorem box21932_7_gram21_run : box21932_7_gram20_left.bind (run row21932Orientation.signs 47 0x95baa5b9a586a9b5a6748693a743954365726372a53285327532867182717321a96094609510a5b9a086a9b5a674a574a27471648693a7439543a24390436372a3426142a532753281328032827165415421732153214321502140213210) = box21932_7_gram21_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0x95baa5b9a586a9b5a6748693a743954365726372a53285327532867182717321a96094609510a5b9a086a9b5a674a574a27471648693a7439543a24390436372a3426142a532753281328032827165415421732153214321502140213210 box21932_7_gram21_run0_eq (box21932_7_gram21_run32_eq)

def box21932_7_gram21 : Tree 12 := .close 47 0x95baa5b9a586a9b5a6748693a743954365726372a53285327532867182717321a96094609510a5b9a086a9b5a674a574a27471648693a7439543a24390436372a3426142a532753281328032827165415421732153214321502140213210
private theorem box21932_7_gram21_checked : box21932_7_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram21_run (by decide +kernel)

private def box21932_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram20_right.bind (run row21932Orientation.signs 26 0x945395baa5b9a9b59543a532a9609460a086a674a2748693a743a2436372a3428032957182714031752154217321532143213210))).map Grid.toRows)
private def box21932_7_gram22_run0 : Option (Grid 12) := box21932_7_gram22_run0Rows.map Grid.ofRows
private theorem box21932_7_gram22_run0_eq : (box21932_7_gram20_right.bind (run row21932Orientation.signs 26 0x945395baa5b9a9b59543a532a9609460a086a674a2748693a743a2436372a3428032957182714031752154217321532143213210)) = box21932_7_gram22_run0 := by decide +kernel

private theorem box21932_7_gram22_run : box21932_7_gram20_right.bind (run row21932Orientation.signs 26 0x945395baa5b9a9b59543a532a9609460a086a674a2748693a743a2436372a3428032957182714031752154217321532143213210) = box21932_7_gram22_run0 :=
  box21932_7_gram22_run0_eq

def box21932_7_gram22 : Tree 12 := .close 26 0x945395baa5b9a9b59543a532a9609460a086a674a2748693a743a2436372a3428032957182714031752154217321532143213210
private theorem box21932_7_gram22_checked : box21932_7_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram22_run (by decide +kernel)

def box21932_7_gram20 : Tree 12 := .split 26 0x9871a960a342a0429760a086a674a274a74380328671827173217164914386728271946060729762764261427042432140219240 1 2 (74314712295697) box21932_7_gram21 box21932_7_gram22
private theorem box21932_7_gram20_checked : box21932_7_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram20_run box21932_7_gram20_left_eq box21932_7_gram20_right_eq box21932_7_gram21_checked box21932_7_gram22_checked

private def box21932_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram19_right.bind (run row21932Orientation.signs 22 0xa0869762867192408672a342a042803282719460a2747164a743a24390436072764273426142704243214021))).map Grid.toRows)
private def box21932_7_gram23_run0 : Option (Grid 12) := box21932_7_gram23_run0Rows.map Grid.ofRows
private theorem box21932_7_gram23_run0_eq : (box21932_7_gram19_right.bind (run row21932Orientation.signs 22 0xa0869762867192408672a342a042803282719460a2747164a743a24390436072764273426142704243214021)) = box21932_7_gram23_run0 := by decide +kernel

private theorem box21932_7_gram23_run : box21932_7_gram19_right.bind (run row21932Orientation.signs 22 0xa0869762867192408672a342a042803282719460a2747164a743a24390436072764273426142704243214021) = box21932_7_gram23_run0 :=
  box21932_7_gram23_run0_eq

private def box21932_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram23_run0 0 0 1 2 (74314712295697) false).map Grid.toRows)
private def box21932_7_gram23_left : Option (Grid 12) := box21932_7_gram23_leftRows.map Grid.ofRows
private theorem box21932_7_gram23_left_eq : splitChild? row21932Orientation.signs box21932_7_gram23_run0 0 0 1 2 (74314712295697) false = box21932_7_gram23_left := by decide +kernel

private def box21932_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram23_run0 0 0 1 2 (74314712295697) true).map Grid.toRows)
private def box21932_7_gram23_right : Option (Grid 12) := box21932_7_gram23_rightRows.map Grid.ofRows
private theorem box21932_7_gram23_right_eq : splitChild? row21932Orientation.signs box21932_7_gram23_run0 0 0 1 2 (74314712295697) true = box21932_7_gram23_right := by decide +kernel

private def box21932_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram23_left.bind (run row21932Orientation.signs 32 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a96094609510a5b9a086a9b5a584a6748674a2747164a1548493a74395439143904373426142a53285328432813280329871827154215321432150214021a9603210))).map Grid.toRows)
private def box21932_7_gram24_run0 : Option (Grid 12) := box21932_7_gram24_run0Rows.map Grid.ofRows
private theorem box21932_7_gram24_run0_eq : (box21932_7_gram23_left.bind (run row21932Orientation.signs 32 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a96094609510a5b9a086a9b5a584a6748674a2747164a1548493a74395439143904373426142a53285328432813280329871827154215321432150214021a9603210)) = box21932_7_gram24_run0 := by decide +kernel

private def box21932_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram24_run0.bind (run row21932Orientation.signs 23 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a960))).map Grid.toRows)
private def box21932_7_gram24_run32 : Option (Grid 12) := box21932_7_gram24_run32Rows.map Grid.ofRows
private theorem box21932_7_gram24_run32_eq : (box21932_7_gram24_run0.bind (run row21932Orientation.signs 23 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a960)) = box21932_7_gram24_run32 := by decide +kernel

private theorem box21932_7_gram24_run : box21932_7_gram23_left.bind (run row21932Orientation.signs 55 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a96094609510a5b9a086a9b5a584a6748674a2747164a1548493a74395439143904373426142a53285328432813280329871827154215321432150214021a9603210) = box21932_7_gram24_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a96094609510a5b9a086a9b5a584a6748674a2747164a1548493a74395439143904373426142a53285328432813280329871827154215321432150214021a9603210 box21932_7_gram24_run0_eq (box21932_7_gram24_run32_eq)

def box21932_7_gram24 : Tree 12 := .close 55 0x82a4a253a38284328271a251a5b9a586a186a9b5a584a6748674a74395438532843281328671827165417321a96094609510a5b9a086a9b5a584a6748674a2747164a1548493a74395439143904373426142a53285328432813280329871827154215321432150214021a9603210
private theorem box21932_7_gram24_checked : box21932_7_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram24_run (by decide +kernel)

private def box21932_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram23_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5954385328271a96094609510a587a086a6747164a7439043a3427342614285327532813280325421732153214321502140213210))).map Grid.toRows)
private def box21932_7_gram25_run0 : Option (Grid 12) := box21932_7_gram25_run0Rows.map Grid.ofRows
private theorem box21932_7_gram25_run0_eq : (box21932_7_gram23_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5954385328271a96094609510a587a086a6747164a7439043a3427342614285327532813280325421732153214321502140213210)) = box21932_7_gram25_run0 := by decide +kernel

private def box21932_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram25_run0.bind (run row21932Orientation.signs 4 0x40a9a096a9b5a674))).map Grid.toRows)
private def box21932_7_gram25_run32 : Option (Grid 12) := box21932_7_gram25_run32Rows.map Grid.ofRows
private theorem box21932_7_gram25_run32_eq : (box21932_7_gram25_run0.bind (run row21932Orientation.signs 4 0x40a9a096a9b5a674)) = box21932_7_gram25_run32 := by decide +kernel

private theorem box21932_7_gram25_run : box21932_7_gram23_right.bind (run row21932Orientation.signs 36 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5954385328271a96094609510a587a086a6747164a7439043a3427342614285327532813280325421732153214321502140213210) = box21932_7_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5954385328271a96094609510a587a086a6747164a7439043a3427342614285327532813280325421732153214321502140213210 box21932_7_gram25_run0_eq (box21932_7_gram25_run32_eq)

def box21932_7_gram25 : Tree 12 := .close 36 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5954385328271a96094609510a587a086a6747164a7439043a3427342614285327532813280325421732153214321502140213210
private theorem box21932_7_gram25_checked : box21932_7_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram25_run (by decide +kernel)

def box21932_7_gram23 : Tree 12 := .split 22 0xa0869762867192408672a342a042803282719460a2747164a743a24390436072764273426142704243214021 1 2 (74314712295697) box21932_7_gram24 box21932_7_gram25
private theorem box21932_7_gram23_checked : box21932_7_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram23_run box21932_7_gram23_left_eq box21932_7_gram23_right_eq box21932_7_gram24_checked box21932_7_gram25_checked

def box21932_7_gram19 : Tree 12 := .split 4 0x9460617240213210 2 4 (-95741436519038) box21932_7_gram20 box21932_7_gram23
private theorem box21932_7_gram19_checked : box21932_7_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram19_run box21932_7_gram19_left_eq box21932_7_gram19_right_eq box21932_7_gram20_checked box21932_7_gram23_checked

def box21932_7_gram17 : Tree 12 := .split 6 0x543143214372607276427042 1 2 (66603767591565) box21932_7_gram18 box21932_7_gram19
private theorem box21932_7_gram17_checked : box21932_7_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram17_run box21932_7_gram17_left_eq box21932_7_gram17_right_eq box21932_7_gram18_checked box21932_7_gram19_checked

private def box21932_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321))).map Grid.toRows)
private def box21932_7_gram26_run0 : Option (Grid 12) := box21932_7_gram26_run0Rows.map Grid.ofRows
private theorem box21932_7_gram26_run0_eq : (box21932_7_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321)) = box21932_7_gram26_run0 := by decide +kernel

private theorem box21932_7_gram26_run : box21932_7_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321) = box21932_7_gram26_run0 :=
  box21932_7_gram26_run0_eq

private def box21932_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram26_run0 0 0 1 2 (66603767591565) false).map Grid.toRows)
private def box21932_7_gram26_left : Option (Grid 12) := box21932_7_gram26_leftRows.map Grid.ofRows
private theorem box21932_7_gram26_left_eq : splitChild? row21932Orientation.signs box21932_7_gram26_run0 0 0 1 2 (66603767591565) false = box21932_7_gram26_left := by decide +kernel

private def box21932_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram26_run0 0 0 1 2 (66603767591565) true).map Grid.toRows)
private def box21932_7_gram26_right : Option (Grid 12) := box21932_7_gram26_rightRows.map Grid.ofRows
private theorem box21932_7_gram26_right_eq : splitChild? row21932Orientation.signs box21932_7_gram26_run0 0 0 1 2 (66603767591565) true = box21932_7_gram26_right := by decide +kernel

private def box21932_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram26_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_7_gram27_run0 : Option (Grid 12) := box21932_7_gram27_run0Rows.map Grid.ofRows
private theorem box21932_7_gram27_run0_eq : (box21932_7_gram26_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_7_gram27_run0 := by decide +kernel

private theorem box21932_7_gram27_run : box21932_7_gram26_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_7_gram27_run0 :=
  box21932_7_gram27_run0_eq

def box21932_7_gram27 : Tree 12 := .close 2 0x31203251
private theorem box21932_7_gram27_checked : box21932_7_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram27_run (by decide +kernel)

private def box21932_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram26_right.bind (run row21932Orientation.signs 2 0x82713210))).map Grid.toRows)
private def box21932_7_gram28_run0 : Option (Grid 12) := box21932_7_gram28_run0Rows.map Grid.ofRows
private theorem box21932_7_gram28_run0_eq : (box21932_7_gram26_right.bind (run row21932Orientation.signs 2 0x82713210)) = box21932_7_gram28_run0 := by decide +kernel

private theorem box21932_7_gram28_run : box21932_7_gram26_right.bind (run row21932Orientation.signs 2 0x82713210) = box21932_7_gram28_run0 :=
  box21932_7_gram28_run0_eq

private def box21932_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram28_run0 0 0 2 4 (-74428626505822) false).map Grid.toRows)
private def box21932_7_gram28_left : Option (Grid 12) := box21932_7_gram28_leftRows.map Grid.ofRows
private theorem box21932_7_gram28_left_eq : splitChild? row21932Orientation.signs box21932_7_gram28_run0 0 0 2 4 (-74428626505822) false = box21932_7_gram28_left := by decide +kernel

private def box21932_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram28_run0 0 0 2 4 (-74428626505822) true).map Grid.toRows)
private def box21932_7_gram28_right : Option (Grid 12) := box21932_7_gram28_rightRows.map Grid.ofRows
private theorem box21932_7_gram28_right_eq : splitChild? row21932Orientation.signs box21932_7_gram28_run0 0 0 2 4 (-74428626505822) true = box21932_7_gram28_right := by decide +kernel

private def box21932_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram28_left.bind (run row21932Orientation.signs 27 0x9871976292409143a9609460a586a0869043a042853280328671827165419460a2747164904386726072764261427042405154214321))).map Grid.toRows)
private def box21932_7_gram29_run0 : Option (Grid 12) := box21932_7_gram29_run0Rows.map Grid.ofRows
private theorem box21932_7_gram29_run0_eq : (box21932_7_gram28_left.bind (run row21932Orientation.signs 27 0x9871976292409143a9609460a586a0869043a042853280328671827165419460a2747164904386726072764261427042405154214321)) = box21932_7_gram29_run0 := by decide +kernel

private theorem box21932_7_gram29_run : box21932_7_gram28_left.bind (run row21932Orientation.signs 27 0x9871976292409143a9609460a586a0869043a042853280328671827165419460a2747164904386726072764261427042405154214321) = box21932_7_gram29_run0 :=
  box21932_7_gram29_run0_eq

private def box21932_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram29_run0 0 0 1 2 (74314712295697) false).map Grid.toRows)
private def box21932_7_gram29_left : Option (Grid 12) := box21932_7_gram29_leftRows.map Grid.ofRows
private theorem box21932_7_gram29_left_eq : splitChild? row21932Orientation.signs box21932_7_gram29_run0 0 0 1 2 (74314712295697) false = box21932_7_gram29_left := by decide +kernel

private def box21932_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram29_run0 0 0 1 2 (74314712295697) true).map Grid.toRows)
private def box21932_7_gram29_right : Option (Grid 12) := box21932_7_gram29_rightRows.map Grid.ofRows
private theorem box21932_7_gram29_right_eq : splitChild? row21932Orientation.signs box21932_7_gram29_run0 0 0 1 2 (74314712295697) true = box21932_7_gram29_right := by decide +kernel

private def box21932_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram29_left.bind (run row21932Orientation.signs 32 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a15484939543853284328132827165419460a9409510a5b9a086a9b5a584867471648493954391439043614285328432813280328271405154215321432150213210))).map Grid.toRows)
private def box21932_7_gram30_run0 : Option (Grid 12) := box21932_7_gram30_run0Rows.map Grid.ofRows
private theorem box21932_7_gram30_run0_eq : (box21932_7_gram29_left.bind (run row21932Orientation.signs 32 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a15484939543853284328132827165419460a9409510a5b9a086a9b5a584867471648493954391439043614285328432813280328271405154215321432150213210)) = box21932_7_gram30_run0 := by decide +kernel

private def box21932_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram30_run0.bind (run row21932Orientation.signs 13 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a154))).map Grid.toRows)
private def box21932_7_gram30_run32 : Option (Grid 12) := box21932_7_gram30_run32Rows.map Grid.ofRows
private theorem box21932_7_gram30_run32_eq : (box21932_7_gram30_run0.bind (run row21932Orientation.signs 13 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a154)) = box21932_7_gram30_run32 := by decide +kernel

private theorem box21932_7_gram30_run : box21932_7_gram29_left.bind (run row21932Orientation.signs 45 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a15484939543853284328132827165419460a9409510a5b9a086a9b5a584867471648493954391439043614285328432813280328271405154215321432150213210) = box21932_7_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a15484939543853284328132827165419460a9409510a5b9a086a9b5a584867471648493954391439043614285328432813280328271405154215321432150213210 box21932_7_gram30_run0_eq (box21932_7_gram30_run32_eq)

def box21932_7_gram30 : Tree 12 := .close 45 0x82a4a253a3828271a251a5b9a586a186a9b5a584a2848674a15484939543853284328132827165419460a9409510a5b9a086a9b5a584867471648493954391439043614285328432813280328271405154215321432150213210
private theorem box21932_7_gram30_checked : box21932_7_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram30_run (by decide +kernel)

private def box21932_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram29_right.bind (run row21932Orientation.signs 32 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142853284328032867182716541a9609460a587a0868675a2747164a743904360727342614270428532753281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_7_gram31_run0 : Option (Grid 12) := box21932_7_gram31_run0Rows.map Grid.ofRows
private theorem box21932_7_gram31_run0_eq : (box21932_7_gram29_right.bind (run row21932Orientation.signs 32 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142853284328032867182716541a9609460a587a0868675a2747164a743904360727342614270428532753281328032827140516541542173215321432150213210)) = box21932_7_gram31_run0 := by decide +kernel

private def box21932_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram31_run0.bind (run row21932Orientation.signs 23 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142))).map Grid.toRows)
private def box21932_7_gram31_run32 : Option (Grid 12) := box21932_7_gram31_run32Rows.map Grid.ofRows
private theorem box21932_7_gram31_run32_eq : (box21932_7_gram31_run0.bind (run row21932Orientation.signs 23 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142)) = box21932_7_gram31_run32 := by decide +kernel

private theorem box21932_7_gram31_run : box21932_7_gram29_right.bind (run row21932Orientation.signs 55 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142853284328032867182716541a9609460a587a0868675a2747164a743904360727342614270428532753281328032827140516541542173215321432150213210) = box21932_7_gram31_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142853284328032867182716541a9609460a587a0868675a2747164a743904360727342614270428532753281328032827140516541542173215321432150213210 box21932_7_gram31_run0_eq (box21932_7_gram31_run32_eq)

def box21932_7_gram31 : Tree 12 := .close 55 0xa5b9a587a9b585a4a751a96095baa5b9a9b5a154a054a9409510a5b9a586a086a9b586748493954391439043a142853284328032867182716541a9609460a587a0868675a2747164a743904360727342614270428532753281328032827140516541542173215321432150213210
private theorem box21932_7_gram31_checked : box21932_7_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram31_run (by decide +kernel)

def box21932_7_gram29 : Tree 12 := .split 27 0x9871976292409143a9609460a586a0869043a042853280328671827165419460a2747164904386726072764261427042405154214321 1 2 (74314712295697) box21932_7_gram30 box21932_7_gram31
private theorem box21932_7_gram29_checked : box21932_7_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram29_run box21932_7_gram29_left_eq box21932_7_gram29_right_eq box21932_7_gram30_checked box21932_7_gram31_checked

private def box21932_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram28_right.bind (run row21932Orientation.signs 30 0x9871a940a586a08686749762946092409143904394609043853284328032867182716541946086747164a06460727642614270424051842154214321))).map Grid.toRows)
private def box21932_7_gram32_run0 : Option (Grid 12) := box21932_7_gram32_run0Rows.map Grid.ofRows
private theorem box21932_7_gram32_run0_eq : (box21932_7_gram28_right.bind (run row21932Orientation.signs 30 0x9871a940a586a08686749762946092409143904394609043853284328032867182716541946086747164a06460727642614270424051842154214321)) = box21932_7_gram32_run0 := by decide +kernel

private theorem box21932_7_gram32_run : box21932_7_gram28_right.bind (run row21932Orientation.signs 30 0x9871a940a586a08686749762946092409143904394609043853284328032867182716541946086747164a06460727642614270424051842154214321) = box21932_7_gram32_run0 :=
  box21932_7_gram32_run0_eq

private def box21932_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram32_run0 0 0 1 2 (74314712295697) false).map Grid.toRows)
private def box21932_7_gram32_left : Option (Grid 12) := box21932_7_gram32_leftRows.map Grid.ofRows
private theorem box21932_7_gram32_left_eq : splitChild? row21932Orientation.signs box21932_7_gram32_run0 0 0 1 2 (74314712295697) false = box21932_7_gram32_left := by decide +kernel

private def box21932_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_7_gram32_run0 0 0 1 2 (74314712295697) true).map Grid.toRows)
private def box21932_7_gram32_right : Option (Grid 12) := box21932_7_gram32_rightRows.map Grid.ofRows
private theorem box21932_7_gram32_right_eq : splitChild? row21932Orientation.signs box21932_7_gram32_run0 0 0 1 2 (74314712295697) true = box21932_7_gram32_right := by decide +kernel

private def box21932_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram32_left.bind (run row21932Orientation.signs 29 0xa096a9b5a0549543946095baa5b9a586a9b58675a065a58486748493954390436072704285327532843282714051654154217321532143213210))).map Grid.toRows)
private def box21932_7_gram33_run0 : Option (Grid 12) := box21932_7_gram33_run0Rows.map Grid.ofRows
private theorem box21932_7_gram33_run0_eq : (box21932_7_gram32_left.bind (run row21932Orientation.signs 29 0xa096a9b5a0549543946095baa5b9a586a9b58675a065a58486748493954390436072704285327532843282714051654154217321532143213210)) = box21932_7_gram33_run0 := by decide +kernel

private theorem box21932_7_gram33_run : box21932_7_gram32_left.bind (run row21932Orientation.signs 29 0xa096a9b5a0549543946095baa5b9a586a9b58675a065a58486748493954390436072704285327532843282714051654154217321532143213210) = box21932_7_gram33_run0 :=
  box21932_7_gram33_run0_eq

def box21932_7_gram33 : Tree 12 := .close 29 0xa096a9b5a0549543946095baa5b9a586a9b58675a065a58486748493954390436072704285327532843282714051654154217321532143213210
private theorem box21932_7_gram33_checked : box21932_7_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box21932_7_gram33_run (by decide +kernel)

private def box21932_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram32_right.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5867585a495438532827165419460a94095baa5b9a586a086a9b58675a065867471648493954390436142853275328432827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_7_gram34_run0 : Option (Grid 12) := box21932_7_gram34_run0Rows.map Grid.ofRows
private theorem box21932_7_gram34_run0_eq : (box21932_7_gram32_right.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b5867585a495438532827165419460a94095baa5b9a586a086a9b58675a065867471648493954390436142853275328432827140516541542173215321432150213210)) = box21932_7_gram34_run0 := by decide +kernel

private def box21932_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_7_gram34_run0.bind (run row21932Orientation.signs 5 0x95baa5b9a586a9b58675))).map Grid.toRows)
private def box21932_7_gram34_run32 : Option (Grid 12) := box21932_7_gram34_run32Rows.map Grid.ofRows
private theorem box21932_7_gram34_run32_eq : (box21932_7_gram34_run0.bind (run row21932Orientation.signs 5 0x95baa5b9a586a9b58675)) = box21932_7_gram34_run32 := by decide +kernel

private theorem box21932_7_gram34_run : box21932_7_gram32_right.bind (run row21932Orientation.signs 37 0x95baa5b9a586a9b5867585a495438532827165419460a94095baa5b9a586a086a9b58675a065867471648493954390436142853275328432827140516541542173215321432150213210) = box21932_7_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x95baa5b9a586a9b5867585a495438532827165419460a94095baa5b9a586a086a9b58675a065867471648493954390436142853275328432827140516541542173215321432150213210 box21932_7_gram34_run0_eq (box21932_7_gram34_run32_eq)

def box21932_7_gram34 : Tree 12 := .close 37 0x95baa5b9a586a9b5867585a495438532827165419460a94095baa5b9a586a086a9b58675a065867471648493954390436142853275328432827140516541542173215321432150213210
private theorem box21932_7_gram34_checked : box21932_7_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box21932_7_gram34_run (by decide +kernel)

def box21932_7_gram32 : Tree 12 := .split 30 0x9871a940a586a08686749762946092409143904394609043853284328032867182716541946086747164a06460727642614270424051842154214321 1 2 (74314712295697) box21932_7_gram33 box21932_7_gram34
private theorem box21932_7_gram32_checked : box21932_7_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram32_run box21932_7_gram32_left_eq box21932_7_gram32_right_eq box21932_7_gram33_checked box21932_7_gram34_checked

def box21932_7_gram28 : Tree 12 := .split 2 0x82713210 2 4 (-74428626505822) box21932_7_gram29 box21932_7_gram32
private theorem box21932_7_gram28_checked : box21932_7_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram28_run box21932_7_gram28_left_eq box21932_7_gram28_right_eq box21932_7_gram29_checked box21932_7_gram32_checked

def box21932_7_gram26 : Tree 12 := .split 4 0x6172764254314321 1 2 (66603767591565) box21932_7_gram27 box21932_7_gram28
private theorem box21932_7_gram26_checked : box21932_7_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_7_gram26_run box21932_7_gram26_left_eq box21932_7_gram26_right_eq box21932_7_gram27_checked box21932_7_gram28_checked

def box21932_7_gram16 : Tree 12 := .split 10 0x3210215370515321502132102153321021533210 2 4 (-85085031512430) box21932_7_gram17 box21932_7_gram26
theorem box21932_7_gram16_checked : box21932_7_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_7_gram16_run box21932_7_gram16_left_eq box21932_7_gram16_right_eq box21932_7_gram17_checked box21932_7_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
