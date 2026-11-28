module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box03.Bounds

/-! # Gram checks for row 21932 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram17_left.bind (run row21932Orientation.signs 15 0x321021537051532132102153321021534372532132102153325153215021))).map Grid.toRows)
private def box21932_3_gram18_run0 : Option (Grid 12) := box21932_3_gram18_run0Rows.map Grid.ofRows
private theorem box21932_3_gram18_run0_eq : (box21932_3_gram17_left.bind (run row21932Orientation.signs 15 0x321021537051532132102153321021534372532132102153325153215021)) = box21932_3_gram18_run0 := by decide +kernel

private theorem box21932_3_gram18_run : box21932_3_gram17_left.bind (run row21932Orientation.signs 15 0x321021537051532132102153321021534372532132102153325153215021) = box21932_3_gram18_run0 :=
  box21932_3_gram18_run0_eq

private def box21932_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram18_run0 0 0 2 4 (-83294812829021) false).map Grid.toRows)
private def box21932_3_gram18_left : Option (Grid 12) := box21932_3_gram18_leftRows.map Grid.ofRows
private theorem box21932_3_gram18_left_eq : splitChild? row21932Orientation.signs box21932_3_gram18_run0 0 0 2 4 (-83294812829021) false = box21932_3_gram18_left := by decide +kernel

private def box21932_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram18_run0 0 0 2 4 (-83294812829021) true).map Grid.toRows)
private def box21932_3_gram18_right : Option (Grid 12) := box21932_3_gram18_rightRows.map Grid.ofRows
private theorem box21932_3_gram18_right_eq : splitChild? row21932Orientation.signs box21932_3_gram18_run0 0 0 2 4 (-83294812829021) true = box21932_3_gram18_right := by decide +kernel

private def box21932_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram18_left.bind (run row21932Orientation.signs 8 0x94607164614254326172607276424321))).map Grid.toRows)
private def box21932_3_gram19_run0 : Option (Grid 12) := box21932_3_gram19_run0Rows.map Grid.ofRows
private theorem box21932_3_gram19_run0_eq : (box21932_3_gram18_left.bind (run row21932Orientation.signs 8 0x94607164614254326172607276424321)) = box21932_3_gram19_run0 := by decide +kernel

private theorem box21932_3_gram19_run : box21932_3_gram18_left.bind (run row21932Orientation.signs 8 0x94607164614254326172607276424321) = box21932_3_gram19_run0 :=
  box21932_3_gram19_run0_eq

private def box21932_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram19_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box21932_3_gram19_left : Option (Grid 12) := box21932_3_gram19_leftRows.map Grid.ofRows
private theorem box21932_3_gram19_left_eq : splitChild? row21932Orientation.signs box21932_3_gram19_run0 0 0 1 2 (63275064930060) false = box21932_3_gram19_left := by decide +kernel

private def box21932_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram19_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box21932_3_gram19_right : Option (Grid 12) := box21932_3_gram19_rightRows.map Grid.ofRows
private theorem box21932_3_gram19_right_eq : splitChild? row21932Orientation.signs box21932_3_gram19_run0 0 0 1 2 (63275064930060) true = box21932_3_gram19_right := by decide +kernel

private def box21932_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram19_left.bind (run row21932Orientation.signs 32 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321532143215021a960946021303210a586a08686747164215380539043617260726142853284328132803282714351325140516541543154215321432170215021))).map Grid.toRows)
private def box21932_3_gram20_run0 : Option (Grid 12) := box21932_3_gram20_run0Rows.map Grid.ofRows
private theorem box21932_3_gram20_run0_eq : (box21932_3_gram19_left.bind (run row21932Orientation.signs 32 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321532143215021a960946021303210a586a08686747164215380539043617260726142853284328132803282714351325140516541543154215321432170215021)) = box21932_3_gram20_run0 := by decide +kernel

private def box21932_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram20_run0.bind (run row21932Orientation.signs 28 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321))).map Grid.toRows)
private def box21932_3_gram20_run32 : Option (Grid 12) := box21932_3_gram20_run32Rows.map Grid.ofRows
private theorem box21932_3_gram20_run32_eq : (box21932_3_gram20_run0.bind (run row21932Orientation.signs 28 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321)) = box21932_3_gram20_run32 := by decide +kernel

private theorem box21932_3_gram20_run : box21932_3_gram19_left.bind (run row21932Orientation.signs 60 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321532143215021a960946021303210a586a08686747164215380539043617260726142853284328132803282714351325140516541543154215321432170215021) = box21932_3_gram20_run32 :=
  run_from_eq row21932Orientation.signs 32 28 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321532143215021a960946021303210a586a08686747164215380539043617260726142853284328132803282714351325140516541543154215321432170215021 box21932_3_gram20_run0_eq (box21932_3_gram20_run32_eq)

def box21932_3_gram20 : Tree 12 := .close 60 0xa382a3528271a25121503210a5b9a186a9b5a584a2848674a2747164a1548693985395436372617285328432813282714351543154217321532143215021a960946021303210a586a08686747164215380539043617260726142853284328132803282714351325140516541543154215321432170215021
private theorem box21932_3_gram20_checked : box21932_3_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram20_run (by decide +kernel)

private def box21932_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram19_right.bind (run row21932Orientation.signs 13 0x8132827171646172813282717164617271646142532150213210))).map Grid.toRows)
private def box21932_3_gram21_run0 : Option (Grid 12) := box21932_3_gram21_run0Rows.map Grid.ofRows
private theorem box21932_3_gram21_run0_eq : (box21932_3_gram19_right.bind (run row21932Orientation.signs 13 0x8132827171646172813282717164617271646142532150213210)) = box21932_3_gram21_run0 := by decide +kernel

private theorem box21932_3_gram21_run : box21932_3_gram19_right.bind (run row21932Orientation.signs 13 0x8132827171646172813282717164617271646142532150213210) = box21932_3_gram21_run0 :=
  box21932_3_gram21_run0_eq

private def box21932_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram21_run0 0 0 2 4 (-94372570774417) false).map Grid.toRows)
private def box21932_3_gram21_left : Option (Grid 12) := box21932_3_gram21_leftRows.map Grid.ofRows
private theorem box21932_3_gram21_left_eq : splitChild? row21932Orientation.signs box21932_3_gram21_run0 0 0 2 4 (-94372570774417) false = box21932_3_gram21_left := by decide +kernel

private def box21932_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram21_run0 0 0 2 4 (-94372570774417) true).map Grid.toRows)
private def box21932_3_gram21_right : Option (Grid 12) := box21932_3_gram21_rightRows.map Grid.ofRows
private theorem box21932_3_gram21_right_eq : splitChild? row21932Orientation.signs box21932_3_gram21_run0 0 0 2 4 (-94372570774417) true = box21932_3_gram21_right := by decide +kernel

private def box21932_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram21_left.bind (run row21932Orientation.signs 32 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083a74363726172a342853275328132803298718671827173217021976094607164a243914386726172607297627642654261427042813282715421432140219240))).map Grid.toRows)
private def box21932_3_gram22_run0 : Option (Grid 12) := box21932_3_gram22_run0Rows.map Grid.ofRows
private theorem box21932_3_gram22_run0_eq : (box21932_3_gram21_left.bind (run row21932Orientation.signs 32 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083a74363726172a342853275328132803298718671827173217021976094607164a243914386726172607297627642654261427042813282715421432140219240)) = box21932_3_gram22_run0 := by decide +kernel

private def box21932_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram22_run0.bind (run row21932Orientation.signs 32 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083))).map Grid.toRows)
private def box21932_3_gram22_run32 : Option (Grid 12) := box21932_3_gram22_run32Rows.map Grid.ofRows
private theorem box21932_3_gram22_run32_eq : (box21932_3_gram22_run0.bind (run row21932Orientation.signs 32 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083)) = box21932_3_gram22_run32 := by decide +kernel

private def box21932_3_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram22_run32.bind (run row21932Orientation.signs 5 0x32a8a396a296a9b5a674))).map Grid.toRows)
private def box21932_3_gram22_run64 : Option (Grid 12) := box21932_3_gram22_run64Rows.map Grid.ofRows
private theorem box21932_3_gram22_run64_eq : (box21932_3_gram22_run32.bind (run row21932Orientation.signs 5 0x32a8a396a296a9b5a674)) = box21932_3_gram22_run64 := by decide +kernel

private theorem box21932_3_gram22_run : box21932_3_gram21_left.bind (run row21932Orientation.signs 69 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083a74363726172a342853275328132803298718671827173217021976094607164a243914386726172607297627642654261427042813282715421432140219240) = box21932_3_gram22_run64 :=
  run_from_eq row21932Orientation.signs 32 37 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083a74363726172a342853275328132803298718671827173217021976094607164a243914386726172607297627642654261427042813282715421432140219240 box21932_3_gram22_run0_eq (run_from_eq row21932Orientation.signs 32 5 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083 box21932_3_gram22_run32_eq (box21932_3_gram22_run64_eq))

def box21932_3_gram22 : Tree 12 := .close 69 0x32a8a396a296a9b5a674a7539543a3829460924095baa5b9a586a9b5a674a274869392839083a7439543637285328032867195718271732197609460a940a586a086a674716486939083a74363726172a342853275328132803298718671827173217021976094607164a243914386726172607297627642654261427042813282715421432140219240
private theorem box21932_3_gram22_checked : box21932_3_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram22_run (by decide +kernel)

private def box21932_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram21_right.bind (run row21932Orientation.signs 32 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940a586a0868693a7439543637285328132803298718671827165417321976094609510716491439043867260729762764261427042813282714051542143219240))).map Grid.toRows)
private def box21932_3_gram23_run0 : Option (Grid 12) := box21932_3_gram23_run0Rows.map Grid.ofRows
private theorem box21932_3_gram23_run0_eq : (box21932_3_gram21_right.bind (run row21932Orientation.signs 32 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940a586a0868693a7439543637285328132803298718671827165417321976094609510716491439043867260729762764261427042813282714051542143219240)) = box21932_3_gram23_run0 := by decide +kernel

private def box21932_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram23_run0.bind (run row21932Orientation.signs 27 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940))).map Grid.toRows)
private def box21932_3_gram23_run32 : Option (Grid 12) := box21932_3_gram23_run32Rows.map Grid.ofRows
private theorem box21932_3_gram23_run32_eq : (box21932_3_gram23_run0.bind (run row21932Orientation.signs 27 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940)) = box21932_3_gram23_run32 := by decide +kernel

private theorem box21932_3_gram23_run : box21932_3_gram21_right.bind (run row21932Orientation.signs 59 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940a586a0868693a7439543637285328132803298718671827165417321976094609510716491439043867260729762764261427042813282714051542143219240) = box21932_3_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 27 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940a586a0868693a7439543637285328132803298718671827165417321976094609510716491439043867260729762764261427042813282714051542143219240 box21932_3_gram23_run0_eq (box21932_3_gram23_run32_eq)

def box21932_3_gram23 : Tree 12 := .close 59 0xa253a243a3828271a251a5b9a586a186a9b585a4a1548671a94095baa5b9a586a086a9b5a2748532843281328032867182718021a940a586a0868693a7439543637285328132803298718671827165417321976094609510716491439043867260729762764261427042813282714051542143219240
private theorem box21932_3_gram23_checked : box21932_3_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box21932_3_gram23_run (by decide +kernel)

def box21932_3_gram21 : Tree 12 := .split 13 0x8132827171646172813282717164617271646142532150213210 2 4 (-94372570774417) box21932_3_gram22 box21932_3_gram23
private theorem box21932_3_gram21_checked : box21932_3_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram21_run box21932_3_gram21_left_eq box21932_3_gram21_right_eq box21932_3_gram22_checked box21932_3_gram23_checked

def box21932_3_gram19 : Tree 12 := .split 8 0x94607164614254326172607276424321 1 2 (63275064930060) box21932_3_gram20 box21932_3_gram21
private theorem box21932_3_gram19_checked : box21932_3_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box21932_3_gram19_run box21932_3_gram19_left_eq box21932_3_gram19_right_eq box21932_3_gram20_checked box21932_3_gram21_checked

private def box21932_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram18_right.bind (run row21932Orientation.signs 16 0x946090439460716490436142435140519460a264617260727642704254324321))).map Grid.toRows)
private def box21932_3_gram24_run0 : Option (Grid 12) := box21932_3_gram24_run0Rows.map Grid.ofRows
private theorem box21932_3_gram24_run0_eq : (box21932_3_gram18_right.bind (run row21932Orientation.signs 16 0x946090439460716490436142435140519460a264617260727642704254324321)) = box21932_3_gram24_run0 := by decide +kernel

private theorem box21932_3_gram24_run : box21932_3_gram18_right.bind (run row21932Orientation.signs 16 0x946090439460716490436142435140519460a264617260727642704254324321) = box21932_3_gram24_run0 :=
  box21932_3_gram24_run0_eq

private def box21932_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram24_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box21932_3_gram24_left : Option (Grid 12) := box21932_3_gram24_leftRows.map Grid.ofRows
private theorem box21932_3_gram24_left_eq : splitChild? row21932Orientation.signs box21932_3_gram24_run0 0 0 1 2 (63275064930060) false = box21932_3_gram24_left := by decide +kernel

private def box21932_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram24_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box21932_3_gram24_right : Option (Grid 12) := box21932_3_gram24_rightRows.map Grid.ofRows
private theorem box21932_3_gram24_right_eq : splitChild? row21932Orientation.signs box21932_3_gram24_run0 0 0 1 2 (63275064930060) true = box21932_3_gram24_right := by decide +kernel

private def box21932_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram24_left.bind (run row21932Orientation.signs 32 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a1548493985395439043607261428532753284328132827143514051654154315421732153214321702150219460a94021303210a586a0868674716421538053904360726142853284328132803282714351325140516541543154215321432170215021))).map Grid.toRows)
private def box21932_3_gram25_run0 : Option (Grid 12) := box21932_3_gram25_run0Rows.map Grid.ofRows
private theorem box21932_3_gram25_run0_eq : (box21932_3_gram24_left.bind (run row21932Orientation.signs 32 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a1548493985395439043607261428532753284328132827143514051654154315421732153214321702150219460a94021303210a586a0868674716421538053904360726142853284328132803282714351325140516541543154215321432170215021)) = box21932_3_gram25_run0 := by decide +kernel

private def box21932_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram25_run0.bind (run row21932Orientation.signs 32 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a15484939853954390436072614285327532843281328271435140516541543154217321))).map Grid.toRows)
private def box21932_3_gram25_run32 : Option (Grid 12) := box21932_3_gram25_run32Rows.map Grid.ofRows
private theorem box21932_3_gram25_run32_eq : (box21932_3_gram25_run0.bind (run row21932Orientation.signs 32 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a15484939853954390436072614285327532843281328271435140516541543154217321)) = box21932_3_gram25_run32 := by decide +kernel

private def box21932_3_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram25_run32.bind (run row21932Orientation.signs 5 0xa182a14281328271a251))).map Grid.toRows)
private def box21932_3_gram25_run64 : Option (Grid 12) := box21932_3_gram25_run64Rows.map Grid.ofRows
private theorem box21932_3_gram25_run64_eq : (box21932_3_gram25_run32.bind (run row21932Orientation.signs 5 0xa182a14281328271a251)) = box21932_3_gram25_run64 := by decide +kernel

private theorem box21932_3_gram25_run : box21932_3_gram24_left.bind (run row21932Orientation.signs 69 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a1548493985395439043607261428532753284328132827143514051654154315421732153214321702150219460a94021303210a586a0868674716421538053904360726142853284328132803282714351325140516541543154215321432170215021) = box21932_3_gram25_run64 :=
  run_from_eq row21932Orientation.signs 32 37 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a1548493985395439043607261428532753284328132827143514051654154315421732153214321702150219460a94021303210a586a0868674716421538053904360726142853284328132803282714351325140516541543154215321432170215021 box21932_3_gram25_run0_eq (run_from_eq row21932Orientation.signs 32 5 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a15484939853954390436072614285327532843281328271435140516541543154217321 box21932_3_gram25_run32_eq (box21932_3_gram25_run64_eq))

def box21932_3_gram25 : Tree 12 := .close 69 0xa182a14281328271a251425154909460215095baa5b9a586a186a9b58675a584a28486747164a1548493985395439043607261428532753284328132827143514051654154315421732153214321702150219460a94021303210a586a0868674716421538053904360726142853284328132803282714351325140516541543154215321432170215021
private theorem box21932_3_gram25_checked : box21932_3_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram25_run (by decide +kernel)

private def box21932_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram24_right.bind (run row21932Orientation.signs 14 0x80328271946071649043614285328271405154215321432150213210))).map Grid.toRows)
private def box21932_3_gram26_run0 : Option (Grid 12) := box21932_3_gram26_run0Rows.map Grid.ofRows
private theorem box21932_3_gram26_run0_eq : (box21932_3_gram24_right.bind (run row21932Orientation.signs 14 0x80328271946071649043614285328271405154215321432150213210)) = box21932_3_gram26_run0 := by decide +kernel

private theorem box21932_3_gram26_run : box21932_3_gram24_right.bind (run row21932Orientation.signs 14 0x80328271946071649043614285328271405154215321432150213210) = box21932_3_gram26_run0 :=
  box21932_3_gram26_run0_eq

private def box21932_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram26_run0 0 0 2 4 (-72217054883625) false).map Grid.toRows)
private def box21932_3_gram26_left : Option (Grid 12) := box21932_3_gram26_leftRows.map Grid.ofRows
private theorem box21932_3_gram26_left_eq : splitChild? row21932Orientation.signs box21932_3_gram26_run0 0 0 2 4 (-72217054883625) false = box21932_3_gram26_left := by decide +kernel

private def box21932_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_3_gram26_run0 0 0 2 4 (-72217054883625) true).map Grid.toRows)
private def box21932_3_gram26_right : Option (Grid 12) := box21932_3_gram26_rightRows.map Grid.ofRows
private theorem box21932_3_gram26_right_eq : splitChild? row21932Orientation.signs box21932_3_gram26_run0 0 0 2 4 (-72217054883625) true = box21932_3_gram26_right := by decide +kernel

private def box21932_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram26_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a05195baa5b9a586a186a9b59543853282719460a9409510a586a08686749043853284328132867182716541946086747164a15491437642614260428432405154214321))).map Grid.toRows)
private def box21932_3_gram27_run0 : Option (Grid 12) := box21932_3_gram27_run0Rows.map Grid.ofRows
private theorem box21932_3_gram27_run0_eq : (box21932_3_gram26_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a05195baa5b9a586a186a9b59543853282719460a9409510a586a08686749043853284328132867182716541946086747164a15491437642614260428432405154214321)) = box21932_3_gram27_run0 := by decide +kernel

private def box21932_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram27_run0.bind (run row21932Orientation.signs 5 0xa096a9b5a054a05195ba))).map Grid.toRows)
private def box21932_3_gram27_run32 : Option (Grid 12) := box21932_3_gram27_run32Rows.map Grid.ofRows
private theorem box21932_3_gram27_run32_eq : (box21932_3_gram27_run0.bind (run row21932Orientation.signs 5 0xa096a9b5a054a05195ba)) = box21932_3_gram27_run32 := by decide +kernel

private theorem box21932_3_gram27_run : box21932_3_gram26_left.bind (run row21932Orientation.signs 37 0xa096a9b5a054a05195baa5b9a586a186a9b59543853282719460a9409510a586a08686749043853284328132867182716541946086747164a15491437642614260428432405154214321) = box21932_3_gram27_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0xa096a9b5a054a05195baa5b9a586a186a9b59543853282719460a9409510a586a08686749043853284328132867182716541946086747164a15491437642614260428432405154214321 box21932_3_gram27_run0_eq (box21932_3_gram27_run32_eq)

def box21932_3_gram27 : Tree 12 := .close 37 0xa096a9b5a054a05195baa5b9a586a186a9b59543853282719460a9409510a586a08686749043853284328132867182716541946086747164a15491437642614260428432405154214321
private theorem box21932_3_gram27_checked : box21932_3_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_3_gram27_run (by decide +kernel)

private def box21932_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram26_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a06595439460a94095baa5b9a586a9b5a06586749543904385328432827165419460a9409510a586a08686747164914390436072764261427042843254324051654154214321))).map Grid.toRows)
private def box21932_3_gram28_run0 : Option (Grid 12) := box21932_3_gram28_run0Rows.map Grid.ofRows
private theorem box21932_3_gram28_run0_eq : (box21932_3_gram26_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a06595439460a94095baa5b9a586a9b5a06586749543904385328432827165419460a9409510a586a08686747164914390436072764261427042843254324051654154214321)) = box21932_3_gram28_run0 := by decide +kernel

private def box21932_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_3_gram28_run0.bind (run row21932Orientation.signs 6 0x40a9a096a9b5a06595439460))).map Grid.toRows)
private def box21932_3_gram28_run32 : Option (Grid 12) := box21932_3_gram28_run32Rows.map Grid.ofRows
private theorem box21932_3_gram28_run32_eq : (box21932_3_gram28_run0.bind (run row21932Orientation.signs 6 0x40a9a096a9b5a06595439460)) = box21932_3_gram28_run32 := by decide +kernel

private theorem box21932_3_gram28_run : box21932_3_gram26_right.bind (run row21932Orientation.signs 38 0x40a9a096a9b5a06595439460a94095baa5b9a586a9b5a06586749543904385328432827165419460a9409510a586a08686747164914390436072764261427042843254324051654154214321) = box21932_3_gram28_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0x40a9a096a9b5a06595439460a94095baa5b9a586a9b5a06586749543904385328432827165419460a9409510a586a08686747164914390436072764261427042843254324051654154214321 box21932_3_gram28_run0_eq (box21932_3_gram28_run32_eq)

def box21932_3_gram28 : Tree 12 := .close 38 0x40a9a096a9b5a06595439460a94095baa5b9a586a9b5a06586749543904385328432827165419460a9409510a586a08686747164914390436072764261427042843254324051654154214321
private theorem box21932_3_gram28_checked : box21932_3_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box21932_3_gram28_run (by decide +kernel)

def box21932_3_gram26 : Tree 12 := .split 14 0x80328271946071649043614285328271405154215321432150213210 2 4 (-72217054883625) box21932_3_gram27 box21932_3_gram28
private theorem box21932_3_gram26_checked : box21932_3_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram26_run box21932_3_gram26_left_eq box21932_3_gram26_right_eq box21932_3_gram27_checked box21932_3_gram28_checked

def box21932_3_gram24 : Tree 12 := .split 16 0x946090439460716490436142435140519460a264617260727642704254324321 1 2 (63275064930060) box21932_3_gram25 box21932_3_gram26
private theorem box21932_3_gram24_checked : box21932_3_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box21932_3_gram24_run box21932_3_gram24_left_eq box21932_3_gram24_right_eq box21932_3_gram25_checked box21932_3_gram26_checked

def box21932_3_gram18 : Tree 12 := .split 15 0x321021537051532132102153321021534372532132102153325153215021 2 4 (-83294812829021) box21932_3_gram19 box21932_3_gram24
theorem box21932_3_gram18_checked : box21932_3_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box21932_3_gram18_run box21932_3_gram18_left_eq box21932_3_gram18_right_eq box21932_3_gram19_checked box21932_3_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
