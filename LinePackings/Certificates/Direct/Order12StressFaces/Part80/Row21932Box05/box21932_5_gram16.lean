module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box05.Bounds

/-! # Gram checks for row 21932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram15_left.bind (run row21932Orientation.signs 11 0x21534372321021535321321021533251705153215021))).map Grid.toRows)
private def box21932_5_gram16_run0 : Option (Grid 12) := box21932_5_gram16_run0Rows.map Grid.ofRows
private theorem box21932_5_gram16_run0_eq : (box21932_5_gram15_left.bind (run row21932Orientation.signs 11 0x21534372321021535321321021533251705153215021)) = box21932_5_gram16_run0 := by decide +kernel

private theorem box21932_5_gram16_run : box21932_5_gram15_left.bind (run row21932Orientation.signs 11 0x21534372321021535321321021533251705153215021) = box21932_5_gram16_run0 :=
  box21932_5_gram16_run0_eq

private def box21932_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram16_run0 0 0 2 4 (-84269260059135) false).map Grid.toRows)
private def box21932_5_gram16_left : Option (Grid 12) := box21932_5_gram16_leftRows.map Grid.ofRows
private theorem box21932_5_gram16_left_eq : splitChild? row21932Orientation.signs box21932_5_gram16_run0 0 0 2 4 (-84269260059135) false = box21932_5_gram16_left := by decide +kernel

private def box21932_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram16_run0 0 0 2 4 (-84269260059135) true).map Grid.toRows)
private def box21932_5_gram16_right : Option (Grid 12) := box21932_5_gram16_rightRows.map Grid.ofRows
private theorem box21932_5_gram16_right_eq : splitChild? row21932Orientation.signs box21932_5_gram16_run0 0 0 2 4 (-84269260059135) true = box21932_5_gram16_right := by decide +kernel

private def box21932_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram16_left.bind (run row21932Orientation.signs 5 0x60727642704254324321))).map Grid.toRows)
private def box21932_5_gram17_run0 : Option (Grid 12) := box21932_5_gram17_run0Rows.map Grid.ofRows
private theorem box21932_5_gram17_run0_eq : (box21932_5_gram16_left.bind (run row21932Orientation.signs 5 0x60727642704254324321)) = box21932_5_gram17_run0 := by decide +kernel

private theorem box21932_5_gram17_run : box21932_5_gram16_left.bind (run row21932Orientation.signs 5 0x60727642704254324321) = box21932_5_gram17_run0 :=
  box21932_5_gram17_run0_eq

private def box21932_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram17_run0 0 0 1 2 (64930738573618) false).map Grid.toRows)
private def box21932_5_gram17_left : Option (Grid 12) := box21932_5_gram17_leftRows.map Grid.ofRows
private theorem box21932_5_gram17_left_eq : splitChild? row21932Orientation.signs box21932_5_gram17_run0 0 0 1 2 (64930738573618) false = box21932_5_gram17_left := by decide +kernel

private def box21932_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram17_run0 0 0 1 2 (64930738573618) true).map Grid.toRows)
private def box21932_5_gram17_right : Option (Grid 12) := box21932_5_gram17_rightRows.map Grid.ofRows
private theorem box21932_5_gram17_right_eq : splitChild? row21932Orientation.signs box21932_5_gram17_run0 0 0 1 2 (64930738573618) true = box21932_5_gram17_right := by decide +kernel

private def box21932_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram17_left.bind (run row21932Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21932_5_gram18_run0 : Option (Grid 12) := box21932_5_gram18_run0Rows.map Grid.ofRows
private theorem box21932_5_gram18_run0_eq : (box21932_5_gram17_left.bind (run row21932Orientation.signs 5 0x50212150502121303251)) = box21932_5_gram18_run0 := by decide +kernel

private theorem box21932_5_gram18_run : box21932_5_gram17_left.bind (run row21932Orientation.signs 5 0x50212150502121303251) = box21932_5_gram18_run0 :=
  box21932_5_gram18_run0_eq

def box21932_5_gram18 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21932_5_gram18_checked : box21932_5_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram18_run (by decide +kernel)

private def box21932_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram17_right.bind (run row21932Orientation.signs 5 0x61729460502140213210))).map Grid.toRows)
private def box21932_5_gram19_run0 : Option (Grid 12) := box21932_5_gram19_run0Rows.map Grid.ofRows
private theorem box21932_5_gram19_run0_eq : (box21932_5_gram17_right.bind (run row21932Orientation.signs 5 0x61729460502140213210)) = box21932_5_gram19_run0 := by decide +kernel

private theorem box21932_5_gram19_run : box21932_5_gram17_right.bind (run row21932Orientation.signs 5 0x61729460502140213210) = box21932_5_gram19_run0 :=
  box21932_5_gram19_run0_eq

private def box21932_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram19_run0 0 0 2 4 (-95150211029376) false).map Grid.toRows)
private def box21932_5_gram19_left : Option (Grid 12) := box21932_5_gram19_leftRows.map Grid.ofRows
private theorem box21932_5_gram19_left_eq : splitChild? row21932Orientation.signs box21932_5_gram19_run0 0 0 2 4 (-95150211029376) false = box21932_5_gram19_left := by decide +kernel

private def box21932_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram19_run0 0 0 2 4 (-95150211029376) true).map Grid.toRows)
private def box21932_5_gram19_right : Option (Grid 12) := box21932_5_gram19_rightRows.map Grid.ofRows
private theorem box21932_5_gram19_right_eq : splitChild? row21932Orientation.signs box21932_5_gram19_run0 0 0 2 4 (-95150211029376) true = box21932_5_gram19_right := by decide +kernel

private def box21932_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram19_left.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283a74361729762813298718271716492836172976275328132987182717321813282719764926471649163a243924360727642a342634261427042542143214021))).map Grid.toRows)
private def box21932_5_gram20_run0 : Option (Grid 12) := box21932_5_gram20_run0Rows.map Grid.ofRows
private theorem box21932_5_gram20_run0_eq : (box21932_5_gram19_left.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283a74361729762813298718271716492836172976275328132987182717321813282719764926471649163a243924360727642a342634261427042542143214021)) = box21932_5_gram20_run0 := by decide +kernel

private def box21932_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram20_run0.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283))).map Grid.toRows)
private def box21932_5_gram20_run32 : Option (Grid 12) := box21932_5_gram20_run32Rows.map Grid.ofRows
private theorem box21932_5_gram20_run32_eq : (box21932_5_gram20_run0.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283)) = box21932_5_gram20_run32 := by decide +kernel

private def box21932_5_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram20_run32.bind (run row21932Orientation.signs 30 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a53281328032))).map Grid.toRows)
private def box21932_5_gram20_run64 : Option (Grid 12) := box21932_5_gram20_run64Rows.map Grid.ofRows
private theorem box21932_5_gram20_run64_eq : (box21932_5_gram20_run32.bind (run row21932Orientation.signs 30 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a53281328032)) = box21932_5_gram20_run64 := by decide +kernel

private theorem box21932_5_gram20_run : box21932_5_gram19_left.bind (run row21932Orientation.signs 94 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283a74361729762813298718271716492836172976275328132987182717321813282719764926471649163a243924360727642a342634261427042542143214021) = box21932_5_gram20_run64 :=
  run_from_eq row21932Orientation.signs 32 62 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283a74361729762813298718271716492836172976275328132987182717321813282719764926471649163a243924360727642a342634261427042542143214021 box21932_5_gram20_run0_eq (run_from_eq row21932Orientation.signs 32 30 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283 box21932_5_gram20_run32_eq (box21932_5_gram20_run64_eq))

private def box21932_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram20_run64 0 0 1 2 (72689605611208) false).map Grid.toRows)
private def box21932_5_gram20_left : Option (Grid 12) := box21932_5_gram20_leftRows.map Grid.ofRows
private theorem box21932_5_gram20_left_eq : splitChild? row21932Orientation.signs box21932_5_gram20_run64 0 0 1 2 (72689605611208) false = box21932_5_gram20_left := by decide +kernel

private def box21932_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram20_run64 0 0 1 2 (72689605611208) true).map Grid.toRows)
private def box21932_5_gram20_right : Option (Grid 12) := box21932_5_gram20_rightRows.map Grid.ofRows
private theorem box21932_5_gram20_right_eq : splitChild? row21932Orientation.signs box21932_5_gram20_run64 0 0 1 2 (72689605611208) true = box21932_5_gram20_right := by decide +kernel

private def box21932_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram20_left.bind (run row21932Orientation.signs 23 0xa9b5a96095baa5b9a586a086a9b5a674a574a7439543904365728532753280328271654154217321532143213210))).map Grid.toRows)
private def box21932_5_gram21_run0 : Option (Grid 12) := box21932_5_gram21_run0Rows.map Grid.ofRows
private theorem box21932_5_gram21_run0_eq : (box21932_5_gram20_left.bind (run row21932Orientation.signs 23 0xa9b5a96095baa5b9a586a086a9b5a674a574a7439543904365728532753280328271654154217321532143213210)) = box21932_5_gram21_run0 := by decide +kernel

private theorem box21932_5_gram21_run : box21932_5_gram20_left.bind (run row21932Orientation.signs 23 0xa9b5a96095baa5b9a586a086a9b5a674a574a7439543904365728532753280328271654154217321532143213210) = box21932_5_gram21_run0 :=
  box21932_5_gram21_run0_eq

def box21932_5_gram21 : Tree 12 := .close 23 0xa9b5a96095baa5b9a586a086a9b5a674a574a7439543904365728532753280328271654154217321532143213210
private theorem box21932_5_gram21_checked : box21932_5_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram21_run (by decide +kernel)

private def box21932_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram20_right.bind (run row21932Orientation.signs 32 0xa9b595739762978198717321a960924095baa5b9a587a086a9b5a674a5747164869392839083a74395439143637261428532753281328032867195718271403175215421732153214321a96094603210))).map Grid.toRows)
private def box21932_5_gram22_run0 : Option (Grid 12) := box21932_5_gram22_run0Rows.map Grid.ofRows
private theorem box21932_5_gram22_run0_eq : (box21932_5_gram20_right.bind (run row21932Orientation.signs 32 0xa9b595739762978198717321a960924095baa5b9a587a086a9b5a674a5747164869392839083a74395439143637261428532753281328032867195718271403175215421732153214321a96094603210)) = box21932_5_gram22_run0 := by decide +kernel

private def box21932_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram22_run0.bind (run row21932Orientation.signs 8 0xa9b595739762978198717321a9609240))).map Grid.toRows)
private def box21932_5_gram22_run32 : Option (Grid 12) := box21932_5_gram22_run32Rows.map Grid.ofRows
private theorem box21932_5_gram22_run32_eq : (box21932_5_gram22_run0.bind (run row21932Orientation.signs 8 0xa9b595739762978198717321a9609240)) = box21932_5_gram22_run32 := by decide +kernel

private theorem box21932_5_gram22_run : box21932_5_gram20_right.bind (run row21932Orientation.signs 40 0xa9b595739762978198717321a960924095baa5b9a587a086a9b5a674a5747164869392839083a74395439143637261428532753281328032867195718271403175215421732153214321a96094603210) = box21932_5_gram22_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa9b595739762978198717321a960924095baa5b9a587a086a9b5a674a5747164869392839083a74395439143637261428532753281328032867195718271403175215421732153214321a96094603210 box21932_5_gram22_run0_eq (box21932_5_gram22_run32_eq)

def box21932_5_gram22 : Tree 12 := .close 40 0xa9b595739762978198717321a960924095baa5b9a587a086a9b5a674a5747164869392839083a74395439143637261428532753281328032867195718271403175215421732153214321a96094603210
private theorem box21932_5_gram22_checked : box21932_5_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram22_run (by decide +kernel)

def box21932_5_gram20 : Tree 12 := .split 94 0xa5b9a086a9b5908395439762a532813280328671957182718021a96094609260a5b9a086a9b5a674a27492839083a7439543a3829762a5328132803286719571827173218021a9609460a086a674a2747164869392839083a743a382637261729762a04281328032987186718271732180219260a274716486939283a74361729762813298718271716492836172976275328132987182717321813282719764926471649163a243924360727642a342634261427042542143214021 1 2 (72689605611208) box21932_5_gram21 box21932_5_gram22
private theorem box21932_5_gram20_checked : box21932_5_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram20_run box21932_5_gram20_left_eq box21932_5_gram20_right_eq box21932_5_gram21_checked box21932_5_gram22_checked

private def box21932_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram19_right.bind (run row21932Orientation.signs 32 0xa586a0868532813286718271802181328271813282718132827186936372a04281329871827165417321976094609510a274716491439043607297627642614270424051542143219240))).map Grid.toRows)
private def box21932_5_gram23_run0 : Option (Grid 12) := box21932_5_gram23_run0Rows.map Grid.ofRows
private theorem box21932_5_gram23_run0_eq : (box21932_5_gram19_right.bind (run row21932Orientation.signs 32 0xa586a0868532813286718271802181328271813282718132827186936372a04281329871827165417321976094609510a274716491439043607297627642614270424051542143219240)) = box21932_5_gram23_run0 := by decide +kernel

private def box21932_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram23_run0.bind (run row21932Orientation.signs 5 0xa586a086853281328671))).map Grid.toRows)
private def box21932_5_gram23_run32 : Option (Grid 12) := box21932_5_gram23_run32Rows.map Grid.ofRows
private theorem box21932_5_gram23_run32_eq : (box21932_5_gram23_run0.bind (run row21932Orientation.signs 5 0xa586a086853281328671)) = box21932_5_gram23_run32 := by decide +kernel

private theorem box21932_5_gram23_run : box21932_5_gram19_right.bind (run row21932Orientation.signs 37 0xa586a0868532813286718271802181328271813282718132827186936372a04281329871827165417321976094609510a274716491439043607297627642614270424051542143219240) = box21932_5_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0xa586a0868532813286718271802181328271813282718132827186936372a04281329871827165417321976094609510a274716491439043607297627642614270424051542143219240 box21932_5_gram23_run0_eq (box21932_5_gram23_run32_eq)

private def box21932_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram23_run32 0 0 1 2 (72689605611208) false).map Grid.toRows)
private def box21932_5_gram23_left : Option (Grid 12) := box21932_5_gram23_leftRows.map Grid.ofRows
private theorem box21932_5_gram23_left_eq : splitChild? row21932Orientation.signs box21932_5_gram23_run32 0 0 1 2 (72689605611208) false = box21932_5_gram23_left := by decide +kernel

private def box21932_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram23_run32 0 0 1 2 (72689605611208) true).map Grid.toRows)
private def box21932_5_gram23_right : Option (Grid 12) := box21932_5_gram23_rightRows.map Grid.ofRows
private theorem box21932_5_gram23_right_eq : splitChild? row21932Orientation.signs box21932_5_gram23_run32 0 0 1 2 (72689605611208) true = box21932_5_gram23_right := by decide +kernel

private def box21932_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram23_left.bind (run row21932Orientation.signs 21 0x84a585a4a584853284328271a5b9a9b5a5847164954361428532843281328271542153214321a9603210))).map Grid.toRows)
private def box21932_5_gram24_run0 : Option (Grid 12) := box21932_5_gram24_run0Rows.map Grid.ofRows
private theorem box21932_5_gram24_run0_eq : (box21932_5_gram23_left.bind (run row21932Orientation.signs 21 0x84a585a4a584853284328271a5b9a9b5a5847164954361428532843281328271542153214321a9603210)) = box21932_5_gram24_run0 := by decide +kernel

private theorem box21932_5_gram24_run : box21932_5_gram23_left.bind (run row21932Orientation.signs 21 0x84a585a4a584853284328271a5b9a9b5a5847164954361428532843281328271542153214321a9603210) = box21932_5_gram24_run0 :=
  box21932_5_gram24_run0_eq

def box21932_5_gram24 : Tree 12 := .close 21 0x84a585a4a584853284328271a5b9a9b5a5847164954361428532843281328271542153214321a9603210
private theorem box21932_5_gram24_checked : box21932_5_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram24_run (by decide +kernel)

private def box21932_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram23_right.bind (run row21932Orientation.signs 32 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095baa5b9a587a086a9b5a584a67471648693a743954390436372607273426142704285327532843281328032987186718271542173215321432150214021a9603210))).map Grid.toRows)
private def box21932_5_gram25_run0 : Option (Grid 12) := box21932_5_gram25_run0Rows.map Grid.ofRows
private theorem box21932_5_gram25_run0_eq : (box21932_5_gram23_right.bind (run row21932Orientation.signs 32 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095baa5b9a587a086a9b5a584a67471648693a743954390436372607273426142704285327532843281328032987186718271542173215321432150214021a9603210)) = box21932_5_gram25_run0 := by decide +kernel

private def box21932_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram25_run0.bind (run row21932Orientation.signs 32 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095ba))).map Grid.toRows)
private def box21932_5_gram25_run32 : Option (Grid 12) := box21932_5_gram25_run32Rows.map Grid.ofRows
private theorem box21932_5_gram25_run32_eq : (box21932_5_gram25_run0.bind (run row21932Orientation.signs 32 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095ba)) = box21932_5_gram25_run32 := by decide +kernel

private theorem box21932_5_gram25_run : box21932_5_gram23_right.bind (run row21932Orientation.signs 64 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095baa5b9a587a086a9b5a584a67471648693a743954390436372607273426142704285327532843281328032987186718271542173215321432150214021a9603210) = box21932_5_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 32 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095baa5b9a587a086a9b5a584a67471648693a743954390436372607273426142704285327532843281328032987186718271542173215321432150214021a9603210 box21932_5_gram25_run0_eq (box21932_5_gram25_run32_eq)

def box21932_5_gram25 : Tree 12 := .close 64 0xa182a15281328271a251a54154909460945095baa5b9a587a186a9b5a784a584a674a274a154a7439543904385327532843281328671827173219460a94095baa5b9a587a086a9b5a584a67471648693a743954390436372607273426142704285327532843281328032987186718271542173215321432150214021a9603210
private theorem box21932_5_gram25_checked : box21932_5_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram25_run (by decide +kernel)

def box21932_5_gram23 : Tree 12 := .split 37 0xa586a0868532813286718271802181328271813282718132827186936372a04281329871827165417321976094609510a274716491439043607297627642614270424051542143219240 1 2 (72689605611208) box21932_5_gram24 box21932_5_gram25
private theorem box21932_5_gram23_checked : box21932_5_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram23_run box21932_5_gram23_left_eq box21932_5_gram23_right_eq box21932_5_gram24_checked box21932_5_gram25_checked

def box21932_5_gram19 : Tree 12 := .split 5 0x61729460502140213210 2 4 (-95150211029376) box21932_5_gram20 box21932_5_gram23
private theorem box21932_5_gram19_checked : box21932_5_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram19_run box21932_5_gram19_left_eq box21932_5_gram19_right_eq box21932_5_gram20_checked box21932_5_gram23_checked

def box21932_5_gram17 : Tree 12 := .split 5 0x60727642704254324321 1 2 (64930738573618) box21932_5_gram18 box21932_5_gram19
private theorem box21932_5_gram17_checked : box21932_5_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram17_run box21932_5_gram17_left_eq box21932_5_gram17_right_eq box21932_5_gram18_checked box21932_5_gram19_checked

private def box21932_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram16_right.bind (run row21932Orientation.signs 6 0x617260727642704254324321))).map Grid.toRows)
private def box21932_5_gram26_run0 : Option (Grid 12) := box21932_5_gram26_run0Rows.map Grid.ofRows
private theorem box21932_5_gram26_run0_eq : (box21932_5_gram16_right.bind (run row21932Orientation.signs 6 0x617260727642704254324321)) = box21932_5_gram26_run0 := by decide +kernel

private theorem box21932_5_gram26_run : box21932_5_gram16_right.bind (run row21932Orientation.signs 6 0x617260727642704254324321) = box21932_5_gram26_run0 :=
  box21932_5_gram26_run0_eq

private def box21932_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram26_run0 0 0 1 2 (64930738573618) false).map Grid.toRows)
private def box21932_5_gram26_left : Option (Grid 12) := box21932_5_gram26_leftRows.map Grid.ofRows
private theorem box21932_5_gram26_left_eq : splitChild? row21932Orientation.signs box21932_5_gram26_run0 0 0 1 2 (64930738573618) false = box21932_5_gram26_left := by decide +kernel

private def box21932_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram26_run0 0 0 1 2 (64930738573618) true).map Grid.toRows)
private def box21932_5_gram26_right : Option (Grid 12) := box21932_5_gram26_rightRows.map Grid.ofRows
private theorem box21932_5_gram26_right_eq : splitChild? row21932Orientation.signs box21932_5_gram26_run0 0 0 1 2 (64930738573618) true = box21932_5_gram26_right := by decide +kernel

private def box21932_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram26_left.bind (run row21932Orientation.signs 5 0x50212150502121303251))).map Grid.toRows)
private def box21932_5_gram27_run0 : Option (Grid 12) := box21932_5_gram27_run0Rows.map Grid.ofRows
private theorem box21932_5_gram27_run0_eq : (box21932_5_gram26_left.bind (run row21932Orientation.signs 5 0x50212150502121303251)) = box21932_5_gram27_run0 := by decide +kernel

private theorem box21932_5_gram27_run : box21932_5_gram26_left.bind (run row21932Orientation.signs 5 0x50212150502121303251) = box21932_5_gram27_run0 :=
  box21932_5_gram27_run0_eq

def box21932_5_gram27 : Tree 12 := .close 5 0x50212150502121303251
private theorem box21932_5_gram27_checked : box21932_5_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram27_run (by decide +kernel)

private def box21932_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram26_right.bind (run row21932Orientation.signs 11 0x94609043946082714051542173215321432150213210))).map Grid.toRows)
private def box21932_5_gram28_run0 : Option (Grid 12) := box21932_5_gram28_run0Rows.map Grid.ofRows
private theorem box21932_5_gram28_run0_eq : (box21932_5_gram26_right.bind (run row21932Orientation.signs 11 0x94609043946082714051542173215321432150213210)) = box21932_5_gram28_run0 := by decide +kernel

private theorem box21932_5_gram28_run : box21932_5_gram26_right.bind (run row21932Orientation.signs 11 0x94609043946082714051542173215321432150213210) = box21932_5_gram28_run0 :=
  box21932_5_gram28_run0_eq

private def box21932_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram28_run0 0 0 2 4 (-73388309088894) false).map Grid.toRows)
private def box21932_5_gram28_left : Option (Grid 12) := box21932_5_gram28_leftRows.map Grid.ofRows
private theorem box21932_5_gram28_left_eq : splitChild? row21932Orientation.signs box21932_5_gram28_run0 0 0 2 4 (-73388309088894) false = box21932_5_gram28_left := by decide +kernel

private def box21932_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram28_run0 0 0 2 4 (-73388309088894) true).map Grid.toRows)
private def box21932_5_gram28_right : Option (Grid 12) := box21932_5_gram28_rightRows.map Grid.ofRows
private theorem box21932_5_gram28_right_eq : splitChild? row21932Orientation.signs box21932_5_gram28_run0 0 0 2 4 (-73388309088894) true = box21932_5_gram28_right := by decide +kernel

private def box21932_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram28_left.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a065867495438532843281328671827194609510a586a08686748493914390438532843281328032987186718271654194607164a06491438672607297627642614270424051542143219240))).map Grid.toRows)
private def box21932_5_gram29_run0 : Option (Grid 12) := box21932_5_gram29_run0Rows.map Grid.ofRows
private theorem box21932_5_gram29_run0_eq : (box21932_5_gram28_left.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a065867495438532843281328671827194609510a586a08686748493914390438532843281328032987186718271654194607164a06491438672607297627642614270424051542143219240)) = box21932_5_gram29_run0 := by decide +kernel

private def box21932_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram29_run0.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a06586749543853284328132))).map Grid.toRows)
private def box21932_5_gram29_run32 : Option (Grid 12) := box21932_5_gram29_run32Rows.map Grid.ofRows
private theorem box21932_5_gram29_run32_eq : (box21932_5_gram29_run0.bind (run row21932Orientation.signs 32 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a06586749543853284328132)) = box21932_5_gram29_run32 := by decide +kernel

private def box21932_5_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram29_run32.bind (run row21932Orientation.signs 14 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065))).map Grid.toRows)
private def box21932_5_gram29_run64 : Option (Grid 12) := box21932_5_gram29_run64Rows.map Grid.ofRows
private theorem box21932_5_gram29_run64_eq : (box21932_5_gram29_run32.bind (run row21932Orientation.signs 14 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065)) = box21932_5_gram29_run64 := by decide +kernel

private theorem box21932_5_gram29_run : box21932_5_gram28_left.bind (run row21932Orientation.signs 78 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a065867495438532843281328671827194609510a586a08686748493914390438532843281328032987186718271654194607164a06491438672607297627642614270424051542143219240) = box21932_5_gram29_run64 :=
  run_from_eq row21932Orientation.signs 32 46 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a065867495438532843281328671827194609510a586a08686748493914390438532843281328032987186718271654194607164a06491438672607297627642614270424051542143219240 box21932_5_gram29_run0_eq (run_from_eq row21932Orientation.signs 32 14 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a06586749543853284328132 box21932_5_gram29_run32_eq (box21932_5_gram29_run64_eq))

private def box21932_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram29_run64 0 0 1 2 (72689605611208) false).map Grid.toRows)
private def box21932_5_gram29_left : Option (Grid 12) := box21932_5_gram29_leftRows.map Grid.ofRows
private theorem box21932_5_gram29_left_eq : splitChild? row21932Orientation.signs box21932_5_gram29_run64 0 0 1 2 (72689605611208) false = box21932_5_gram29_left := by decide +kernel

private def box21932_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram29_run64 0 0 1 2 (72689605611208) true).map Grid.toRows)
private def box21932_5_gram29_right : Option (Grid 12) := box21932_5_gram29_rightRows.map Grid.ofRows
private theorem box21932_5_gram29_right_eq : splitChild? row21932Orientation.signs box21932_5_gram29_run64 0 0 1 2 (72689605611208) true = box21932_5_gram29_right := by decide +kernel

private def box21932_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram29_left.bind (run row21932Orientation.signs 28 0xa543a382a3528271a251a5b9a586a186a9b5a584a2848674a2747164a15484939543614285328432813282716541542153214321a9403210))).map Grid.toRows)
private def box21932_5_gram30_run0 : Option (Grid 12) := box21932_5_gram30_run0Rows.map Grid.ofRows
private theorem box21932_5_gram30_run0_eq : (box21932_5_gram29_left.bind (run row21932Orientation.signs 28 0xa543a382a3528271a251a5b9a586a186a9b5a584a2848674a2747164a15484939543614285328432813282716541542153214321a9403210)) = box21932_5_gram30_run0 := by decide +kernel

private theorem box21932_5_gram30_run : box21932_5_gram29_left.bind (run row21932Orientation.signs 28 0xa543a382a3528271a251a5b9a586a186a9b5a584a2848674a2747164a15484939543614285328432813282716541542153214321a9403210) = box21932_5_gram30_run0 :=
  box21932_5_gram30_run0_eq

def box21932_5_gram30 : Tree 12 := .close 28 0xa543a382a3528271a251a5b9a586a186a9b5a584a2848674a2747164a15484939543614285328432813282716541542153214321a9403210
private theorem box21932_5_gram30_checked : box21932_5_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_5_gram30_run (by decide +kernel)

private def box21932_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram29_right.bind (run row21932Orientation.signs 21 0xa096a9b5a054904395baa5b9a586a9b5a5848674954385328432827140516541542153214321a9403210))).map Grid.toRows)
private def box21932_5_gram31_run0 : Option (Grid 12) := box21932_5_gram31_run0Rows.map Grid.ofRows
private theorem box21932_5_gram31_run0_eq : (box21932_5_gram29_right.bind (run row21932Orientation.signs 21 0xa096a9b5a054904395baa5b9a586a9b5a5848674954385328432827140516541542153214321a9403210)) = box21932_5_gram31_run0 := by decide +kernel

private theorem box21932_5_gram31_run : box21932_5_gram29_right.bind (run row21932Orientation.signs 21 0xa096a9b5a054904395baa5b9a586a9b5a5848674954385328432827140516541542153214321a9403210) = box21932_5_gram31_run0 :=
  box21932_5_gram31_run0_eq

def box21932_5_gram31 : Tree 12 := .close 21 0xa096a9b5a054904395baa5b9a586a9b5a5848674954385328432827140516541542153214321a9403210
private theorem box21932_5_gram31_checked : box21932_5_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram31_run (by decide +kernel)

def box21932_5_gram29 : Tree 12 := .split 78 0xa5b9a086a9b5a0658674843286718271a940a5b9a586a086a9b5a065867485328432813286718271a940a5b9a586a086a9b5a0658674853284328132a940a5b9a586a086a9b586718271a940a586a086a065867495438532843281328671827194609510a586a08686748493914390438532843281328032987186718271654194607164a06491438672607297627642614270424051542143219240 1 2 (72689605611208) box21932_5_gram30 box21932_5_gram31
private theorem box21932_5_gram29_checked : box21932_5_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram29_run box21932_5_gram29_left_eq box21932_5_gram29_right_eq box21932_5_gram30_checked box21932_5_gram31_checked

private def box21932_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram28_right.bind (run row21932Orientation.signs 32 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586a0868674914390439762853275328432813280328671827140516541946092408674a2647164a064924390436072764273426142704284325432405154214321))).map Grid.toRows)
private def box21932_5_gram32_run0 : Option (Grid 12) := box21932_5_gram32_run0Rows.map Grid.ofRows
private theorem box21932_5_gram32_run0_eq : (box21932_5_gram28_right.bind (run row21932Orientation.signs 32 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586a0868674914390439762853275328432813280328671827140516541946092408674a2647164a064924390436072764273426142704284325432405154214321)) = box21932_5_gram32_run0 := by decide +kernel

private def box21932_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram32_run0.bind (run row21932Orientation.signs 32 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586))).map Grid.toRows)
private def box21932_5_gram32_run32 : Option (Grid 12) := box21932_5_gram32_run32Rows.map Grid.ofRows
private theorem box21932_5_gram32_run32_eq : (box21932_5_gram32_run0.bind (run row21932Orientation.signs 32 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586)) = box21932_5_gram32_run32 := by decide +kernel

private def box21932_5_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_gram32_run32.bind (run row21932Orientation.signs 7 0xa382a3528271a251a590a940a240))).map Grid.toRows)
private def box21932_5_gram32_run64 : Option (Grid 12) := box21932_5_gram32_run64Rows.map Grid.ofRows
private theorem box21932_5_gram32_run64_eq : (box21932_5_gram32_run32.bind (run row21932Orientation.signs 7 0xa382a3528271a251a590a940a240)) = box21932_5_gram32_run64 := by decide +kernel

private theorem box21932_5_gram32_run : box21932_5_gram28_right.bind (run row21932Orientation.signs 71 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586a0868674914390439762853275328432813280328671827140516541946092408674a2647164a064924390436072764273426142704284325432405154214321) = box21932_5_gram32_run64 :=
  run_from_eq row21932Orientation.signs 32 39 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586a0868674914390439762853275328432813280328671827140516541946092408674a2647164a064924390436072764273426142704284325432405154214321 box21932_5_gram32_run0_eq (run_from_eq row21932Orientation.signs 32 7 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586 box21932_5_gram32_run32_eq (box21932_5_gram32_run64_eq))

def box21932_5_gram32 : Tree 12 := .close 71 0xa382a3528271a251a590a940a24095baa5b9a187a096a586a9b5a765a06585a4a15481328271a94095baa5b9a586a086a9b5a0658674849395438532843281329871867182719460a9409510a586a0868674914390439762853275328432813280328671827140516541946092408674a2647164a064924390436072764273426142704284325432405154214321
private theorem box21932_5_gram32_checked : box21932_5_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box21932_5_gram32_run (by decide +kernel)

def box21932_5_gram28 : Tree 12 := .split 11 0x94609043946082714051542173215321432150213210 2 4 (-73388309088894) box21932_5_gram29 box21932_5_gram32
private theorem box21932_5_gram28_checked : box21932_5_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram28_run box21932_5_gram28_left_eq box21932_5_gram28_right_eq box21932_5_gram29_checked box21932_5_gram32_checked

def box21932_5_gram26 : Tree 12 := .split 6 0x617260727642704254324321 1 2 (64930738573618) box21932_5_gram27 box21932_5_gram28
private theorem box21932_5_gram26_checked : box21932_5_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_5_gram26_run box21932_5_gram26_left_eq box21932_5_gram26_right_eq box21932_5_gram27_checked box21932_5_gram28_checked

def box21932_5_gram16 : Tree 12 := .split 11 0x21534372321021535321321021533251705153215021 2 4 (-84269260059135) box21932_5_gram17 box21932_5_gram26
theorem box21932_5_gram16_checked : box21932_5_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_5_gram16_run box21932_5_gram16_left_eq box21932_5_gram16_right_eq box21932_5_gram17_checked box21932_5_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
