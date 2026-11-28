module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds

/-! # Gram checks for row 21932 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram15_left.bind (run row21932Orientation.signs 10 0x3210215370515321502132102153321021533210))).map Grid.toRows)
private def box21932_8_gram16_run0 : Option (Grid 12) := box21932_8_gram16_run0Rows.map Grid.ofRows
private theorem box21932_8_gram16_run0_eq : (box21932_8_gram15_left.bind (run row21932Orientation.signs 10 0x3210215370515321502132102153321021533210)) = box21932_8_gram16_run0 := by decide +kernel

private theorem box21932_8_gram16_run : box21932_8_gram15_left.bind (run row21932Orientation.signs 10 0x3210215370515321502132102153321021533210) = box21932_8_gram16_run0 :=
  box21932_8_gram16_run0_eq

private def box21932_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram16_run0 0 0 2 4 (-85448375593677) false).map Grid.toRows)
private def box21932_8_gram16_left : Option (Grid 12) := box21932_8_gram16_leftRows.map Grid.ofRows
private theorem box21932_8_gram16_left_eq : splitChild? row21932Orientation.signs box21932_8_gram16_run0 0 0 2 4 (-85448375593677) false = box21932_8_gram16_left := by decide +kernel

private def box21932_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram16_run0 0 0 2 4 (-85448375593677) true).map Grid.toRows)
private def box21932_8_gram16_right : Option (Grid 12) := box21932_8_gram16_rightRows.map Grid.ofRows
private theorem box21932_8_gram16_right_eq : splitChild? row21932Orientation.signs box21932_8_gram16_run0 0 0 2 4 (-85448375593677) true = box21932_8_gram16_right := by decide +kernel

private def box21932_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642))).map Grid.toRows)
private def box21932_8_gram17_run0 : Option (Grid 12) := box21932_8_gram17_run0Rows.map Grid.ofRows
private theorem box21932_8_gram17_run0_eq : (box21932_8_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642)) = box21932_8_gram17_run0 := by decide +kernel

private theorem box21932_8_gram17_run : box21932_8_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642) = box21932_8_gram17_run0 :=
  box21932_8_gram17_run0_eq

private def box21932_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram17_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21932_8_gram17_left : Option (Grid 12) := box21932_8_gram17_leftRows.map Grid.ofRows
private theorem box21932_8_gram17_left_eq : splitChild? row21932Orientation.signs box21932_8_gram17_run0 0 0 1 2 (67445619664259) false = box21932_8_gram17_left := by decide +kernel

private def box21932_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram17_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21932_8_gram17_right : Option (Grid 12) := box21932_8_gram17_rightRows.map Grid.ofRows
private theorem box21932_8_gram17_right_eq : splitChild? row21932Orientation.signs box21932_8_gram17_run0 0 0 1 2 (67445619664259) true = box21932_8_gram17_right := by decide +kernel

private def box21932_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram17_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_8_gram18_run0 : Option (Grid 12) := box21932_8_gram18_run0Rows.map Grid.ofRows
private theorem box21932_8_gram18_run0_eq : (box21932_8_gram17_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_8_gram18_run0 := by decide +kernel

private theorem box21932_8_gram18_run : box21932_8_gram17_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_8_gram18_run0 :=
  box21932_8_gram18_run0_eq

def box21932_8_gram18 : Tree 12 := .close 2 0x31203251
private theorem box21932_8_gram18_checked : box21932_8_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram18_run (by decide +kernel)

private def box21932_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram17_right.bind (run row21932Orientation.signs 3 0x617282713210))).map Grid.toRows)
private def box21932_8_gram19_run0 : Option (Grid 12) := box21932_8_gram19_run0Rows.map Grid.ofRows
private theorem box21932_8_gram19_run0_eq : (box21932_8_gram17_right.bind (run row21932Orientation.signs 3 0x617282713210)) = box21932_8_gram19_run0 := by decide +kernel

private theorem box21932_8_gram19_run : box21932_8_gram17_right.bind (run row21932Orientation.signs 3 0x617282713210) = box21932_8_gram19_run0 :=
  box21932_8_gram19_run0_eq

private def box21932_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram19_run0 0 0 2 4 (-95984599126275) false).map Grid.toRows)
private def box21932_8_gram19_left : Option (Grid 12) := box21932_8_gram19_leftRows.map Grid.ofRows
private theorem box21932_8_gram19_left_eq : splitChild? row21932Orientation.signs box21932_8_gram19_run0 0 0 2 4 (-95984599126275) false = box21932_8_gram19_left := by decide +kernel

private def box21932_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram19_run0 0 0 2 4 (-95984599126275) true).map Grid.toRows)
private def box21932_8_gram19_right : Option (Grid 12) := box21932_8_gram19_rightRows.map Grid.ofRows
private theorem box21932_8_gram19_right_eq : splitChild? row21932Orientation.signs box21932_8_gram19_run0 0 0 2 4 (-95984599126275) true = box21932_8_gram19_right := by decide +kernel

private def box21932_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram19_left.bind (run row21932Orientation.signs 25 0xa960a086a342a0428671a674a2748693a7436372803298718271732197609460976471649143607276426142704243214021))).map Grid.toRows)
private def box21932_8_gram20_run0 : Option (Grid 12) := box21932_8_gram20_run0Rows.map Grid.ofRows
private theorem box21932_8_gram20_run0_eq : (box21932_8_gram19_left.bind (run row21932Orientation.signs 25 0xa960a086a342a0428671a674a2748693a7436372803298718271732197609460976471649143607276426142704243214021)) = box21932_8_gram20_run0 := by decide +kernel

private theorem box21932_8_gram20_run : box21932_8_gram19_left.bind (run row21932Orientation.signs 25 0xa960a086a342a0428671a674a2748693a7436372803298718271732197609460976471649143607276426142704243214021) = box21932_8_gram20_run0 :=
  box21932_8_gram20_run0_eq

private def box21932_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram20_run0 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21932_8_gram20_left : Option (Grid 12) := box21932_8_gram20_leftRows.map Grid.ofRows
private theorem box21932_8_gram20_left_eq : splitChild? row21932Orientation.signs box21932_8_gram20_run0 0 0 1 2 (75134673846586) false = box21932_8_gram20_left := by decide +kernel

private def box21932_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram20_run0 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21932_8_gram20_right : Option (Grid 12) := box21932_8_gram20_rightRows.map Grid.ofRows
private theorem box21932_8_gram20_right_eq : splitChild? row21932Orientation.signs box21932_8_gram20_run0 0 0 1 2 (75134673846586) true = box21932_8_gram20_right := by decide +kernel

private def box21932_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram20_left.bind (run row21932Orientation.signs 32 0x945395baa5b9a587a9b5a74395438532753282717321a96094609510a5b9a587a086a9b5a674a57471648693a74395439043637273426142a532853275328132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_8_gram21_run0 : Option (Grid 12) := box21932_8_gram21_run0Rows.map Grid.ofRows
private theorem box21932_8_gram21_run0_eq : (box21932_8_gram20_left.bind (run row21932Orientation.signs 32 0x945395baa5b9a587a9b5a74395438532753282717321a96094609510a5b9a587a086a9b5a674a57471648693a74395439043637273426142a532853275328132803282715421732153214321502140213210)) = box21932_8_gram21_run0 := by decide +kernel

private def box21932_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram21_run0.bind (run row21932Orientation.signs 9 0x945395baa5b9a587a9b5a743954385327532))).map Grid.toRows)
private def box21932_8_gram21_run32 : Option (Grid 12) := box21932_8_gram21_run32Rows.map Grid.ofRows
private theorem box21932_8_gram21_run32_eq : (box21932_8_gram21_run0.bind (run row21932Orientation.signs 9 0x945395baa5b9a587a9b5a743954385327532)) = box21932_8_gram21_run32 := by decide +kernel

private theorem box21932_8_gram21_run : box21932_8_gram20_left.bind (run row21932Orientation.signs 41 0x945395baa5b9a587a9b5a74395438532753282717321a96094609510a5b9a587a086a9b5a674a57471648693a74395439043637273426142a532853275328132803282715421732153214321502140213210) = box21932_8_gram21_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0x945395baa5b9a587a9b5a74395438532753282717321a96094609510a5b9a587a086a9b5a674a57471648693a74395439043637273426142a532853275328132803282715421732153214321502140213210 box21932_8_gram21_run0_eq (box21932_8_gram21_run32_eq)

def box21932_8_gram21 : Tree 12 := .close 41 0x945395baa5b9a587a9b5a74395438532753282717321a96094609510a5b9a587a086a9b5a674a57471648693a74395439043637273426142a532853275328132803282715421732153214321502140213210
private theorem box21932_8_gram21_checked : box21932_8_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram21_run (by decide +kernel)

private def box21932_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram20_right.bind (run row21932Orientation.signs 30 0xa096a9b5a054a53295baa5b9a9b59543a342a5329571a96097609460a674a2747164a743a243a043a342614240317521542153214321702150213210))).map Grid.toRows)
private def box21932_8_gram22_run0 : Option (Grid 12) := box21932_8_gram22_run0Rows.map Grid.ofRows
private theorem box21932_8_gram22_run0_eq : (box21932_8_gram20_right.bind (run row21932Orientation.signs 30 0xa096a9b5a054a53295baa5b9a9b59543a342a5329571a96097609460a674a2747164a743a243a043a342614240317521542153214321702150213210)) = box21932_8_gram22_run0 := by decide +kernel

private theorem box21932_8_gram22_run : box21932_8_gram20_right.bind (run row21932Orientation.signs 30 0xa096a9b5a054a53295baa5b9a9b59543a342a5329571a96097609460a674a2747164a743a243a043a342614240317521542153214321702150213210) = box21932_8_gram22_run0 :=
  box21932_8_gram22_run0_eq

def box21932_8_gram22 : Tree 12 := .close 30 0xa096a9b5a054a53295baa5b9a9b59543a342a5329571a96097609460a674a2747164a743a243a043a342614240317521542153214321702150213210
private theorem box21932_8_gram22_checked : box21932_8_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram22_run (by decide +kernel)

def box21932_8_gram20 : Tree 12 := .split 25 0xa960a086a342a0428671a674a2748693a7436372803298718271732197609460976471649143607276426142704243214021 1 2 (75134673846586) box21932_8_gram21 box21932_8_gram22
private theorem box21932_8_gram20_checked : box21932_8_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram20_run box21932_8_gram20_left_eq box21932_8_gram20_right_eq box21932_8_gram21_checked box21932_8_gram22_checked

private def box21932_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram19_right.bind (run row21932Orientation.signs 20 0x987191439762a042867197609460a27497647164a743924386726072764273426142704243214021))).map Grid.toRows)
private def box21932_8_gram23_run0 : Option (Grid 12) := box21932_8_gram23_run0Rows.map Grid.ofRows
private theorem box21932_8_gram23_run0_eq : (box21932_8_gram19_right.bind (run row21932Orientation.signs 20 0x987191439762a042867197609460a27497647164a743924386726072764273426142704243214021)) = box21932_8_gram23_run0 := by decide +kernel

private theorem box21932_8_gram23_run : box21932_8_gram19_right.bind (run row21932Orientation.signs 20 0x987191439762a042867197609460a27497647164a743924386726072764273426142704243214021) = box21932_8_gram23_run0 :=
  box21932_8_gram23_run0_eq

private def box21932_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram23_run0 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21932_8_gram23_left : Option (Grid 12) := box21932_8_gram23_leftRows.map Grid.ofRows
private theorem box21932_8_gram23_left_eq : splitChild? row21932Orientation.signs box21932_8_gram23_run0 0 0 1 2 (75134673846586) false = box21932_8_gram23_left := by decide +kernel

private def box21932_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram23_run0 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21932_8_gram23_right : Option (Grid 12) := box21932_8_gram23_rightRows.map Grid.ofRows
private theorem box21932_8_gram23_right_eq : splitChild? row21932Orientation.signs box21932_8_gram23_run0 0 0 1 2 (75134673846586) true = box21932_8_gram23_right := by decide +kernel

private def box21932_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram23_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5a7439543a3428532753282717321a9609460a587a086a67486747164a74390436142853275328432813280328271542173215321432140213210))).map Grid.toRows)
private def box21932_8_gram24_run0 : Option (Grid 12) := box21932_8_gram24_run0Rows.map Grid.ofRows
private theorem box21932_8_gram24_run0_eq : (box21932_8_gram23_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5a7439543a3428532753282717321a9609460a587a086a67486747164a74390436142853275328432813280328271542173215321432140213210)) = box21932_8_gram24_run0 := by decide +kernel

private def box21932_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram24_run0.bind (run row21932Orientation.signs 7 0x40a9a096a9b5a674a054a75395ba))).map Grid.toRows)
private def box21932_8_gram24_run32 : Option (Grid 12) := box21932_8_gram24_run32Rows.map Grid.ofRows
private theorem box21932_8_gram24_run32_eq : (box21932_8_gram24_run0.bind (run row21932Orientation.signs 7 0x40a9a096a9b5a674a054a75395ba)) = box21932_8_gram24_run32 := by decide +kernel

private theorem box21932_8_gram24_run : box21932_8_gram23_left.bind (run row21932Orientation.signs 39 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5a7439543a3428532753282717321a9609460a587a086a67486747164a74390436142853275328432813280328271542173215321432140213210) = box21932_8_gram24_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5a7439543a3428532753282717321a9609460a587a086a67486747164a74390436142853275328432813280328271542173215321432140213210 box21932_8_gram24_run0_eq (box21932_8_gram24_run32_eq)

def box21932_8_gram24 : Tree 12 := .close 39 0x40a9a096a9b5a674a054a75395baa5b9a587a9b5a7439543a3428532753282717321a9609460a587a086a67486747164a74390436142853275328432813280328271542173215321432140213210
private theorem box21932_8_gram24_checked : box21932_8_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram24_run (by decide +kernel)

private def box21932_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram23_right.bind (run row21932Orientation.signs 32 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a0428532753281328271a96094609510a587a086a674a27471648693a743924390436372654273426142853275328132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_8_gram25_run0 : Option (Grid 12) := box21932_8_gram25_run0Rows.map Grid.ofRows
private theorem box21932_8_gram25_run0_eq : (box21932_8_gram23_right.bind (run row21932Orientation.signs 32 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a0428532753281328271a96094609510a587a086a674a27471648693a743924390436372654273426142853275328132803282715421732153214321502140213210)) = box21932_8_gram25_run0 := by decide +kernel

private def box21932_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram25_run0.bind (run row21932Orientation.signs 26 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a042))).map Grid.toRows)
private def box21932_8_gram25_run32 : Option (Grid 12) := box21932_8_gram25_run32Rows.map Grid.ofRows
private theorem box21932_8_gram25_run32_eq : (box21932_8_gram25_run0.bind (run row21932Orientation.signs 26 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a042)) = box21932_8_gram25_run32 := by decide +kernel

private theorem box21932_8_gram25_run : box21932_8_gram23_right.bind (run row21932Orientation.signs 58 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a0428532753281328271a96094609510a587a086a674a27471648693a743924390436372654273426142853275328132803282715421732153214321502140213210) = box21932_8_gram25_run32 :=
  run_from_eq row21932Orientation.signs 32 26 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a0428532753281328271a96094609510a587a086a674a27471648693a743924390436372654273426142853275328132803282715421732153214321502140213210 box21932_8_gram25_run0_eq (box21932_8_gram25_run32_eq)

def box21932_8_gram25 : Tree 12 := .close 58 0x906460546593908398539453987195baa5b9a587a9b5a753976285328271a960924095baa5b9a587a9b5a05495439143a342a0428532753281328271a96094609510a587a086a674a27471648693a743924390436372654273426142853275328132803282715421732153214321502140213210
private theorem box21932_8_gram25_checked : box21932_8_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram25_run (by decide +kernel)

def box21932_8_gram23 : Tree 12 := .split 20 0x987191439762a042867197609460a27497647164a743924386726072764273426142704243214021 1 2 (75134673846586) box21932_8_gram24 box21932_8_gram25
private theorem box21932_8_gram23_checked : box21932_8_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram23_run box21932_8_gram23_left_eq box21932_8_gram23_right_eq box21932_8_gram24_checked box21932_8_gram25_checked

def box21932_8_gram19 : Tree 12 := .split 3 0x617282713210 2 4 (-95984599126275) box21932_8_gram20 box21932_8_gram23
private theorem box21932_8_gram19_checked : box21932_8_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram19_run box21932_8_gram19_left_eq box21932_8_gram19_right_eq box21932_8_gram20_checked box21932_8_gram23_checked

def box21932_8_gram17 : Tree 12 := .split 4 0x5431432143727642 1 2 (67445619664259) box21932_8_gram18 box21932_8_gram19
private theorem box21932_8_gram17_checked : box21932_8_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram17_run box21932_8_gram17_left_eq box21932_8_gram17_right_eq box21932_8_gram18_checked box21932_8_gram19_checked

private def box21932_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321))).map Grid.toRows)
private def box21932_8_gram26_run0 : Option (Grid 12) := box21932_8_gram26_run0Rows.map Grid.ofRows
private theorem box21932_8_gram26_run0_eq : (box21932_8_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321)) = box21932_8_gram26_run0 := by decide +kernel

private theorem box21932_8_gram26_run : box21932_8_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321) = box21932_8_gram26_run0 :=
  box21932_8_gram26_run0_eq

private def box21932_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram26_run0 0 0 1 2 (67445619664259) false).map Grid.toRows)
private def box21932_8_gram26_left : Option (Grid 12) := box21932_8_gram26_leftRows.map Grid.ofRows
private theorem box21932_8_gram26_left_eq : splitChild? row21932Orientation.signs box21932_8_gram26_run0 0 0 1 2 (67445619664259) false = box21932_8_gram26_left := by decide +kernel

private def box21932_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram26_run0 0 0 1 2 (67445619664259) true).map Grid.toRows)
private def box21932_8_gram26_right : Option (Grid 12) := box21932_8_gram26_rightRows.map Grid.ofRows
private theorem box21932_8_gram26_right_eq : splitChild? row21932Orientation.signs box21932_8_gram26_run0 0 0 1 2 (67445619664259) true = box21932_8_gram26_right := by decide +kernel

private def box21932_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram26_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_8_gram27_run0 : Option (Grid 12) := box21932_8_gram27_run0Rows.map Grid.ofRows
private theorem box21932_8_gram27_run0_eq : (box21932_8_gram26_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_8_gram27_run0 := by decide +kernel

private theorem box21932_8_gram27_run : box21932_8_gram26_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_8_gram27_run0 :=
  box21932_8_gram27_run0_eq

def box21932_8_gram27 : Tree 12 := .close 2 0x31203251
private theorem box21932_8_gram27_checked : box21932_8_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram27_run (by decide +kernel)

private def box21932_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram26_right.bind (run row21932Orientation.signs 2 0x82713210))).map Grid.toRows)
private def box21932_8_gram28_run0 : Option (Grid 12) := box21932_8_gram28_run0Rows.map Grid.ofRows
private theorem box21932_8_gram28_run0_eq : (box21932_8_gram26_right.bind (run row21932Orientation.signs 2 0x82713210)) = box21932_8_gram28_run0 := by decide +kernel

private theorem box21932_8_gram28_run : box21932_8_gram26_right.bind (run row21932Orientation.signs 2 0x82713210) = box21932_8_gram28_run0 :=
  box21932_8_gram28_run0_eq

private def box21932_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram28_run0 0 0 2 4 (-74912152061080) false).map Grid.toRows)
private def box21932_8_gram28_left : Option (Grid 12) := box21932_8_gram28_leftRows.map Grid.ofRows
private theorem box21932_8_gram28_left_eq : splitChild? row21932Orientation.signs box21932_8_gram28_run0 0 0 2 4 (-74912152061080) false = box21932_8_gram28_left := by decide +kernel

private def box21932_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram28_run0 0 0 2 4 (-74912152061080) true).map Grid.toRows)
private def box21932_8_gram28_right : Option (Grid 12) := box21932_8_gram28_rightRows.map Grid.ofRows
private theorem box21932_8_gram28_right_eq : splitChild? row21932Orientation.signs box21932_8_gram28_run0 0 0 2 4 (-74912152061080) true = box21932_8_gram28_right := by decide +kernel

private def box21932_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram28_left.bind (run row21932Orientation.signs 14 0x9762a0429460a2747164924390436072764261427042405154214321))).map Grid.toRows)
private def box21932_8_gram29_run0 : Option (Grid 12) := box21932_8_gram29_run0Rows.map Grid.ofRows
private theorem box21932_8_gram29_run0_eq : (box21932_8_gram28_left.bind (run row21932Orientation.signs 14 0x9762a0429460a2747164924390436072764261427042405154214321)) = box21932_8_gram29_run0 := by decide +kernel

private theorem box21932_8_gram29_run : box21932_8_gram28_left.bind (run row21932Orientation.signs 14 0x9762a0429460a2747164924390436072764261427042405154214321) = box21932_8_gram29_run0 :=
  box21932_8_gram29_run0_eq

private def box21932_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram29_run0 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21932_8_gram29_left : Option (Grid 12) := box21932_8_gram29_leftRows.map Grid.ofRows
private theorem box21932_8_gram29_left_eq : splitChild? row21932Orientation.signs box21932_8_gram29_run0 0 0 1 2 (75134673846586) false = box21932_8_gram29_left := by decide +kernel

private def box21932_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram29_run0 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21932_8_gram29_right : Option (Grid 12) := box21932_8_gram29_rightRows.map Grid.ofRows
private theorem box21932_8_gram29_right_eq : splitChild? row21932Orientation.signs box21932_8_gram29_run0 0 0 1 2 (75134673846586) true = box21932_8_gram29_right := by decide +kernel

private def box21932_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram29_left.bind (run row21932Orientation.signs 32 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a2848674849395439143904385328432813280329871867182716541a96094609510a586a0868675867471649143904360726142704285327532843281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_8_gram30_run0 : Option (Grid 12) := box21932_8_gram30_run0Rows.map Grid.ofRows
private theorem box21932_8_gram30_run0_eq : (box21932_8_gram29_left.bind (run row21932Orientation.signs 32 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a2848674849395439143904385328432813280329871867182716541a96094609510a586a0868675867471649143904360726142704285327532843281328032827140516541542173215321432150213210)) = box21932_8_gram30_run0 := by decide +kernel

private def box21932_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram30_run0.bind (run row21932Orientation.signs 32 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a28486748493954391439043853284328132))).map Grid.toRows)
private def box21932_8_gram30_run32 : Option (Grid 12) := box21932_8_gram30_run32Rows.map Grid.ofRows
private theorem box21932_8_gram30_run32_eq : (box21932_8_gram30_run0.bind (run row21932Orientation.signs 32 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a28486748493954391439043853284328132)) = box21932_8_gram30_run32 := by decide +kernel

private def box21932_8_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram30_run32.bind (run row21932Orientation.signs 3 0xa253a243a382))).map Grid.toRows)
private def box21932_8_gram30_run64 : Option (Grid 12) := box21932_8_gram30_run64Rows.map Grid.ofRows
private theorem box21932_8_gram30_run64_eq : (box21932_8_gram30_run32.bind (run row21932Orientation.signs 3 0xa253a243a382)) = box21932_8_gram30_run64 := by decide +kernel

private theorem box21932_8_gram30_run : box21932_8_gram29_left.bind (run row21932Orientation.signs 67 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a2848674849395439143904385328432813280329871867182716541a96094609510a586a0868675867471649143904360726142704285327532843281328032827140516541542173215321432150213210) = box21932_8_gram30_run64 :=
  run_from_eq row21932Orientation.signs 32 35 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a2848674849395439143904385328432813280329871867182716541a96094609510a586a0868675867471649143904360726142704285327532843281328032827140516541542173215321432150213210 box21932_8_gram30_run0_eq (run_from_eq row21932Orientation.signs 32 3 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a28486748493954391439043853284328132 box21932_8_gram30_run32_eq (box21932_8_gram30_run64_eq))

def box21932_8_gram30 : Tree 12 := .close 67 0xa253a243a382a3428271a251a5b9a586a9b5867585a4a2848674a154a1428532843281328271a9409510a5b9a586a086a9b5a584a2848674849395439143904385328432813280329871867182716541a96094609510a586a0868675867471649143904360726142704285327532843281328032827140516541542173215321432150213210
private theorem box21932_8_gram30_checked : box21932_8_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram30_run (by decide +kernel)

private def box21932_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram29_right.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032987186718271a9609460a587a08686758674a274a743914390436072734271426142704285327532843281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_8_gram31_run0 : Option (Grid 12) := box21932_8_gram31_run0Rows.map Grid.ofRows
private theorem box21932_8_gram31_run0_eq : (box21932_8_gram29_right.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032987186718271a9609460a587a08686758674a274a743914390436072734271426142704285327532843281328032827140516541542173215321432150213210)) = box21932_8_gram31_run0 := by decide +kernel

private def box21932_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram31_run0.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032))).map Grid.toRows)
private def box21932_8_gram31_run32 : Option (Grid 12) := box21932_8_gram31_run32Rows.map Grid.ofRows
private theorem box21932_8_gram31_run32_eq : (box21932_8_gram31_run0.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032)) = box21932_8_gram31_run32 := by decide +kernel

private def box21932_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram31_run32.bind (run row21932Orientation.signs 14 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751))).map Grid.toRows)
private def box21932_8_gram31_run64 : Option (Grid 12) := box21932_8_gram31_run64Rows.map Grid.ofRows
private theorem box21932_8_gram31_run64_eq : (box21932_8_gram31_run32.bind (run row21932Orientation.signs 14 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751)) = box21932_8_gram31_run64 := by decide +kernel

private theorem box21932_8_gram31_run : box21932_8_gram29_right.bind (run row21932Orientation.signs 78 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032987186718271a9609460a587a08686758674a274a743914390436072734271426142704285327532843281328032827140516541542173215321432150213210) = box21932_8_gram31_run64 :=
  run_from_eq row21932Orientation.signs 32 46 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032987186718271a9609460a587a08686758674a274a743914390436072734271426142704285327532843281328032827140516541542173215321432150213210 box21932_8_gram31_run0_eq (run_from_eq row21932Orientation.signs 32 14 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032 box21932_8_gram31_run32_eq (box21932_8_gram31_run64_eq))

def box21932_8_gram31 : Tree 12 := .close 78 0x954353a243a2a382a251945095baa5b9a587a9b585a4a274a154a751a96095baa5b9a587a9b5a154a054a732a960a240a5b9a9b5a0549543a96094609510a5b9a587a086a9b58493954391439043a342a142a0428532753284328032987186718271a9609460a587a08686758674a274a743914390436072734271426142704285327532843281328032827140516541542173215321432150213210
private theorem box21932_8_gram31_checked : box21932_8_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram31_run (by decide +kernel)

def box21932_8_gram29 : Tree 12 := .split 14 0x9762a0429460a2747164924390436072764261427042405154214321 1 2 (75134673846586) box21932_8_gram30 box21932_8_gram31
private theorem box21932_8_gram29_checked : box21932_8_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram29_run box21932_8_gram29_left_eq box21932_8_gram29_right_eq box21932_8_gram30_checked box21932_8_gram31_checked

private def box21932_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram28_right.bind (run row21932Orientation.signs 31 0x9871a940a586a086867491439762946092409243904394609043a0428532843280328671827165419460a264716486726072764261427042405154214321))).map Grid.toRows)
private def box21932_8_gram32_run0 : Option (Grid 12) := box21932_8_gram32_run0Rows.map Grid.ofRows
private theorem box21932_8_gram32_run0_eq : (box21932_8_gram28_right.bind (run row21932Orientation.signs 31 0x9871a940a586a086867491439762946092409243904394609043a0428532843280328671827165419460a264716486726072764261427042405154214321)) = box21932_8_gram32_run0 := by decide +kernel

private theorem box21932_8_gram32_run : box21932_8_gram28_right.bind (run row21932Orientation.signs 31 0x9871a940a586a086867491439762946092409243904394609043a0428532843280328671827165419460a264716486726072764261427042405154214321) = box21932_8_gram32_run0 :=
  box21932_8_gram32_run0_eq

private def box21932_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram32_run0 0 0 1 2 (75134673846586) false).map Grid.toRows)
private def box21932_8_gram32_left : Option (Grid 12) := box21932_8_gram32_leftRows.map Grid.ofRows
private theorem box21932_8_gram32_left_eq : splitChild? row21932Orientation.signs box21932_8_gram32_run0 0 0 1 2 (75134673846586) false = box21932_8_gram32_left := by decide +kernel

private def box21932_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram32_run0 0 0 1 2 (75134673846586) true).map Grid.toRows)
private def box21932_8_gram32_right : Option (Grid 12) := box21932_8_gram32_rightRows.map Grid.ofRows
private theorem box21932_8_gram32_right_eq : splitChild? row21932Orientation.signs box21932_8_gram32_run0 0 0 1 2 (75134673846586) true = box21932_8_gram32_right := by decide +kernel

private def box21932_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram32_left.bind (run row21932Orientation.signs 32 0xa382a3528271a251a5b9a586a186a9b58675a2848674a154849395438532843281329871827165419460a940a5b9a586a086a9b58675a065a5848674716484939543914390436072614270428532753284328132827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_8_gram33_run0 : Option (Grid 12) := box21932_8_gram33_run0Rows.map Grid.ofRows
private theorem box21932_8_gram33_run0_eq : (box21932_8_gram32_left.bind (run row21932Orientation.signs 32 0xa382a3528271a251a5b9a586a186a9b58675a2848674a154849395438532843281329871827165419460a940a5b9a586a086a9b58675a065a5848674716484939543914390436072614270428532753284328132827140516541542173215321432150213210)) = box21932_8_gram33_run0 := by decide +kernel

private def box21932_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram33_run0.bind (run row21932Orientation.signs 19 0xa382a3528271a251a5b9a586a186a9b58675a2848674a1548493954385328432813298718271))).map Grid.toRows)
private def box21932_8_gram33_run32 : Option (Grid 12) := box21932_8_gram33_run32Rows.map Grid.ofRows
private theorem box21932_8_gram33_run32_eq : (box21932_8_gram33_run0.bind (run row21932Orientation.signs 19 0xa382a3528271a251a5b9a586a186a9b58675a2848674a1548493954385328432813298718271)) = box21932_8_gram33_run32 := by decide +kernel

private theorem box21932_8_gram33_run : box21932_8_gram32_left.bind (run row21932Orientation.signs 51 0xa382a3528271a251a5b9a586a186a9b58675a2848674a154849395438532843281329871827165419460a940a5b9a586a086a9b58675a065a5848674716484939543914390436072614270428532753284328132827140516541542173215321432150213210) = box21932_8_gram33_run32 :=
  run_from_eq row21932Orientation.signs 32 19 0xa382a3528271a251a5b9a586a186a9b58675a2848674a154849395438532843281329871827165419460a940a5b9a586a086a9b58675a065a5848674716484939543914390436072614270428532753284328132827140516541542173215321432150213210 box21932_8_gram33_run0_eq (box21932_8_gram33_run32_eq)

def box21932_8_gram33 : Tree 12 := .close 51 0xa382a3528271a251a5b9a586a186a9b58675a2848674a154849395438532843281329871827165419460a940a5b9a586a086a9b58675a065a5848674716484939543914390436072614270428532753284328132827140516541542173215321432150213210
private theorem box21932_8_gram33_checked : box21932_8_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram33_run (by decide +kernel)

private def box21932_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram32_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a586a9b5867484939543853284328671827165419460a940a5b9a586a086a9b58675a065716495439043607261427042853275328132827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_8_gram34_run0 : Option (Grid 12) := box21932_8_gram34_run0Rows.map Grid.ofRows
private theorem box21932_8_gram34_run0_eq : (box21932_8_gram32_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a586a9b5867484939543853284328671827165419460a940a5b9a586a086a9b58675a065716495439043607261427042853275328132827140516541542173215321432150213210)) = box21932_8_gram34_run0 := by decide +kernel

private def box21932_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram34_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a05495baa5b9a586a9b586748493))).map Grid.toRows)
private def box21932_8_gram34_run32 : Option (Grid 12) := box21932_8_gram34_run32Rows.map Grid.ofRows
private theorem box21932_8_gram34_run32_eq : (box21932_8_gram34_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a05495baa5b9a586a9b586748493)) = box21932_8_gram34_run32 := by decide +kernel

private theorem box21932_8_gram34_run : box21932_8_gram32_right.bind (run row21932Orientation.signs 41 0xa096a9b5a05495baa5b9a586a9b5867484939543853284328671827165419460a940a5b9a586a086a9b58675a065716495439043607261427042853275328132827140516541542173215321432150213210) = box21932_8_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa096a9b5a05495baa5b9a586a9b5867484939543853284328671827165419460a940a5b9a586a086a9b58675a065716495439043607261427042853275328132827140516541542173215321432150213210 box21932_8_gram34_run0_eq (box21932_8_gram34_run32_eq)

def box21932_8_gram34 : Tree 12 := .close 41 0xa096a9b5a05495baa5b9a586a9b5867484939543853284328671827165419460a940a5b9a586a086a9b58675a065716495439043607261427042853275328132827140516541542173215321432150213210
private theorem box21932_8_gram34_checked : box21932_8_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram34_run (by decide +kernel)

def box21932_8_gram32 : Tree 12 := .split 31 0x9871a940a586a086867491439762946092409243904394609043a0428532843280328671827165419460a264716486726072764261427042405154214321 1 2 (75134673846586) box21932_8_gram33 box21932_8_gram34
private theorem box21932_8_gram32_checked : box21932_8_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram32_run box21932_8_gram32_left_eq box21932_8_gram32_right_eq box21932_8_gram33_checked box21932_8_gram34_checked

def box21932_8_gram28 : Tree 12 := .split 2 0x82713210 2 4 (-74912152061080) box21932_8_gram29 box21932_8_gram32
private theorem box21932_8_gram28_checked : box21932_8_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram28_run box21932_8_gram28_left_eq box21932_8_gram28_right_eq box21932_8_gram29_checked box21932_8_gram32_checked

def box21932_8_gram26 : Tree 12 := .split 4 0x6172764254314321 1 2 (67445619664259) box21932_8_gram27 box21932_8_gram28
private theorem box21932_8_gram26_checked : box21932_8_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram26_run box21932_8_gram26_left_eq box21932_8_gram26_right_eq box21932_8_gram27_checked box21932_8_gram28_checked

def box21932_8_gram16 : Tree 12 := .split 10 0x3210215370515321502132102153321021533210 2 4 (-85448375593677) box21932_8_gram17 box21932_8_gram26
theorem box21932_8_gram16_checked : box21932_8_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram16_run box21932_8_gram16_left_eq box21932_8_gram16_right_eq box21932_8_gram17_checked box21932_8_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
