module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds

/-! # Gram checks for row 21932 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram15_left.bind (run row21932Orientation.signs 12 0x705132102153532132102153532150213210215332102153))).map Grid.toRows)
private def box21932_10_gram16_run0 : Option (Grid 12) := box21932_10_gram16_run0Rows.map Grid.ofRows
private theorem box21932_10_gram16_run0_eq : (box21932_10_gram15_left.bind (run row21932Orientation.signs 12 0x705132102153532132102153532150213210215332102153)) = box21932_10_gram16_run0 := by decide +kernel

private theorem box21932_10_gram16_run : box21932_10_gram15_left.bind (run row21932Orientation.signs 12 0x705132102153532132102153532150213210215332102153) = box21932_10_gram16_run0 :=
  box21932_10_gram16_run0_eq

private def box21932_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram16_run0 0 0 2 4 (-86068902480379) false).map Grid.toRows)
private def box21932_10_gram16_left : Option (Grid 12) := box21932_10_gram16_leftRows.map Grid.ofRows
private theorem box21932_10_gram16_left_eq : splitChild? row21932Orientation.signs box21932_10_gram16_run0 0 0 2 4 (-86068902480379) false = box21932_10_gram16_left := by decide +kernel

private def box21932_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram16_run0 0 0 2 4 (-86068902480379) true).map Grid.toRows)
private def box21932_10_gram16_right : Option (Grid 12) := box21932_10_gram16_rightRows.map Grid.ofRows
private theorem box21932_10_gram16_right_eq : splitChild? row21932Orientation.signs box21932_10_gram16_run0 0 0 2 4 (-86068902480379) true = box21932_10_gram16_right := by decide +kernel

private def box21932_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642))).map Grid.toRows)
private def box21932_10_gram17_run0 : Option (Grid 12) := box21932_10_gram17_run0Rows.map Grid.ofRows
private theorem box21932_10_gram17_run0_eq : (box21932_10_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642)) = box21932_10_gram17_run0 := by decide +kernel

private theorem box21932_10_gram17_run : box21932_10_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642) = box21932_10_gram17_run0 :=
  box21932_10_gram17_run0_eq

private def box21932_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram17_run0 0 0 1 2 (69140022562974) false).map Grid.toRows)
private def box21932_10_gram17_left : Option (Grid 12) := box21932_10_gram17_leftRows.map Grid.ofRows
private theorem box21932_10_gram17_left_eq : splitChild? row21932Orientation.signs box21932_10_gram17_run0 0 0 1 2 (69140022562974) false = box21932_10_gram17_left := by decide +kernel

private def box21932_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram17_run0 0 0 1 2 (69140022562974) true).map Grid.toRows)
private def box21932_10_gram17_right : Option (Grid 12) := box21932_10_gram17_rightRows.map Grid.ofRows
private theorem box21932_10_gram17_right_eq : splitChild? row21932Orientation.signs box21932_10_gram17_run0 0 0 1 2 (69140022562974) true = box21932_10_gram17_right := by decide +kernel

private def box21932_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram17_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_10_gram18_run0 : Option (Grid 12) := box21932_10_gram18_run0Rows.map Grid.ofRows
private theorem box21932_10_gram18_run0_eq : (box21932_10_gram17_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_10_gram18_run0 := by decide +kernel

private theorem box21932_10_gram18_run : box21932_10_gram17_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_10_gram18_run0 :=
  box21932_10_gram18_run0_eq

def box21932_10_gram18 : Tree 12 := .close 2 0x31203251
private theorem box21932_10_gram18_checked : box21932_10_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram18_run (by decide +kernel)

private def box21932_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram17_right.bind (run row21932Orientation.signs 4 0x6172714282713210))).map Grid.toRows)
private def box21932_10_gram19_run0 : Option (Grid 12) := box21932_10_gram19_run0Rows.map Grid.ofRows
private theorem box21932_10_gram19_run0_eq : (box21932_10_gram17_right.bind (run row21932Orientation.signs 4 0x6172714282713210)) = box21932_10_gram19_run0 := by decide +kernel

private theorem box21932_10_gram19_run : box21932_10_gram17_right.bind (run row21932Orientation.signs 4 0x6172714282713210) = box21932_10_gram19_run0 :=
  box21932_10_gram19_run0_eq

private def box21932_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram19_run0 0 0 2 4 (-96346099749734) false).map Grid.toRows)
private def box21932_10_gram19_left : Option (Grid 12) := box21932_10_gram19_leftRows.map Grid.ofRows
private theorem box21932_10_gram19_left_eq : splitChild? row21932Orientation.signs box21932_10_gram19_run0 0 0 2 4 (-96346099749734) false = box21932_10_gram19_left := by decide +kernel

private def box21932_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram19_run0 0 0 2 4 (-96346099749734) true).map Grid.toRows)
private def box21932_10_gram19_right : Option (Grid 12) := box21932_10_gram19_rightRows.map Grid.ofRows
private theorem box21932_10_gram19_right_eq : splitChild? row21932Orientation.signs box21932_10_gram19_run0 0 0 2 4 (-96346099749734) true = box21932_10_gram19_right := by decide +kernel

private def box21932_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram19_left.bind (run row21932Orientation.signs 16 0x867197609460a274976471649163a74386726372607276426142704243214021))).map Grid.toRows)
private def box21932_10_gram20_run0 : Option (Grid 12) := box21932_10_gram20_run0Rows.map Grid.ofRows
private theorem box21932_10_gram20_run0_eq : (box21932_10_gram19_left.bind (run row21932Orientation.signs 16 0x867197609460a274976471649163a74386726372607276426142704243214021)) = box21932_10_gram20_run0 := by decide +kernel

private theorem box21932_10_gram20_run : box21932_10_gram19_left.bind (run row21932Orientation.signs 16 0x867197609460a274976471649163a74386726372607276426142704243214021) = box21932_10_gram20_run0 :=
  box21932_10_gram20_run0_eq

private def box21932_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram20_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21932_10_gram20_left : Option (Grid 12) := box21932_10_gram20_leftRows.map Grid.ofRows
private theorem box21932_10_gram20_left_eq : splitChild? row21932Orientation.signs box21932_10_gram20_run0 0 0 1 2 (76790338649063) false = box21932_10_gram20_left := by decide +kernel

private def box21932_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram20_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21932_10_gram20_right : Option (Grid 12) := box21932_10_gram20_rightRows.map Grid.ofRows
private theorem box21932_10_gram20_right_eq : splitChild? row21932Orientation.signs box21932_10_gram20_run0 0 0 1 2 (76790338649063) true = box21932_10_gram20_right := by decide +kernel

private def box21932_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram20_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a054a53295baa5b9a9b5a2749543a342a732a5327321a96094609510a086a674a2748693a743a2439043a3427342a042803298718271542153214321502140213210))).map Grid.toRows)
private def box21932_10_gram21_run0 : Option (Grid 12) := box21932_10_gram21_run0Rows.map Grid.ofRows
private theorem box21932_10_gram21_run0_eq : (box21932_10_gram20_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a054a53295baa5b9a9b5a2749543a342a732a5327321a96094609510a086a674a2748693a743a2439043a3427342a042803298718271542153214321502140213210)) = box21932_10_gram21_run0 := by decide +kernel

private def box21932_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram21_run0.bind (run row21932Orientation.signs 4 0x40a9a096a9b5a054))).map Grid.toRows)
private def box21932_10_gram21_run32 : Option (Grid 12) := box21932_10_gram21_run32Rows.map Grid.ofRows
private theorem box21932_10_gram21_run32_eq : (box21932_10_gram21_run0.bind (run row21932Orientation.signs 4 0x40a9a096a9b5a054)) = box21932_10_gram21_run32 := by decide +kernel

private theorem box21932_10_gram21_run : box21932_10_gram20_left.bind (run row21932Orientation.signs 36 0x40a9a096a9b5a054a53295baa5b9a9b5a2749543a342a732a5327321a96094609510a086a674a2748693a743a2439043a3427342a042803298718271542153214321502140213210) = box21932_10_gram21_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0x40a9a096a9b5a054a53295baa5b9a9b5a2749543a342a732a5327321a96094609510a086a674a2748693a743a2439043a3427342a042803298718271542153214321502140213210 box21932_10_gram21_run0_eq (box21932_10_gram21_run32_eq)

def box21932_10_gram21 : Tree 12 := .close 36 0x40a9a096a9b5a054a53295baa5b9a9b5a2749543a342a732a5327321a96094609510a086a674a2748693a743a2439043a3427342a042803298718271542153214321502140213210
private theorem box21932_10_gram21_checked : box21932_10_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram21_run (by decide +kernel)

private def box21932_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram20_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a9609460a086a674a2748693a743a2436372a3427342a042803298718271403154217321532143213210))).map Grid.toRows)
private def box21932_10_gram22_run0 : Option (Grid 12) := box21932_10_gram22_run0Rows.map Grid.ofRows
private theorem box21932_10_gram22_run0_eq : (box21932_10_gram20_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a9609460a086a674a2748693a743a2436372a3427342a042803298718271403154217321532143213210)) = box21932_10_gram22_run0 := by decide +kernel

private def box21932_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram22_run0.bind (run row21932Orientation.signs 2 0x945395ba))).map Grid.toRows)
private def box21932_10_gram22_run32 : Option (Grid 12) := box21932_10_gram22_run32Rows.map Grid.ofRows
private theorem box21932_10_gram22_run32_eq : (box21932_10_gram22_run0.bind (run row21932Orientation.signs 2 0x945395ba)) = box21932_10_gram22_run32 := by decide +kernel

private theorem box21932_10_gram22_run : box21932_10_gram20_right.bind (run row21932Orientation.signs 34 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a9609460a086a674a2748693a743a2436372a3427342a042803298718271403154217321532143213210) = box21932_10_gram22_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a9609460a086a674a2748693a743a2436372a3427342a042803298718271403154217321532143213210 box21932_10_gram22_run0_eq (box21932_10_gram22_run32_eq)

def box21932_10_gram22 : Tree 12 := .close 34 0x945395baa5b9a9b5a53295baa5b9a9b595739543a342a5327532a9609460a086a674a2748693a743a2436372a3427342a042803298718271403154217321532143213210
private theorem box21932_10_gram22_checked : box21932_10_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram22_run (by decide +kernel)

def box21932_10_gram20 : Tree 12 := .split 16 0x867197609460a274976471649163a74386726372607276426142704243214021 1 2 (76790338649063) box21932_10_gram21 box21932_10_gram22
private theorem box21932_10_gram20_checked : box21932_10_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram20_run box21932_10_gram20_left_eq box21932_10_gram20_right_eq box21932_10_gram21_checked box21932_10_gram22_checked

private def box21932_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram19_right.bind (run row21932Orientation.signs 14 0xa04286719460a2747164a74386726072764273426142704243214021))).map Grid.toRows)
private def box21932_10_gram23_run0 : Option (Grid 12) := box21932_10_gram23_run0Rows.map Grid.ofRows
private theorem box21932_10_gram23_run0_eq : (box21932_10_gram19_right.bind (run row21932Orientation.signs 14 0xa04286719460a2747164a74386726072764273426142704243214021)) = box21932_10_gram23_run0 := by decide +kernel

private theorem box21932_10_gram23_run : box21932_10_gram19_right.bind (run row21932Orientation.signs 14 0xa04286719460a2747164a74386726072764273426142704243214021) = box21932_10_gram23_run0 :=
  box21932_10_gram23_run0_eq

private def box21932_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram23_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21932_10_gram23_left : Option (Grid 12) := box21932_10_gram23_leftRows.map Grid.ofRows
private theorem box21932_10_gram23_left_eq : splitChild? row21932Orientation.signs box21932_10_gram23_run0 0 0 1 2 (76790338649063) false = box21932_10_gram23_left := by decide +kernel

private def box21932_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram23_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21932_10_gram23_right : Option (Grid 12) := box21932_10_gram23_rightRows.map Grid.ofRows
private theorem box21932_10_gram23_right_eq : splitChild? row21932Orientation.signs box21932_10_gram23_run0 0 0 1 2 (76790338649063) true = box21932_10_gram23_right := by decide +kernel

private def box21932_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram23_left.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042853275328132803286718271a96094609510a587a086a674a2747164a74391439043867273426142853275328132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_10_gram24_run0 : Option (Grid 12) := box21932_10_gram24_run0Rows.map Grid.ofRows
private theorem box21932_10_gram24_run0_eq : (box21932_10_gram23_left.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042853275328132803286718271a96094609510a587a086a674a2747164a74391439043867273426142853275328132803282715421732153214321502140213210)) = box21932_10_gram24_run0 := by decide +kernel

private def box21932_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram24_run0.bind (run row21932Orientation.signs 24 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042))).map Grid.toRows)
private def box21932_10_gram24_run32 : Option (Grid 12) := box21932_10_gram24_run32Rows.map Grid.ofRows
private theorem box21932_10_gram24_run32_eq : (box21932_10_gram24_run0.bind (run row21932Orientation.signs 24 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042)) = box21932_10_gram24_run32 := by decide +kernel

private theorem box21932_10_gram24_run : box21932_10_gram23_left.bind (run row21932Orientation.signs 56 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042853275328132803286718271a96094609510a587a086a674a2747164a74391439043867273426142853275328132803282715421732153214321502140213210) = box21932_10_gram24_run32 :=
  run_from_eq row21932Orientation.signs 32 24 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042853275328132803286718271a96094609510a587a086a674a2747164a74391439043867273426142853275328132803282715421732153214321502140213210 box21932_10_gram24_run0_eq (box21932_10_gram24_run32_eq)

def box21932_10_gram24 : Tree 12 := .close 56 0x95baa5b9a587a9b585a4853284328271a751a96095baa5b9a9b5a154a054a940a5b9a587a086a9b595438672a142a042853275328132803286718271a96094609510a587a086a674a2747164a74391439043867273426142853275328132803282715421732153214321502140213210
private theorem box21932_10_gram24_checked : box21932_10_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram24_run (by decide +kernel)

private def box21932_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram23_right.bind (run row21932Orientation.signs 32 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a042853275328132803286718271a96094609510a587a086a674a2747164a743904386726372654273426142853275328132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_10_gram25_run0 : Option (Grid 12) := box21932_10_gram25_run0Rows.map Grid.ofRows
private theorem box21932_10_gram25_run0_eq : (box21932_10_gram23_right.bind (run row21932Orientation.signs 32 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a042853275328132803286718271a96094609510a587a086a674a2747164a743904386726372654273426142853275328132803282715421732153214321502140213210)) = box21932_10_gram25_run0 := by decide +kernel

private def box21932_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram25_run0.bind (run row21932Orientation.signs 32 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a0428532))).map Grid.toRows)
private def box21932_10_gram25_run32 : Option (Grid 12) := box21932_10_gram25_run32Rows.map Grid.ofRows
private theorem box21932_10_gram25_run32_eq : (box21932_10_gram25_run0.bind (run row21932Orientation.signs 32 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a0428532)) = box21932_10_gram25_run32 := by decide +kernel

private def box21932_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram25_run32.bind (run row21932Orientation.signs 2 0x95646593))).map Grid.toRows)
private def box21932_10_gram25_run64 : Option (Grid 12) := box21932_10_gram25_run64Rows.map Grid.ofRows
private theorem box21932_10_gram25_run64_eq : (box21932_10_gram25_run32.bind (run row21932Orientation.signs 2 0x95646593)) = box21932_10_gram25_run64 := by decide +kernel

private theorem box21932_10_gram25_run : box21932_10_gram23_right.bind (run row21932Orientation.signs 66 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a042853275328132803286718271a96094609510a587a086a674a2747164a743904386726372654273426142853275328132803282715421732153214321502140213210) = box21932_10_gram25_run64 :=
  run_from_eq row21932Orientation.signs 32 34 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a042853275328132803286718271a96094609510a587a086a674a2747164a743904386726372654273426142853275328132803282715421732153214321502140213210 box21932_10_gram25_run0_eq (run_from_eq row21932Orientation.signs 32 2 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a0428532 box21932_10_gram25_run32_eq (box21932_10_gram25_run64_eq))

def box21932_10_gram25 : Tree 12 := .close 66 0x956465935493945395baa5b9a587a9b5a732a532a960a24095baa5b9a9b5a054a96095baa5b9a587a9b5a05485328271a960a5b9a587a086a9b595438672a342a042853275328132803286718271a96094609510a587a086a674a2747164a743904386726372654273426142853275328132803282715421732153214321502140213210
private theorem box21932_10_gram25_checked : box21932_10_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram25_run (by decide +kernel)

def box21932_10_gram23 : Tree 12 := .split 14 0xa04286719460a2747164a74386726072764273426142704243214021 1 2 (76790338649063) box21932_10_gram24 box21932_10_gram25
private theorem box21932_10_gram23_checked : box21932_10_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram23_run box21932_10_gram23_left_eq box21932_10_gram23_right_eq box21932_10_gram24_checked box21932_10_gram25_checked

def box21932_10_gram19 : Tree 12 := .split 4 0x6172714282713210 2 4 (-96346099749734) box21932_10_gram20 box21932_10_gram23
private theorem box21932_10_gram19_checked : box21932_10_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram19_run box21932_10_gram19_left_eq box21932_10_gram19_right_eq box21932_10_gram20_checked box21932_10_gram23_checked

def box21932_10_gram17 : Tree 12 := .split 4 0x5431432143727642 1 2 (69140022562974) box21932_10_gram18 box21932_10_gram19
private theorem box21932_10_gram17_checked : box21932_10_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram17_run box21932_10_gram17_left_eq box21932_10_gram17_right_eq box21932_10_gram18_checked box21932_10_gram19_checked

private def box21932_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram16_right.bind (run row21932Orientation.signs 3 0x764254324321))).map Grid.toRows)
private def box21932_10_gram26_run0 : Option (Grid 12) := box21932_10_gram26_run0Rows.map Grid.ofRows
private theorem box21932_10_gram26_run0_eq : (box21932_10_gram16_right.bind (run row21932Orientation.signs 3 0x764254324321)) = box21932_10_gram26_run0 := by decide +kernel

private theorem box21932_10_gram26_run : box21932_10_gram16_right.bind (run row21932Orientation.signs 3 0x764254324321) = box21932_10_gram26_run0 :=
  box21932_10_gram26_run0_eq

private def box21932_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram26_run0 0 0 1 2 (69140022562974) false).map Grid.toRows)
private def box21932_10_gram26_left : Option (Grid 12) := box21932_10_gram26_leftRows.map Grid.ofRows
private theorem box21932_10_gram26_left_eq : splitChild? row21932Orientation.signs box21932_10_gram26_run0 0 0 1 2 (69140022562974) false = box21932_10_gram26_left := by decide +kernel

private def box21932_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram26_run0 0 0 1 2 (69140022562974) true).map Grid.toRows)
private def box21932_10_gram26_right : Option (Grid 12) := box21932_10_gram26_rightRows.map Grid.ofRows
private theorem box21932_10_gram26_right_eq : splitChild? row21932Orientation.signs box21932_10_gram26_run0 0 0 1 2 (69140022562974) true = box21932_10_gram26_right := by decide +kernel

private def box21932_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram26_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_10_gram27_run0 : Option (Grid 12) := box21932_10_gram27_run0Rows.map Grid.ofRows
private theorem box21932_10_gram27_run0_eq : (box21932_10_gram26_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_10_gram27_run0 := by decide +kernel

private theorem box21932_10_gram27_run : box21932_10_gram26_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_10_gram27_run0 :=
  box21932_10_gram27_run0_eq

def box21932_10_gram27 : Tree 12 := .close 2 0x31203251
private theorem box21932_10_gram27_checked : box21932_10_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram27_run (by decide +kernel)

private def box21932_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram26_right.bind (run row21932Orientation.signs 1 0x6172))).map Grid.toRows)
private def box21932_10_gram28_run0 : Option (Grid 12) := box21932_10_gram28_run0Rows.map Grid.ofRows
private theorem box21932_10_gram28_run0_eq : (box21932_10_gram26_right.bind (run row21932Orientation.signs 1 0x6172)) = box21932_10_gram28_run0 := by decide +kernel

private theorem box21932_10_gram28_run : box21932_10_gram26_right.bind (run row21932Orientation.signs 1 0x6172) = box21932_10_gram28_run0 :=
  box21932_10_gram28_run0_eq

private def box21932_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram28_run0 0 0 2 4 (-75791705211024) false).map Grid.toRows)
private def box21932_10_gram28_left : Option (Grid 12) := box21932_10_gram28_leftRows.map Grid.ofRows
private theorem box21932_10_gram28_left_eq : splitChild? row21932Orientation.signs box21932_10_gram28_run0 0 0 2 4 (-75791705211024) false = box21932_10_gram28_left := by decide +kernel

private def box21932_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram28_run0 0 0 2 4 (-75791705211024) true).map Grid.toRows)
private def box21932_10_gram28_right : Option (Grid 12) := box21932_10_gram28_rightRows.map Grid.ofRows
private theorem box21932_10_gram28_right_eq : splitChild? row21932Orientation.signs box21932_10_gram28_run0 0 0 2 4 (-75791705211024) true = box21932_10_gram28_right := by decide +kernel

private def box21932_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram28_left.bind (run row21932Orientation.signs 10 0x9762946092409043946060727642704240515421))).map Grid.toRows)
private def box21932_10_gram29_run0 : Option (Grid 12) := box21932_10_gram29_run0Rows.map Grid.ofRows
private theorem box21932_10_gram29_run0_eq : (box21932_10_gram28_left.bind (run row21932Orientation.signs 10 0x9762946092409043946060727642704240515421)) = box21932_10_gram29_run0 := by decide +kernel

private theorem box21932_10_gram29_run : box21932_10_gram28_left.bind (run row21932Orientation.signs 10 0x9762946092409043946060727642704240515421) = box21932_10_gram29_run0 :=
  box21932_10_gram29_run0_eq

private def box21932_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram29_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21932_10_gram29_left : Option (Grid 12) := box21932_10_gram29_leftRows.map Grid.ofRows
private theorem box21932_10_gram29_left_eq : splitChild? row21932Orientation.signs box21932_10_gram29_run0 0 0 1 2 (76790338649063) false = box21932_10_gram29_left := by decide +kernel

private def box21932_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram29_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21932_10_gram29_right : Option (Grid 12) := box21932_10_gram29_rightRows.map Grid.ofRows
private theorem box21932_10_gram29_right_eq : splitChild? row21932Orientation.signs box21932_10_gram29_run0 0 0 1 2 (76790338649063) true = box21932_10_gram29_right := by decide +kernel

private def box21932_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram29_left.bind (run row21932Orientation.signs 32 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b0658674a2748493843281328032987182719460b6959543904397626541946095107164a74392439143b04390436072734261427042405154215321432150213210))).map Grid.toRows)
private def box21932_10_gram30_run0 : Option (Grid 12) := box21932_10_gram30_run0Rows.map Grid.ofRows
private theorem box21932_10_gram30_run0_eq : (box21932_10_gram29_left.bind (run row21932Orientation.signs 32 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b0658674a2748493843281328032987182719460b6959543904397626541946095107164a74392439143b04390436072734261427042405154215321432150213210)) = box21932_10_gram30_run0 := by decide +kernel

private def box21932_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram30_run0.bind (run row21932Orientation.signs 21 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b065))).map Grid.toRows)
private def box21932_10_gram30_run32 : Option (Grid 12) := box21932_10_gram30_run32Rows.map Grid.ofRows
private theorem box21932_10_gram30_run32_eq : (box21932_10_gram30_run0.bind (run row21932Orientation.signs 21 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b065)) = box21932_10_gram30_run32 := by decide +kernel

private theorem box21932_10_gram30_run : box21932_10_gram29_left.bind (run row21932Orientation.signs 53 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b0658674a2748493843281328032987182719460b6959543904397626541946095107164a74392439143b04390436072734261427042405154215321432150213210) = box21932_10_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b0658674a2748493843281328032987182719460b6959543904397626541946095107164a74392439143b04390436072734261427042405154215321432150213210 box21932_10_gram30_run0_eq (box21932_10_gram30_run32_eq)

def box21932_10_gram30 : Tree 12 := .close 53 0xb48585b4b8a4b854853284328271b4a0b49084bab865b065a0428532813286718271b690b490a086b0658674a2748493843281328032987182719460b6959543904397626541946095107164a74392439143b04390436072734261427042405154215321432150213210
private theorem box21932_10_gram30_checked : box21932_10_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram30_run (by decide +kernel)

private def box21932_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram29_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a0548532843281328271a587a086a7848493954390438672a04285327532843281328032987182719460a274a7439143904360727342714270425421732153214321502140213210))).map Grid.toRows)
private def box21932_10_gram31_run0 : Option (Grid 12) := box21932_10_gram31_run0Rows.map Grid.ofRows
private theorem box21932_10_gram31_run0_eq : (box21932_10_gram29_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a0548532843281328271a587a086a7848493954390438672a04285327532843281328032987182719460a274a7439143904360727342714270425421732153214321502140213210)) = box21932_10_gram31_run0 := by decide +kernel

private def box21932_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram31_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a054853284328132))).map Grid.toRows)
private def box21932_10_gram31_run32 : Option (Grid 12) := box21932_10_gram31_run32Rows.map Grid.ofRows
private theorem box21932_10_gram31_run32_eq : (box21932_10_gram31_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a054853284328132)) = box21932_10_gram31_run32 := by decide +kernel

private def box21932_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram31_run32.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054))).map Grid.toRows)
private def box21932_10_gram31_run64 : Option (Grid 12) := box21932_10_gram31_run64Rows.map Grid.ofRows
private theorem box21932_10_gram31_run64_eq : (box21932_10_gram31_run32.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054)) = box21932_10_gram31_run64 := by decide +kernel

private def box21932_10_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram31_run64.bind (run row21932Orientation.signs 9 0x95baa5b9a587a9b5a732a960a24095baa5b9))).map Grid.toRows)
private def box21932_10_gram31_run96 : Option (Grid 12) := box21932_10_gram31_run96Rows.map Grid.ofRows
private theorem box21932_10_gram31_run96_eq : (box21932_10_gram31_run64.bind (run row21932Orientation.signs 9 0x95baa5b9a587a9b5a732a960a24095baa5b9)) = box21932_10_gram31_run96 := by decide +kernel

private theorem box21932_10_gram31_run : box21932_10_gram29_right.bind (run row21932Orientation.signs 105 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a0548532843281328271a587a086a7848493954390438672a04285327532843281328032987182719460a274a7439143904360727342714270425421732153214321502140213210) = box21932_10_gram31_run96 :=
  run_from_eq row21932Orientation.signs 32 73 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a0548532843281328271a587a086a7848493954390438672a04285327532843281328032987182719460a274a7439143904360727342714270425421732153214321502140213210 box21932_10_gram31_run0_eq (run_from_eq row21932Orientation.signs 32 41 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a054853284328132 box21932_10_gram31_run32_eq (run_from_eq row21932Orientation.signs 32 9 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054 box21932_10_gram31_run64_eq (box21932_10_gram31_run96_eq)))

private def box21932_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram31_run96 0 0 2 4 (-80930303845702) false).map Grid.toRows)
private def box21932_10_gram31_left : Option (Grid 12) := box21932_10_gram31_leftRows.map Grid.ofRows
private theorem box21932_10_gram31_left_eq : splitChild? row21932Orientation.signs box21932_10_gram31_run96 0 0 2 4 (-80930303845702) false = box21932_10_gram31_left := by decide +kernel

private def box21932_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram31_run96 0 0 2 4 (-80930303845702) true).map Grid.toRows)
private def box21932_10_gram31_right : Option (Grid 12) := box21932_10_gram31_rightRows.map Grid.ofRows
private theorem box21932_10_gram31_right_eq : splitChild? row21932Orientation.signs box21932_10_gram31_run96 0 0 2 4 (-80930303845702) true = box21932_10_gram31_right := by decide +kernel

private def box21932_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram31_left.bind (run row21932Orientation.signs 8 0xa096a9b5a674a0549543764254214321))).map Grid.toRows)
private def box21932_10_gram32_run0 : Option (Grid 12) := box21932_10_gram32_run0Rows.map Grid.ofRows
private theorem box21932_10_gram32_run0_eq : (box21932_10_gram31_left.bind (run row21932Orientation.signs 8 0xa096a9b5a674a0549543764254214321)) = box21932_10_gram32_run0 := by decide +kernel

private theorem box21932_10_gram32_run : box21932_10_gram31_left.bind (run row21932Orientation.signs 8 0xa096a9b5a674a0549543764254214321) = box21932_10_gram32_run0 :=
  box21932_10_gram32_run0_eq

def box21932_10_gram32 : Tree 12 := .close 8 0xa096a9b5a674a0549543764254214321
private theorem box21932_10_gram32_checked : box21932_10_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram32_run (by decide +kernel)

private def box21932_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram31_right.bind (run row21932Orientation.signs 12 0xa096a9b5a674a05495439043607276427042542143214021))).map Grid.toRows)
private def box21932_10_gram33_run0 : Option (Grid 12) := box21932_10_gram33_run0Rows.map Grid.ofRows
private theorem box21932_10_gram33_run0_eq : (box21932_10_gram31_right.bind (run row21932Orientation.signs 12 0xa096a9b5a674a05495439043607276427042542143214021)) = box21932_10_gram33_run0 := by decide +kernel

private theorem box21932_10_gram33_run : box21932_10_gram31_right.bind (run row21932Orientation.signs 12 0xa096a9b5a674a05495439043607276427042542143214021) = box21932_10_gram33_run0 :=
  box21932_10_gram33_run0_eq

def box21932_10_gram33 : Tree 12 := .close 12 0xa096a9b5a674a05495439043607276427042542143214021
private theorem box21932_10_gram33_checked : box21932_10_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram33_run (by decide +kernel)

def box21932_10_gram31 : Tree 12 := .split 105 0x95baa5b9a587a9b5a732a960a24095baa5b9a587a9b5a054a042a732a960a24095baa5b9a587a9b5a274a054a342a042a73285328271a960a240a5b9a9b5a274a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a9b5a784a054a3428532843281328271a960a5b9a587a9b5a784a054a0428532843281328271a5b9a9b5a274a960a587a784a0548532843281328271a587a086a7848493954390438672a04285327532843281328032987182719460a274a7439143904360727342714270425421732153214321502140213210 2 4 (-80930303845702) box21932_10_gram32 box21932_10_gram33
private theorem box21932_10_gram31_checked : box21932_10_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram31_run box21932_10_gram31_left_eq box21932_10_gram31_right_eq box21932_10_gram32_checked box21932_10_gram33_checked

def box21932_10_gram29 : Tree 12 := .split 10 0x9762946092409043946060727642704240515421 1 2 (76790338649063) box21932_10_gram30 box21932_10_gram31
private theorem box21932_10_gram29_checked : box21932_10_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram29_run box21932_10_gram29_left_eq box21932_10_gram29_right_eq box21932_10_gram30_checked box21932_10_gram31_checked

private def box21932_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram28_right.bind (run row21932Orientation.signs 14 0x94609043946090439460a06460727642714261427042405154214321))).map Grid.toRows)
private def box21932_10_gram34_run0 : Option (Grid 12) := box21932_10_gram34_run0Rows.map Grid.ofRows
private theorem box21932_10_gram34_run0_eq : (box21932_10_gram28_right.bind (run row21932Orientation.signs 14 0x94609043946090439460a06460727642714261427042405154214321)) = box21932_10_gram34_run0 := by decide +kernel

private theorem box21932_10_gram34_run : box21932_10_gram28_right.bind (run row21932Orientation.signs 14 0x94609043946090439460a06460727642714261427042405154214321) = box21932_10_gram34_run0 :=
  box21932_10_gram34_run0_eq

private def box21932_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram34_run0 0 0 1 2 (76790338649063) false).map Grid.toRows)
private def box21932_10_gram34_left : Option (Grid 12) := box21932_10_gram34_leftRows.map Grid.ofRows
private theorem box21932_10_gram34_left_eq : splitChild? row21932Orientation.signs box21932_10_gram34_run0 0 0 1 2 (76790338649063) false = box21932_10_gram34_left := by decide +kernel

private def box21932_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram34_run0 0 0 1 2 (76790338649063) true).map Grid.toRows)
private def box21932_10_gram34_right : Option (Grid 12) := box21932_10_gram34_rightRows.map Grid.ofRows
private theorem box21932_10_gram34_right_eq : splitChild? row21932Orientation.signs box21932_10_gram34_run0 0 0 1 2 (76790338649063) true = box21932_10_gram34_right := by decide +kernel

private def box21932_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram34_left.bind (run row21932Orientation.signs 32 0x8432824184bab865b8a48532843281328271b690b49094608675b0659043853275328132827165419460b69571649543b04390437342614240516541542173215321432150213210))).map Grid.toRows)
private def box21932_10_gram35_run0 : Option (Grid 12) := box21932_10_gram35_run0Rows.map Grid.ofRows
private theorem box21932_10_gram35_run0_eq : (box21932_10_gram34_left.bind (run row21932Orientation.signs 32 0x8432824184bab865b8a48532843281328271b690b49094608675b0659043853275328132827165419460b69571649543b04390437342614240516541542173215321432150213210)) = box21932_10_gram35_run0 := by decide +kernel

private def box21932_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram35_run0.bind (run row21932Orientation.signs 4 0x8432824184bab865))).map Grid.toRows)
private def box21932_10_gram35_run32 : Option (Grid 12) := box21932_10_gram35_run32Rows.map Grid.ofRows
private theorem box21932_10_gram35_run32_eq : (box21932_10_gram35_run0.bind (run row21932Orientation.signs 4 0x8432824184bab865)) = box21932_10_gram35_run32 := by decide +kernel

private theorem box21932_10_gram35_run : box21932_10_gram34_left.bind (run row21932Orientation.signs 36 0x8432824184bab865b8a48532843281328271b690b49094608675b0659043853275328132827165419460b69571649543b04390437342614240516541542173215321432150213210) = box21932_10_gram35_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0x8432824184bab865b8a48532843281328271b690b49094608675b0659043853275328132827165419460b69571649543b04390437342614240516541542173215321432150213210 box21932_10_gram35_run0_eq (box21932_10_gram35_run32_eq)

def box21932_10_gram35 : Tree 12 := .close 36 0x8432824184bab865b8a48532843281328271b690b49094608675b0659043853275328132827165419460b69571649543b04390437342614240516541542173215321432150213210
private theorem box21932_10_gram35_checked : box21932_10_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram35_run (by decide +kernel)

private def box21932_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram34_right.bind (run row21932Orientation.signs 32 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543904385327532813280328671827165419460a940a0868675a1647164904360727342614270428532753281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_10_gram36_run0 : Option (Grid 12) := box21932_10_gram36_run0Rows.map Grid.ofRows
private theorem box21932_10_gram36_run0_eq : (box21932_10_gram34_right.bind (run row21932Orientation.signs 32 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543904385327532813280328671827165419460a940a0868675a1647164904360727342614270428532753281328032827140516541542173215321432150213210)) = box21932_10_gram36_run0 := by decide +kernel

private def box21932_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram36_run0.bind (run row21932Orientation.signs 31 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543))).map Grid.toRows)
private def box21932_10_gram36_run32 : Option (Grid 12) := box21932_10_gram36_run32Rows.map Grid.ofRows
private theorem box21932_10_gram36_run32_eq : (box21932_10_gram36_run0.bind (run row21932Orientation.signs 31 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543)) = box21932_10_gram36_run32 := by decide +kernel

private theorem box21932_10_gram36_run : box21932_10_gram34_right.bind (run row21932Orientation.signs 63 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543904385327532813280328671827165419460a940a0868675a1647164904360727342614270428532753281328032827140516541542173215321432150213210) = box21932_10_gram36_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543904385327532813280328671827165419460a940a0868675a1647164904360727342614270428532753281328032827140516541542173215321432150213210 box21932_10_gram36_run0_eq (box21932_10_gram36_run32_eq)

def box21932_10_gram36 : Tree 12 := .close 63 0x95baa5b9a58785a6a9b5867585a4a751a96095baa5b9a587a9b5a765a154a054853284328271a940a5b9a9b5a05495439460a940a5b9a586a08686759543904385327532813280328671827165419460a940a0868675a1647164904360727342614270428532753281328032827140516541542173215321432150213210
private theorem box21932_10_gram36_checked : box21932_10_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram36_run (by decide +kernel)

def box21932_10_gram34 : Tree 12 := .split 14 0x94609043946090439460a06460727642714261427042405154214321 1 2 (76790338649063) box21932_10_gram35 box21932_10_gram36
private theorem box21932_10_gram34_checked : box21932_10_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram34_run box21932_10_gram34_left_eq box21932_10_gram34_right_eq box21932_10_gram35_checked box21932_10_gram36_checked

def box21932_10_gram28 : Tree 12 := .split 1 0x6172 2 4 (-75791705211024) box21932_10_gram29 box21932_10_gram34
private theorem box21932_10_gram28_checked : box21932_10_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram28_run box21932_10_gram28_left_eq box21932_10_gram28_right_eq box21932_10_gram29_checked box21932_10_gram34_checked

def box21932_10_gram26 : Tree 12 := .split 3 0x764254324321 1 2 (69140022562974) box21932_10_gram27 box21932_10_gram28
private theorem box21932_10_gram26_checked : box21932_10_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram26_run box21932_10_gram26_left_eq box21932_10_gram26_right_eq box21932_10_gram27_checked box21932_10_gram28_checked

def box21932_10_gram16 : Tree 12 := .split 12 0x705132102153532132102153532150213210215332102153 2 4 (-86068902480379) box21932_10_gram17 box21932_10_gram26
theorem box21932_10_gram16_checked : box21932_10_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram16_run box21932_10_gram16_left_eq box21932_10_gram16_right_eq box21932_10_gram17_checked box21932_10_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
