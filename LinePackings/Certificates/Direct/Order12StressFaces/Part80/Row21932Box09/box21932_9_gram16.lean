module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds

/-! # Gram checks for row 21932 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram15_left.bind (run row21932Orientation.signs 11 0x32102153705153215021321021535321321021533210))).map Grid.toRows)
private def box21932_9_gram16_run0 : Option (Grid 12) := box21932_9_gram16_run0Rows.map Grid.ofRows
private theorem box21932_9_gram16_run0_eq : (box21932_9_gram15_left.bind (run row21932Orientation.signs 11 0x32102153705153215021321021535321321021533210)) = box21932_9_gram16_run0 := by decide +kernel

private theorem box21932_9_gram16_run : box21932_9_gram15_left.bind (run row21932Orientation.signs 11 0x32102153705153215021321021535321321021533210) = box21932_9_gram16_run0 :=
  box21932_9_gram16_run0_eq

private def box21932_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram16_run0 0 0 2 4 (-85777541549179) false).map Grid.toRows)
private def box21932_9_gram16_left : Option (Grid 12) := box21932_9_gram16_leftRows.map Grid.ofRows
private theorem box21932_9_gram16_left_eq : splitChild? row21932Orientation.signs box21932_9_gram16_run0 0 0 2 4 (-85777541549179) false = box21932_9_gram16_left := by decide +kernel

private def box21932_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram16_run0 0 0 2 4 (-85777541549179) true).map Grid.toRows)
private def box21932_9_gram16_right : Option (Grid 12) := box21932_9_gram16_rightRows.map Grid.ofRows
private theorem box21932_9_gram16_right_eq : splitChild? row21932Orientation.signs box21932_9_gram16_run0 0 0 2 4 (-85777541549179) true = box21932_9_gram16_right := by decide +kernel

private def box21932_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642))).map Grid.toRows)
private def box21932_9_gram17_run0 : Option (Grid 12) := box21932_9_gram17_run0Rows.map Grid.ofRows
private theorem box21932_9_gram17_run0_eq : (box21932_9_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642)) = box21932_9_gram17_run0 := by decide +kernel

private theorem box21932_9_gram17_run : box21932_9_gram16_left.bind (run row21932Orientation.signs 4 0x5431432143727642) = box21932_9_gram17_run0 :=
  box21932_9_gram17_run0_eq

private def box21932_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram17_run0 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21932_9_gram17_left : Option (Grid 12) := box21932_9_gram17_leftRows.map Grid.ofRows
private theorem box21932_9_gram17_left_eq : splitChild? row21932Orientation.signs box21932_9_gram17_run0 0 0 1 2 (68291037184777) false = box21932_9_gram17_left := by decide +kernel

private def box21932_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram17_run0 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21932_9_gram17_right : Option (Grid 12) := box21932_9_gram17_rightRows.map Grid.ofRows
private theorem box21932_9_gram17_right_eq : splitChild? row21932Orientation.signs box21932_9_gram17_run0 0 0 1 2 (68291037184777) true = box21932_9_gram17_right := by decide +kernel

private def box21932_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram17_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_9_gram18_run0 : Option (Grid 12) := box21932_9_gram18_run0Rows.map Grid.ofRows
private theorem box21932_9_gram18_run0_eq : (box21932_9_gram17_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_9_gram18_run0 := by decide +kernel

private theorem box21932_9_gram18_run : box21932_9_gram17_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_9_gram18_run0 :=
  box21932_9_gram18_run0_eq

def box21932_9_gram18 : Tree 12 := .close 2 0x31203251
private theorem box21932_9_gram18_checked : box21932_9_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram18_run (by decide +kernel)

private def box21932_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram17_right.bind (run row21932Orientation.signs 7 0x8271946061726072702140213210))).map Grid.toRows)
private def box21932_9_gram19_run0 : Option (Grid 12) := box21932_9_gram19_run0Rows.map Grid.ofRows
private theorem box21932_9_gram19_run0_eq : (box21932_9_gram17_right.bind (run row21932Orientation.signs 7 0x8271946061726072702140213210)) = box21932_9_gram19_run0 := by decide +kernel

private theorem box21932_9_gram19_run : box21932_9_gram17_right.bind (run row21932Orientation.signs 7 0x8271946061726072702140213210) = box21932_9_gram19_run0 :=
  box21932_9_gram19_run0_eq

private def box21932_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram19_run0 0 0 2 4 (-96187563997056) false).map Grid.toRows)
private def box21932_9_gram19_left : Option (Grid 12) := box21932_9_gram19_leftRows.map Grid.ofRows
private theorem box21932_9_gram19_left_eq : splitChild? row21932Orientation.signs box21932_9_gram19_run0 0 0 2 4 (-96187563997056) false = box21932_9_gram19_left := by decide +kernel

private def box21932_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram19_run0 0 0 2 4 (-96187563997056) true).map Grid.toRows)
private def box21932_9_gram19_right : Option (Grid 12) := box21932_9_gram19_rightRows.map Grid.ofRows
private theorem box21932_9_gram19_right_eq : splitChild? row21932Orientation.signs box21932_9_gram19_run0 0 0 2 4 (-96187563997056) true = box21932_9_gram19_right := by decide +kernel

private def box21932_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram19_left.bind (run row21932Orientation.signs 16 0x98718671a2747164a74386729762924391436072764273426142704243219240))).map Grid.toRows)
private def box21932_9_gram20_run0 : Option (Grid 12) := box21932_9_gram20_run0Rows.map Grid.ofRows
private theorem box21932_9_gram20_run0_eq : (box21932_9_gram19_left.bind (run row21932Orientation.signs 16 0x98718671a2747164a74386729762924391436072764273426142704243219240)) = box21932_9_gram20_run0 := by decide +kernel

private theorem box21932_9_gram20_run : box21932_9_gram19_left.bind (run row21932Orientation.signs 16 0x98718671a2747164a74386729762924391436072764273426142704243219240) = box21932_9_gram20_run0 :=
  box21932_9_gram20_run0_eq

private def box21932_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram20_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21932_9_gram20_left : Option (Grid 12) := box21932_9_gram20_leftRows.map Grid.ofRows
private theorem box21932_9_gram20_left_eq : splitChild? row21932Orientation.signs box21932_9_gram20_run0 0 0 1 2 (75959815560404) false = box21932_9_gram20_left := by decide +kernel

private def box21932_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram20_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21932_9_gram20_right : Option (Grid 12) := box21932_9_gram20_rightRows.map Grid.ofRows
private theorem box21932_9_gram20_right_eq : splitChild? row21932Orientation.signs box21932_9_gram20_run0 0 0 1 2 (75959815560404) true = box21932_9_gram20_right := by decide +kernel

private def box21932_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram20_left.bind (run row21932Orientation.signs 31 0xa096a9b5a05495baa5b9a9b5a674a7439543a5327321a96094609510a674a2747164a743a243a0439043a34273426142a042542153214321502140213210))).map Grid.toRows)
private def box21932_9_gram21_run0 : Option (Grid 12) := box21932_9_gram21_run0Rows.map Grid.ofRows
private theorem box21932_9_gram21_run0_eq : (box21932_9_gram20_left.bind (run row21932Orientation.signs 31 0xa096a9b5a05495baa5b9a9b5a674a7439543a5327321a96094609510a674a2747164a743a243a0439043a34273426142a042542153214321502140213210)) = box21932_9_gram21_run0 := by decide +kernel

private theorem box21932_9_gram21_run : box21932_9_gram20_left.bind (run row21932Orientation.signs 31 0xa096a9b5a05495baa5b9a9b5a674a7439543a5327321a96094609510a674a2747164a743a243a0439043a34273426142a042542153214321502140213210) = box21932_9_gram21_run0 :=
  box21932_9_gram21_run0_eq

def box21932_9_gram21 : Tree 12 := .close 31 0xa096a9b5a05495baa5b9a9b5a674a7439543a5327321a96094609510a674a2747164a743a243a0439043a34273426142a042542153214321502140213210
private theorem box21932_9_gram21_checked : box21932_9_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram21_run (by decide +kernel)

private def box21932_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram20_right.bind (run row21932Orientation.signs 32 0xa396a9b5a53295baa5b9a9b59543a342a5329571a96097609460a086a674a27471648693a743a2436372a3426142a0427532803282714031542173215321432170213210))).map Grid.toRows)
private def box21932_9_gram22_run0 : Option (Grid 12) := box21932_9_gram22_run0Rows.map Grid.ofRows
private theorem box21932_9_gram22_run0_eq : (box21932_9_gram20_right.bind (run row21932Orientation.signs 32 0xa396a9b5a53295baa5b9a9b59543a342a5329571a96097609460a086a674a27471648693a743a2436372a3426142a0427532803282714031542173215321432170213210)) = box21932_9_gram22_run0 := by decide +kernel

private def box21932_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram22_run0.bind (run row21932Orientation.signs 2 0xa396a9b5))).map Grid.toRows)
private def box21932_9_gram22_run32 : Option (Grid 12) := box21932_9_gram22_run32Rows.map Grid.ofRows
private theorem box21932_9_gram22_run32_eq : (box21932_9_gram22_run0.bind (run row21932Orientation.signs 2 0xa396a9b5)) = box21932_9_gram22_run32 := by decide +kernel

private theorem box21932_9_gram22_run : box21932_9_gram20_right.bind (run row21932Orientation.signs 34 0xa396a9b5a53295baa5b9a9b59543a342a5329571a96097609460a086a674a27471648693a743a2436372a3426142a0427532803282714031542173215321432170213210) = box21932_9_gram22_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0xa396a9b5a53295baa5b9a9b59543a342a5329571a96097609460a086a674a27471648693a743a2436372a3426142a0427532803282714031542173215321432170213210 box21932_9_gram22_run0_eq (box21932_9_gram22_run32_eq)

def box21932_9_gram22 : Tree 12 := .close 34 0xa396a9b5a53295baa5b9a9b59543a342a5329571a96097609460a086a674a27471648693a743a2436372a3426142a0427532803282714031542173215321432170213210
private theorem box21932_9_gram22_checked : box21932_9_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram22_run (by decide +kernel)

def box21932_9_gram20 : Tree 12 := .split 16 0x98718671a2747164a74386729762924391436072764273426142704243219240 1 2 (75959815560404) box21932_9_gram21 box21932_9_gram22
private theorem box21932_9_gram20_checked : box21932_9_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram20_run box21932_9_gram20_left_eq box21932_9_gram20_right_eq box21932_9_gram21_checked box21932_9_gram22_checked

private def box21932_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram19_right.bind (run row21932Orientation.signs 21 0x987197629143a042867197609460a274976492647164a743924390438672607276426142704243214021))).map Grid.toRows)
private def box21932_9_gram23_run0 : Option (Grid 12) := box21932_9_gram23_run0Rows.map Grid.ofRows
private theorem box21932_9_gram23_run0_eq : (box21932_9_gram19_right.bind (run row21932Orientation.signs 21 0x987197629143a042867197609460a274976492647164a743924390438672607276426142704243214021)) = box21932_9_gram23_run0 := by decide +kernel

private theorem box21932_9_gram23_run : box21932_9_gram19_right.bind (run row21932Orientation.signs 21 0x987197629143a042867197609460a274976492647164a743924390438672607276426142704243214021) = box21932_9_gram23_run0 :=
  box21932_9_gram23_run0_eq

private def box21932_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram23_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21932_9_gram23_left : Option (Grid 12) := box21932_9_gram23_leftRows.map Grid.ofRows
private theorem box21932_9_gram23_left_eq : splitChild? row21932Orientation.signs box21932_9_gram23_run0 0 0 1 2 (75959815560404) false = box21932_9_gram23_left := by decide +kernel

private def box21932_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram23_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21932_9_gram23_right : Option (Grid 12) := box21932_9_gram23_rightRows.map Grid.ofRows
private theorem box21932_9_gram23_right_eq : splitChild? row21932Orientation.signs box21932_9_gram23_run0 0 0 1 2 (75959815560404) true = box21932_9_gram23_right := by decide +kernel

private def box21932_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram23_left.bind (run row21932Orientation.signs 32 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671827165417321a96094609510a587a086a6748674a27471648493a743924391439043734261428532753284328132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_9_gram24_run0 : Option (Grid 12) := box21932_9_gram24_run0Rows.map Grid.ofRows
private theorem box21932_9_gram24_run0_eq : (box21932_9_gram23_left.bind (run row21932Orientation.signs 32 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671827165417321a96094609510a587a086a6748674a27471648493a743924391439043734261428532753284328132803282715421732153214321502140213210)) = box21932_9_gram24_run0 := by decide +kernel

private def box21932_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram24_run0.bind (run row21932Orientation.signs 32 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671))).map Grid.toRows)
private def box21932_9_gram24_run32 : Option (Grid 12) := box21932_9_gram24_run32Rows.map Grid.ofRows
private theorem box21932_9_gram24_run32_eq : (box21932_9_gram24_run0.bind (run row21932Orientation.signs 32 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671)) = box21932_9_gram24_run32 := by decide +kernel

private def box21932_9_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram24_run32.bind (run row21932Orientation.signs 16 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195ba))).map Grid.toRows)
private def box21932_9_gram24_run64 : Option (Grid 12) := box21932_9_gram24_run64Rows.map Grid.ofRows
private theorem box21932_9_gram24_run64_eq : (box21932_9_gram24_run32.bind (run row21932Orientation.signs 16 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195ba)) = box21932_9_gram24_run64 := by decide +kernel

private theorem box21932_9_gram24_run : box21932_9_gram23_left.bind (run row21932Orientation.signs 80 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671827165417321a96094609510a587a086a6748674a27471648493a743924391439043734261428532753284328132803282715421732153214321502140213210) = box21932_9_gram24_run64 :=
  run_from_eq row21932Orientation.signs 32 48 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671827165417321a96094609510a587a086a6748674a27471648493a743924391439043734261428532753284328132803282715421732153214321502140213210 box21932_9_gram24_run0_eq (run_from_eq row21932Orientation.signs 32 16 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671 box21932_9_gram24_run32_eq (box21932_9_gram24_run64_eq))

def box21932_9_gram24 : Tree 12 := .close 80 0xa395a985a38585a4a974976484939853a75397539453a38285329871827195baa5b9a587a9b5a765a674a753a2539762a342853281328271a940924095baa5b9a587a086a9b5a6748674a274a74395436572a042853275328432813280328671827165417321a96094609510a587a086a6748674a27471648493a743924391439043734261428532753284328132803282715421732153214321502140213210
private theorem box21932_9_gram24_checked : box21932_9_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram24_run (by decide +kernel)

private def box21932_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram23_right.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a0428532753281328032987186718271a960976094609510a587a086a674a27471648693a743914390436372a342734261428532753281328032827154217321532143217021502140213210))).map Grid.toRows)
private def box21932_9_gram25_run0 : Option (Grid 12) := box21932_9_gram25_run0Rows.map Grid.ofRows
private theorem box21932_9_gram25_run0_eq : (box21932_9_gram23_right.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a0428532753281328032987186718271a960976094609510a587a086a674a27471648693a743914390436372a342734261428532753281328032827154217321532143217021502140213210)) = box21932_9_gram25_run0 := by decide +kernel

private def box21932_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram25_run0.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a04285327532813280329871))).map Grid.toRows)
private def box21932_9_gram25_run32 : Option (Grid 12) := box21932_9_gram25_run32Rows.map Grid.ofRows
private theorem box21932_9_gram25_run32_eq : (box21932_9_gram25_run0.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a04285327532813280329871)) = box21932_9_gram25_run32 := by decide +kernel

private def box21932_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram25_run32.bind (run row21932Orientation.signs 3 0xa950a94095ba))).map Grid.toRows)
private def box21932_9_gram25_run64 : Option (Grid 12) := box21932_9_gram25_run64Rows.map Grid.ofRows
private theorem box21932_9_gram25_run64_eq : (box21932_9_gram25_run32.bind (run row21932Orientation.signs 3 0xa950a94095ba)) = box21932_9_gram25_run64 := by decide +kernel

private theorem box21932_9_gram25_run : box21932_9_gram23_right.bind (run row21932Orientation.signs 67 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a0428532753281328032987186718271a960976094609510a587a086a674a27471648693a743914390436372a342734261428532753281328032827154217321532143217021502140213210) = box21932_9_gram25_run64 :=
  run_from_eq row21932Orientation.signs 32 35 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a0428532753281328032987186718271a960976094609510a587a086a674a27471648693a743914390436372a342734261428532753281328032827154217321532143217021502140213210 box21932_9_gram25_run0_eq (run_from_eq row21932Orientation.signs 32 3 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a04285327532813280329871 box21932_9_gram25_run32_eq (box21932_9_gram25_run64_eq))

def box21932_9_gram25 : Tree 12 := .close 67 0xa950a94095baa5b9a587a096a9b5a674a054a75385328271a96095baa5b9a587a9b5a054853281328271a96095baa5b9a587a086a9b586939543a0428532753281328032987186718271a960976094609510a587a086a674a27471648693a743914390436372a342734261428532753281328032827154217321532143217021502140213210
private theorem box21932_9_gram25_checked : box21932_9_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram25_run (by decide +kernel)

def box21932_9_gram23 : Tree 12 := .split 21 0x987197629143a042867197609460a274976492647164a743924390438672607276426142704243214021 1 2 (75959815560404) box21932_9_gram24 box21932_9_gram25
private theorem box21932_9_gram23_checked : box21932_9_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram23_run box21932_9_gram23_left_eq box21932_9_gram23_right_eq box21932_9_gram24_checked box21932_9_gram25_checked

def box21932_9_gram19 : Tree 12 := .split 7 0x8271946061726072702140213210 2 4 (-96187563997056) box21932_9_gram20 box21932_9_gram23
private theorem box21932_9_gram19_checked : box21932_9_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram19_run box21932_9_gram19_left_eq box21932_9_gram19_right_eq box21932_9_gram20_checked box21932_9_gram23_checked

def box21932_9_gram17 : Tree 12 := .split 4 0x5431432143727642 1 2 (68291037184777) box21932_9_gram18 box21932_9_gram19
private theorem box21932_9_gram17_checked : box21932_9_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram17_run box21932_9_gram17_left_eq box21932_9_gram17_right_eq box21932_9_gram18_checked box21932_9_gram19_checked

private def box21932_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321))).map Grid.toRows)
private def box21932_9_gram26_run0 : Option (Grid 12) := box21932_9_gram26_run0Rows.map Grid.ofRows
private theorem box21932_9_gram26_run0_eq : (box21932_9_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321)) = box21932_9_gram26_run0 := by decide +kernel

private theorem box21932_9_gram26_run : box21932_9_gram16_right.bind (run row21932Orientation.signs 4 0x6172764254314321) = box21932_9_gram26_run0 :=
  box21932_9_gram26_run0_eq

private def box21932_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram26_run0 0 0 1 2 (68291037184777) false).map Grid.toRows)
private def box21932_9_gram26_left : Option (Grid 12) := box21932_9_gram26_leftRows.map Grid.ofRows
private theorem box21932_9_gram26_left_eq : splitChild? row21932Orientation.signs box21932_9_gram26_run0 0 0 1 2 (68291037184777) false = box21932_9_gram26_left := by decide +kernel

private def box21932_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram26_run0 0 0 1 2 (68291037184777) true).map Grid.toRows)
private def box21932_9_gram26_right : Option (Grid 12) := box21932_9_gram26_rightRows.map Grid.ofRows
private theorem box21932_9_gram26_right_eq : splitChild? row21932Orientation.signs box21932_9_gram26_run0 0 0 1 2 (68291037184777) true = box21932_9_gram26_right := by decide +kernel

private def box21932_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram26_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_9_gram27_run0 : Option (Grid 12) := box21932_9_gram27_run0Rows.map Grid.ofRows
private theorem box21932_9_gram27_run0_eq : (box21932_9_gram26_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_9_gram27_run0 := by decide +kernel

private theorem box21932_9_gram27_run : box21932_9_gram26_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_9_gram27_run0 :=
  box21932_9_gram27_run0_eq

def box21932_9_gram27 : Tree 12 := .close 2 0x31203251
private theorem box21932_9_gram27_checked : box21932_9_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram27_run (by decide +kernel)

private def box21932_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram26_right.bind (run row21932Orientation.signs 1 0x3210))).map Grid.toRows)
private def box21932_9_gram28_run0 : Option (Grid 12) := box21932_9_gram28_run0Rows.map Grid.ofRows
private theorem box21932_9_gram28_run0_eq : (box21932_9_gram26_right.bind (run row21932Orientation.signs 1 0x3210)) = box21932_9_gram28_run0 := by decide +kernel

private theorem box21932_9_gram28_run : box21932_9_gram26_right.bind (run row21932Orientation.signs 1 0x3210) = box21932_9_gram28_run0 :=
  box21932_9_gram28_run0_eq

private def box21932_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram28_run0 0 0 2 4 (-75367519101302) false).map Grid.toRows)
private def box21932_9_gram28_left : Option (Grid 12) := box21932_9_gram28_leftRows.map Grid.ofRows
private theorem box21932_9_gram28_left_eq : splitChild? row21932Orientation.signs box21932_9_gram28_run0 0 0 2 4 (-75367519101302) false = box21932_9_gram28_left := by decide +kernel

private def box21932_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram28_run0 0 0 2 4 (-75367519101302) true).map Grid.toRows)
private def box21932_9_gram28_right : Option (Grid 12) := box21932_9_gram28_rightRows.map Grid.ofRows
private theorem box21932_9_gram28_right_eq : splitChild? row21932Orientation.signs box21932_9_gram28_run0 0 0 2 4 (-75367519101302) true = box21932_9_gram28_right := by decide +kernel

private def box21932_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram28_left.bind (run row21932Orientation.signs 11 0x97629460924090439460607276427142704240515421))).map Grid.toRows)
private def box21932_9_gram29_run0 : Option (Grid 12) := box21932_9_gram29_run0Rows.map Grid.ofRows
private theorem box21932_9_gram29_run0_eq : (box21932_9_gram28_left.bind (run row21932Orientation.signs 11 0x97629460924090439460607276427142704240515421)) = box21932_9_gram29_run0 := by decide +kernel

private theorem box21932_9_gram29_run : box21932_9_gram28_left.bind (run row21932Orientation.signs 11 0x97629460924090439460607276427142704240515421) = box21932_9_gram29_run0 :=
  box21932_9_gram29_run0_eq

private def box21932_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram29_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21932_9_gram29_left : Option (Grid 12) := box21932_9_gram29_leftRows.map Grid.ofRows
private theorem box21932_9_gram29_left_eq : splitChild? row21932Orientation.signs box21932_9_gram29_run0 0 0 1 2 (75959815560404) false = box21932_9_gram29_left := by decide +kernel

private def box21932_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram29_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21932_9_gram29_right : Option (Grid 12) := box21932_9_gram29_rightRows.map Grid.ofRows
private theorem box21932_9_gram29_right_eq : splitChild? row21932Orientation.signs box21932_9_gram29_run0 0 0 1 2 (75959815560404) true = box21932_9_gram29_right := by decide +kernel

private def box21932_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram29_left.bind (run row21932Orientation.signs 32 0x8432824184bab865b8a48532813286718271b690b490b0658674843281328271b695954390438132827165419460951071649143b0439043607261427042405154215321432150213210))).map Grid.toRows)
private def box21932_9_gram30_run0 : Option (Grid 12) := box21932_9_gram30_run0Rows.map Grid.ofRows
private theorem box21932_9_gram30_run0_eq : (box21932_9_gram29_left.bind (run row21932Orientation.signs 32 0x8432824184bab865b8a48532813286718271b690b490b0658674843281328271b695954390438132827165419460951071649143b0439043607261427042405154215321432150213210)) = box21932_9_gram30_run0 := by decide +kernel

private def box21932_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram30_run0.bind (run row21932Orientation.signs 5 0x8432824184bab865b8a4))).map Grid.toRows)
private def box21932_9_gram30_run32 : Option (Grid 12) := box21932_9_gram30_run32Rows.map Grid.ofRows
private theorem box21932_9_gram30_run32_eq : (box21932_9_gram30_run0.bind (run row21932Orientation.signs 5 0x8432824184bab865b8a4)) = box21932_9_gram30_run32 := by decide +kernel

private theorem box21932_9_gram30_run : box21932_9_gram29_left.bind (run row21932Orientation.signs 37 0x8432824184bab865b8a48532813286718271b690b490b0658674843281328271b695954390438132827165419460951071649143b0439043607261427042405154215321432150213210) = box21932_9_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x8432824184bab865b8a48532813286718271b690b490b0658674843281328271b695954390438132827165419460951071649143b0439043607261427042405154215321432150213210 box21932_9_gram30_run0_eq (box21932_9_gram30_run32_eq)

def box21932_9_gram30 : Tree 12 := .close 37 0x8432824184bab865b8a48532813286718271b690b490b0658674843281328271b695954390438132827165419460951071649143b0439043607261427042405154215321432150213210
private theorem box21932_9_gram30_checked : box21932_9_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram30_run (by decide +kernel)

private def box21932_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram29_right.bind (run row21932Orientation.signs 32 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784849391439043a042853275328432813280329871867182719460a274a74391439043867260727342714261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_9_gram31_run0 : Option (Grid 12) := box21932_9_gram31_run0Rows.map Grid.ofRows
private theorem box21932_9_gram31_run0_eq : (box21932_9_gram29_right.bind (run row21932Orientation.signs 32 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784849391439043a042853275328432813280329871867182719460a274a74391439043867260727342714261427042813282714051542173215321432150213210)) = box21932_9_gram31_run0 := by decide +kernel

private def box21932_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram31_run0.bind (run row21932Orientation.signs 32 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784))).map Grid.toRows)
private def box21932_9_gram31_run32 : Option (Grid 12) := box21932_9_gram31_run32Rows.map Grid.ofRows
private theorem box21932_9_gram31_run32_eq : (box21932_9_gram31_run0.bind (run row21932Orientation.signs 32 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784)) = box21932_9_gram31_run32 := by decide +kernel

private def box21932_9_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram31_run32.bind (run row21932Orientation.signs 20 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271))).map Grid.toRows)
private def box21932_9_gram31_run64 : Option (Grid 12) := box21932_9_gram31_run64Rows.map Grid.ofRows
private theorem box21932_9_gram31_run64_eq : (box21932_9_gram31_run32.bind (run row21932Orientation.signs 20 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271)) = box21932_9_gram31_run64 := by decide +kernel

private theorem box21932_9_gram31_run : box21932_9_gram29_right.bind (run row21932Orientation.signs 84 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784849391439043a042853275328432813280329871867182719460a274a74391439043867260727342714261427042813282714051542173215321432150213210) = box21932_9_gram31_run64 :=
  run_from_eq row21932Orientation.signs 32 52 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784849391439043a042853275328432813280329871867182719460a274a74391439043867260727342714261427042813282714051542173215321432150213210 box21932_9_gram31_run0_eq (run_from_eq row21932Orientation.signs 32 20 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784 box21932_9_gram31_run32_eq (box21932_9_gram31_run64_eq))

def box21932_9_gram31 : Tree 12 := .close 84 0xa382a352a251a5b9a587a187a9b5a274a754a751a96095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a9b5a0548132a960a5b9a587a9b5a784a054a342a142a0428432a960a5b9a587a9b5a274a054954385328271a96094609510a587a086a784849391439043a042853275328432813280329871867182719460a274a74391439043867260727342714261427042813282714051542173215321432150213210
private theorem box21932_9_gram31_checked : box21932_9_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram31_run (by decide +kernel)

def box21932_9_gram29 : Tree 12 := .split 11 0x97629460924090439460607276427142704240515421 1 2 (75959815560404) box21932_9_gram30 box21932_9_gram31
private theorem box21932_9_gram29_checked : box21932_9_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram29_run box21932_9_gram29_left_eq box21932_9_gram29_right_eq box21932_9_gram30_checked box21932_9_gram31_checked

private def box21932_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram28_right.bind (run row21932Orientation.signs 16 0x97629460924090439460904394607164a0646072764261427042405154214321))).map Grid.toRows)
private def box21932_9_gram32_run0 : Option (Grid 12) := box21932_9_gram32_run0Rows.map Grid.ofRows
private theorem box21932_9_gram32_run0_eq : (box21932_9_gram28_right.bind (run row21932Orientation.signs 16 0x97629460924090439460904394607164a0646072764261427042405154214321)) = box21932_9_gram32_run0 := by decide +kernel

private theorem box21932_9_gram32_run : box21932_9_gram28_right.bind (run row21932Orientation.signs 16 0x97629460924090439460904394607164a0646072764261427042405154214321) = box21932_9_gram32_run0 :=
  box21932_9_gram32_run0_eq

private def box21932_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram32_run0 0 0 1 2 (75959815560404) false).map Grid.toRows)
private def box21932_9_gram32_left : Option (Grid 12) := box21932_9_gram32_leftRows.map Grid.ofRows
private theorem box21932_9_gram32_left_eq : splitChild? row21932Orientation.signs box21932_9_gram32_run0 0 0 1 2 (75959815560404) false = box21932_9_gram32_left := by decide +kernel

private def box21932_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram32_run0 0 0 1 2 (75959815560404) true).map Grid.toRows)
private def box21932_9_gram32_right : Option (Grid 12) := box21932_9_gram32_rightRows.map Grid.ofRows
private theorem box21932_9_gram32_right_eq : splitChild? row21932Orientation.signs box21932_9_gram32_run0 0 0 1 2 (75959815560404) true = box21932_9_gram32_right := by decide +kernel

private def box21932_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram32_left.bind (run row21932Orientation.signs 32 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a065867484939543914390439762853275328432813298718271654173219460a9409240a586a086b695867586747164954392439143b043904360726142704285327532843281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_9_gram33_run0 : Option (Grid 12) := box21932_9_gram33_run0Rows.map Grid.ofRows
private theorem box21932_9_gram33_run0_eq : (box21932_9_gram32_left.bind (run row21932Orientation.signs 32 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a065867484939543914390439762853275328432813298718271654173219460a9409240a586a086b695867586747164954392439143b043904360726142704285327532843281328032827140516541542173215321432150213210)) = box21932_9_gram33_run0 := by decide +kernel

private def box21932_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram33_run0.bind (run row21932Orientation.signs 32 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a0658674849395439143904397628532753284328132987182716541))).map Grid.toRows)
private def box21932_9_gram33_run32 : Option (Grid 12) := box21932_9_gram33_run32Rows.map Grid.ofRows
private theorem box21932_9_gram33_run32_eq : (box21932_9_gram33_run0.bind (run row21932Orientation.signs 32 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a0658674849395439143904397628532753284328132987182716541)) = box21932_9_gram33_run32 := by decide +kernel

private def box21932_9_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram33_run32.bind (run row21932Orientation.signs 2 0x86b586a5))).map Grid.toRows)
private def box21932_9_gram33_run64 : Option (Grid 12) := box21932_9_gram33_run64Rows.map Grid.ofRows
private theorem box21932_9_gram33_run64_eq : (box21932_9_gram33_run32.bind (run row21932Orientation.signs 2 0x86b586a5)) = box21932_9_gram33_run64 := by decide +kernel

private theorem box21932_9_gram33_run : box21932_9_gram32_left.bind (run row21932Orientation.signs 66 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a065867484939543914390439762853275328432813298718271654173219460a9409240a586a086b695867586747164954392439143b043904360726142704285327532843281328032827140516541542173215321432150213210) = box21932_9_gram33_run64 :=
  run_from_eq row21932Orientation.signs 32 34 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a065867484939543914390439762853275328432813298718271654173219460a9409240a586a086b695867586747164954392439143b043904360726142704285327532843281328032827140516541542173215321432150213210 box21932_9_gram33_run0_eq (run_from_eq row21932Orientation.signs 32 2 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a0658674849395439143904397628532753284328132987182716541 box21932_9_gram33_run32_eq (box21932_9_gram33_run64_eq))

def box21932_9_gram33 : Tree 12 := .close 66 0x86b586a5b685b8a485a484938532843298718271b4a0b690b4909460a5b9a0b9a086a9b58675b065a065867484939543914390439762853275328432813298718271654173219460a9409240a586a086b695867586747164954392439143b043904360726142704285327532843281328032827140516541542173215321432150213210
private theorem box21932_9_gram33_checked : box21932_9_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram33_run (by decide +kernel)

private def box21932_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram32_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675954390438532753280328671827165419460a940a586a08686757164904360727342614270428532753281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_9_gram34_run0 : Option (Grid 12) := box21932_9_gram34_run0Rows.map Grid.ofRows
private theorem box21932_9_gram34_run0_eq : (box21932_9_gram32_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675954390438532753280328671827165419460a940a586a08686757164904360727342614270428532753281328032827140516541542173215321432150213210)) = box21932_9_gram34_run0 := by decide +kernel

private def box21932_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram34_run0.bind (run row21932Orientation.signs 12 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675))).map Grid.toRows)
private def box21932_9_gram34_run32 : Option (Grid 12) := box21932_9_gram34_run32Rows.map Grid.ofRows
private theorem box21932_9_gram34_run32_eq : (box21932_9_gram34_run0.bind (run row21932Orientation.signs 12 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675)) = box21932_9_gram34_run32 := by decide +kernel

private theorem box21932_9_gram34_run : box21932_9_gram32_right.bind (run row21932Orientation.signs 44 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675954390438532753280328671827165419460a940a586a08686757164904360727342614270428532753281328032827140516541542173215321432150213210) = box21932_9_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675954390438532753280328671827165419460a940a586a08686757164904360727342614270428532753281328032827140516541542173215321432150213210 box21932_9_gram34_run0_eq (box21932_9_gram34_run32_eq)

def box21932_9_gram34 : Tree 12 := .close 44 0xa096a9b5a05495baa5b9a9b5a940a5b9a586a086a9b58675954390438532753280328671827165419460a940a586a08686757164904360727342614270428532753281328032827140516541542173215321432150213210
private theorem box21932_9_gram34_checked : box21932_9_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram34_run (by decide +kernel)

def box21932_9_gram32 : Tree 12 := .split 16 0x97629460924090439460904394607164a0646072764261427042405154214321 1 2 (75959815560404) box21932_9_gram33 box21932_9_gram34
private theorem box21932_9_gram32_checked : box21932_9_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram32_run box21932_9_gram32_left_eq box21932_9_gram32_right_eq box21932_9_gram33_checked box21932_9_gram34_checked

def box21932_9_gram28 : Tree 12 := .split 1 0x3210 2 4 (-75367519101302) box21932_9_gram29 box21932_9_gram32
private theorem box21932_9_gram28_checked : box21932_9_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram28_run box21932_9_gram28_left_eq box21932_9_gram28_right_eq box21932_9_gram29_checked box21932_9_gram32_checked

def box21932_9_gram26 : Tree 12 := .split 4 0x6172764254314321 1 2 (68291037184777) box21932_9_gram27 box21932_9_gram28
private theorem box21932_9_gram26_checked : box21932_9_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram26_run box21932_9_gram26_left_eq box21932_9_gram26_right_eq box21932_9_gram27_checked box21932_9_gram28_checked

def box21932_9_gram16 : Tree 12 := .split 11 0x32102153705153215021321021535321321021533210 2 4 (-85777541549179) box21932_9_gram17 box21932_9_gram26
theorem box21932_9_gram16_checked : box21932_9_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram16_run box21932_9_gram16_left_eq box21932_9_gram16_right_eq box21932_9_gram17_checked box21932_9_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
