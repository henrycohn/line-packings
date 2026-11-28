module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box06.Bounds

/-! # Gram checks for row 21932 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram15_left.bind (run row21932Orientation.signs 20 0x32102153705153215021321021535321215343723210215353213210215353213210215332515321))).map Grid.toRows)
private def box21932_6_gram16_run0 : Option (Grid 12) := box21932_6_gram16_run0Rows.map Grid.ofRows
private theorem box21932_6_gram16_run0_eq : (box21932_6_gram15_left.bind (run row21932Orientation.signs 20 0x32102153705153215021321021535321215343723210215353213210215353213210215332515321)) = box21932_6_gram16_run0 := by decide +kernel

private theorem box21932_6_gram16_run : box21932_6_gram15_left.bind (run row21932Orientation.signs 20 0x32102153705153215021321021535321215343723210215353213210215353213210215332515321) = box21932_6_gram16_run0 :=
  box21932_6_gram16_run0_eq

private def box21932_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram16_run0 0 0 2 4 (-84690924238874) false).map Grid.toRows)
private def box21932_6_gram16_left : Option (Grid 12) := box21932_6_gram16_leftRows.map Grid.ofRows
private theorem box21932_6_gram16_left_eq : splitChild? row21932Orientation.signs box21932_6_gram16_run0 0 0 2 4 (-84690924238874) false = box21932_6_gram16_left := by decide +kernel

private def box21932_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram16_run0 0 0 2 4 (-84690924238874) true).map Grid.toRows)
private def box21932_6_gram16_right : Option (Grid 12) := box21932_6_gram16_rightRows.map Grid.ofRows
private theorem box21932_6_gram16_right_eq : splitChild? row21932Orientation.signs box21932_6_gram16_run0 0 0 2 4 (-84690924238874) true = box21932_6_gram16_right := by decide +kernel

private def box21932_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram16_left.bind (run row21932Orientation.signs 3 0x764254324321))).map Grid.toRows)
private def box21932_6_gram17_run0 : Option (Grid 12) := box21932_6_gram17_run0Rows.map Grid.ofRows
private theorem box21932_6_gram17_run0_eq : (box21932_6_gram16_left.bind (run row21932Orientation.signs 3 0x764254324321)) = box21932_6_gram17_run0 := by decide +kernel

private theorem box21932_6_gram17_run : box21932_6_gram16_left.bind (run row21932Orientation.signs 3 0x764254324321) = box21932_6_gram17_run0 :=
  box21932_6_gram17_run0_eq

private def box21932_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram17_run0 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21932_6_gram17_left : Option (Grid 12) := box21932_6_gram17_leftRows.map Grid.ofRows
private theorem box21932_6_gram17_left_eq : splitChild? row21932Orientation.signs box21932_6_gram17_run0 0 0 1 2 (65765476617126) false = box21932_6_gram17_left := by decide +kernel

private def box21932_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram17_run0 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21932_6_gram17_right : Option (Grid 12) := box21932_6_gram17_rightRows.map Grid.ofRows
private theorem box21932_6_gram17_right_eq : splitChild? row21932Orientation.signs box21932_6_gram17_run0 0 0 1 2 (65765476617126) true = box21932_6_gram17_right := by decide +kernel

private def box21932_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram17_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_6_gram18_run0 : Option (Grid 12) := box21932_6_gram18_run0Rows.map Grid.ofRows
private theorem box21932_6_gram18_run0_eq : (box21932_6_gram17_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_6_gram18_run0 := by decide +kernel

private theorem box21932_6_gram18_run : box21932_6_gram17_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_6_gram18_run0 :=
  box21932_6_gram18_run0_eq

def box21932_6_gram18 : Tree 12 := .close 2 0x31203251
private theorem box21932_6_gram18_checked : box21932_6_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram18_run (by decide +kernel)

private def box21932_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram17_right.bind (run row21932Orientation.signs 5 0x61729460532140213210))).map Grid.toRows)
private def box21932_6_gram19_run0 : Option (Grid 12) := box21932_6_gram19_run0Rows.map Grid.ofRows
private theorem box21932_6_gram19_run0_eq : (box21932_6_gram17_right.bind (run row21932Orientation.signs 5 0x61729460532140213210)) = box21932_6_gram19_run0 := by decide +kernel

private theorem box21932_6_gram19_run : box21932_6_gram17_right.bind (run row21932Orientation.signs 5 0x61729460532140213210) = box21932_6_gram19_run0 :=
  box21932_6_gram19_run0_eq

private def box21932_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram19_run0 0 0 2 4 (-95462060264357) false).map Grid.toRows)
private def box21932_6_gram19_left : Option (Grid 12) := box21932_6_gram19_leftRows.map Grid.ofRows
private theorem box21932_6_gram19_left_eq : splitChild? row21932Orientation.signs box21932_6_gram19_run0 0 0 2 4 (-95462060264357) false = box21932_6_gram19_left := by decide +kernel

private def box21932_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram19_run0 0 0 2 4 (-95462060264357) true).map Grid.toRows)
private def box21932_6_gram19_right : Option (Grid 12) := box21932_6_gram19_rightRows.map Grid.ofRows
private theorem box21932_6_gram19_right_eq : splitChild? row21932Orientation.signs box21932_6_gram19_run0 0 0 2 4 (-95462060264357) true = box21932_6_gram19_right := by decide +kernel

private def box21932_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram19_left.bind (run row21932Orientation.signs 32 0x81328271a086a674a27471648693a74363726172a342a042813280329871867182717321a2748132827197609460716486939163a743637260729762764261427042432140219240))).map Grid.toRows)
private def box21932_6_gram20_run0 : Option (Grid 12) := box21932_6_gram20_run0Rows.map Grid.ofRows
private theorem box21932_6_gram20_run0_eq : (box21932_6_gram19_left.bind (run row21932Orientation.signs 32 0x81328271a086a674a27471648693a74363726172a342a042813280329871867182717321a2748132827197609460716486939163a743637260729762764261427042432140219240)) = box21932_6_gram20_run0 := by decide +kernel

private def box21932_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram20_run0.bind (run row21932Orientation.signs 4 0x81328271a086a674))).map Grid.toRows)
private def box21932_6_gram20_run32 : Option (Grid 12) := box21932_6_gram20_run32Rows.map Grid.ofRows
private theorem box21932_6_gram20_run32_eq : (box21932_6_gram20_run0.bind (run row21932Orientation.signs 4 0x81328271a086a674)) = box21932_6_gram20_run32 := by decide +kernel

private theorem box21932_6_gram20_run : box21932_6_gram19_left.bind (run row21932Orientation.signs 36 0x81328271a086a674a27471648693a74363726172a342a042813280329871867182717321a2748132827197609460716486939163a743637260729762764261427042432140219240) = box21932_6_gram20_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0x81328271a086a674a27471648693a74363726172a342a042813280329871867182717321a2748132827197609460716486939163a743637260729762764261427042432140219240 box21932_6_gram20_run0_eq (box21932_6_gram20_run32_eq)

private def box21932_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram20_run32 0 0 1 2 (73499746808604) false).map Grid.toRows)
private def box21932_6_gram20_left : Option (Grid 12) := box21932_6_gram20_leftRows.map Grid.ofRows
private theorem box21932_6_gram20_left_eq : splitChild? row21932Orientation.signs box21932_6_gram20_run32 0 0 1 2 (73499746808604) false = box21932_6_gram20_left := by decide +kernel

private def box21932_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram20_run32 0 0 1 2 (73499746808604) true).map Grid.toRows)
private def box21932_6_gram20_right : Option (Grid 12) := box21932_6_gram20_rightRows.map Grid.ofRows
private theorem box21932_6_gram20_right_eq : splitChild? row21932Orientation.signs box21932_6_gram20_run32 0 0 1 2 (73499746808604) true = box21932_6_gram20_right := by decide +kernel

private def box21932_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram20_left.bind (run row21932Orientation.signs 32 0x32a8a396a296a9b5a6749283a75395436372a342827173219460924095baa5b9a586a9b5a674a574a27471648693a74395439043657263726172a53285327532813286718271654154217321532143214021a9603210))).map Grid.toRows)
private def box21932_6_gram21_run0 : Option (Grid 12) := box21932_6_gram21_run0Rows.map Grid.ofRows
private theorem box21932_6_gram21_run0_eq : (box21932_6_gram20_left.bind (run row21932Orientation.signs 32 0x32a8a396a296a9b5a6749283a75395436372a342827173219460924095baa5b9a586a9b5a674a574a27471648693a74395439043657263726172a53285327532813286718271654154217321532143214021a9603210)) = box21932_6_gram21_run0 := by decide +kernel

private def box21932_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram21_run0.bind (run row21932Orientation.signs 11 0x32a8a396a296a9b5a6749283a75395436372a3428271))).map Grid.toRows)
private def box21932_6_gram21_run32 : Option (Grid 12) := box21932_6_gram21_run32Rows.map Grid.ofRows
private theorem box21932_6_gram21_run32_eq : (box21932_6_gram21_run0.bind (run row21932Orientation.signs 11 0x32a8a396a296a9b5a6749283a75395436372a3428271)) = box21932_6_gram21_run32 := by decide +kernel

private theorem box21932_6_gram21_run : box21932_6_gram20_left.bind (run row21932Orientation.signs 43 0x32a8a396a296a9b5a6749283a75395436372a342827173219460924095baa5b9a586a9b5a674a574a27471648693a74395439043657263726172a53285327532813286718271654154217321532143214021a9603210) = box21932_6_gram21_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0x32a8a396a296a9b5a6749283a75395436372a342827173219460924095baa5b9a586a9b5a674a574a27471648693a74395439043657263726172a53285327532813286718271654154217321532143214021a9603210 box21932_6_gram21_run0_eq (box21932_6_gram21_run32_eq)

def box21932_6_gram21 : Tree 12 := .close 43 0x32a8a396a296a9b5a6749283a75395436372a342827173219460924095baa5b9a586a9b5a674a574a27471648693a74395439043657263726172a53285327532813286718271654154217321532143214021a9603210
private theorem box21932_6_gram21_checked : box21932_6_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram21_run (by decide +kernel)

private def box21932_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram20_right.bind (run row21932Orientation.signs 29 0xa396a9b5a67495436372a532946095baa5b9a587a9b5a574a274a7439543a243a342a532853275329571827140317521542173214321a9603210))).map Grid.toRows)
private def box21932_6_gram22_run0 : Option (Grid 12) := box21932_6_gram22_run0Rows.map Grid.ofRows
private theorem box21932_6_gram22_run0_eq : (box21932_6_gram20_right.bind (run row21932Orientation.signs 29 0xa396a9b5a67495436372a532946095baa5b9a587a9b5a574a274a7439543a243a342a532853275329571827140317521542173214321a9603210)) = box21932_6_gram22_run0 := by decide +kernel

private theorem box21932_6_gram22_run : box21932_6_gram20_right.bind (run row21932Orientation.signs 29 0xa396a9b5a67495436372a532946095baa5b9a587a9b5a574a274a7439543a243a342a532853275329571827140317521542173214321a9603210) = box21932_6_gram22_run0 :=
  box21932_6_gram22_run0_eq

def box21932_6_gram22 : Tree 12 := .close 29 0xa396a9b5a67495436372a532946095baa5b9a587a9b5a574a274a7439543a243a342a532853275329571827140317521542173214321a9603210
private theorem box21932_6_gram22_checked : box21932_6_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram22_run (by decide +kernel)

def box21932_6_gram20 : Tree 12 := .split 36 0x81328271a086a674a27471648693a74363726172a342a042813280329871867182717321a2748132827197609460716486939163a743637260729762764261427042432140219240 1 2 (73499746808604) box21932_6_gram21 box21932_6_gram22
private theorem box21932_6_gram20_checked : box21932_6_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram20_run box21932_6_gram20_left_eq box21932_6_gram20_right_eq box21932_6_gram21_checked box21932_6_gram22_checked

private def box21932_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram19_right.bind (run row21932Orientation.signs 32 0xa587a0868693803298718671867263729762a042a5328532753281328271732194609260a2747164a743a24392439143904360727642a342734261427042405154214321))).map Grid.toRows)
private def box21932_6_gram23_run0 : Option (Grid 12) := box21932_6_gram23_run0Rows.map Grid.ofRows
private theorem box21932_6_gram23_run0_eq : (box21932_6_gram19_right.bind (run row21932Orientation.signs 32 0xa587a0868693803298718671867263729762a042a5328532753281328271732194609260a2747164a743a24392439143904360727642a342734261427042405154214321)) = box21932_6_gram23_run0 := by decide +kernel

private def box21932_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram23_run0.bind (run row21932Orientation.signs 2 0xa587a086))).map Grid.toRows)
private def box21932_6_gram23_run32 : Option (Grid 12) := box21932_6_gram23_run32Rows.map Grid.ofRows
private theorem box21932_6_gram23_run32_eq : (box21932_6_gram23_run0.bind (run row21932Orientation.signs 2 0xa587a086)) = box21932_6_gram23_run32 := by decide +kernel

private theorem box21932_6_gram23_run : box21932_6_gram19_right.bind (run row21932Orientation.signs 34 0xa587a0868693803298718671867263729762a042a5328532753281328271732194609260a2747164a743a24392439143904360727642a342734261427042405154214321) = box21932_6_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0xa587a0868693803298718671867263729762a042a5328532753281328271732194609260a2747164a743a24392439143904360727642a342734261427042405154214321 box21932_6_gram23_run0_eq (box21932_6_gram23_run32_eq)

private def box21932_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram23_run32 0 0 1 2 (73499746808604) false).map Grid.toRows)
private def box21932_6_gram23_left : Option (Grid 12) := box21932_6_gram23_leftRows.map Grid.ofRows
private theorem box21932_6_gram23_left_eq : splitChild? row21932Orientation.signs box21932_6_gram23_run32 0 0 1 2 (73499746808604) false = box21932_6_gram23_left := by decide +kernel

private def box21932_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram23_run32 0 0 1 2 (73499746808604) true).map Grid.toRows)
private def box21932_6_gram23_right : Option (Grid 12) := box21932_6_gram23_rightRows.map Grid.ofRows
private theorem box21932_6_gram23_right_eq : splitChild? row21932Orientation.signs box21932_6_gram23_run32 0 0 1 2 (73499746808604) true = box21932_6_gram23_right := by decide +kernel

private def box21932_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram23_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a584a674a054a74395438532843282717321a96094609510a5b9a086a9b5a584a67486747164a743954391439043614285328432813280328271405154217321532143215021a9603210))).map Grid.toRows)
private def box21932_6_gram24_run0 : Option (Grid 12) := box21932_6_gram24_run0Rows.map Grid.ofRows
private theorem box21932_6_gram24_run0_eq : (box21932_6_gram23_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a584a674a054a74395438532843282717321a96094609510a5b9a086a9b5a584a67486747164a743954391439043614285328432813280328271405154217321532143215021a9603210)) = box21932_6_gram24_run0 := by decide +kernel

private def box21932_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram24_run0.bind (run row21932Orientation.signs 8 0x40a9a096a9b5a584a674a054a7439543))).map Grid.toRows)
private def box21932_6_gram24_run32 : Option (Grid 12) := box21932_6_gram24_run32Rows.map Grid.ofRows
private theorem box21932_6_gram24_run32_eq : (box21932_6_gram24_run0.bind (run row21932Orientation.signs 8 0x40a9a096a9b5a584a674a054a7439543)) = box21932_6_gram24_run32 := by decide +kernel

private theorem box21932_6_gram24_run : box21932_6_gram23_left.bind (run row21932Orientation.signs 40 0x40a9a096a9b5a584a674a054a74395438532843282717321a96094609510a5b9a086a9b5a584a67486747164a743954391439043614285328432813280328271405154217321532143215021a9603210) = box21932_6_gram24_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0x40a9a096a9b5a584a674a054a74395438532843282717321a96094609510a5b9a086a9b5a584a67486747164a743954391439043614285328432813280328271405154217321532143215021a9603210 box21932_6_gram24_run0_eq (box21932_6_gram24_run32_eq)

def box21932_6_gram24 : Tree 12 := .close 40 0x40a9a096a9b5a584a674a054a74395438532843282717321a96094609510a5b9a086a9b5a584a67486747164a743954391439043614285328432813280328271405154217321532143215021a9603210
private theorem box21932_6_gram24_checked : box21932_6_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram24_run (by decide +kernel)

private def box21932_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram23_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a7539543a34295baa5b9a9b5a96094609510a587a086a6748693a74395439043637285327532803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_6_gram25_run0 : Option (Grid 12) := box21932_6_gram25_run0Rows.map Grid.ofRows
private theorem box21932_6_gram25_run0_eq : (box21932_6_gram23_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a7539543a34295baa5b9a9b5a96094609510a587a086a6748693a74395439043637285327532803282715421732153214321502140213210)) = box21932_6_gram25_run0 := by decide +kernel

private theorem box21932_6_gram25_run : box21932_6_gram23_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a7539543a34295baa5b9a9b5a96094609510a587a086a6748693a74395439043637285327532803282715421732153214321502140213210) = box21932_6_gram25_run0 :=
  box21932_6_gram25_run0_eq

def box21932_6_gram25 : Tree 12 := .close 32 0xa096a9b5a674a054a7539543a34295baa5b9a9b5a96094609510a587a086a6748693a74395439043637285327532803282715421732153214321502140213210
private theorem box21932_6_gram25_checked : box21932_6_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram25_run (by decide +kernel)

def box21932_6_gram23 : Tree 12 := .split 34 0xa587a0868693803298718671867263729762a042a5328532753281328271732194609260a2747164a743a24392439143904360727642a342734261427042405154214321 1 2 (73499746808604) box21932_6_gram24 box21932_6_gram25
private theorem box21932_6_gram23_checked : box21932_6_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram23_run box21932_6_gram23_left_eq box21932_6_gram23_right_eq box21932_6_gram24_checked box21932_6_gram25_checked

def box21932_6_gram19 : Tree 12 := .split 5 0x61729460532140213210 2 4 (-95462060264357) box21932_6_gram20 box21932_6_gram23
private theorem box21932_6_gram19_checked : box21932_6_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram19_run box21932_6_gram19_left_eq box21932_6_gram19_right_eq box21932_6_gram20_checked box21932_6_gram23_checked

def box21932_6_gram17 : Tree 12 := .split 3 0x764254324321 1 2 (65765476617126) box21932_6_gram18 box21932_6_gram19
private theorem box21932_6_gram17_checked : box21932_6_gram17.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram17_run box21932_6_gram17_left_eq box21932_6_gram17_right_eq box21932_6_gram18_checked box21932_6_gram19_checked

private def box21932_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram16_right.bind (run row21932Orientation.signs 6 0x617260727642704254324321))).map Grid.toRows)
private def box21932_6_gram26_run0 : Option (Grid 12) := box21932_6_gram26_run0Rows.map Grid.ofRows
private theorem box21932_6_gram26_run0_eq : (box21932_6_gram16_right.bind (run row21932Orientation.signs 6 0x617260727642704254324321)) = box21932_6_gram26_run0 := by decide +kernel

private theorem box21932_6_gram26_run : box21932_6_gram16_right.bind (run row21932Orientation.signs 6 0x617260727642704254324321) = box21932_6_gram26_run0 :=
  box21932_6_gram26_run0_eq

private def box21932_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram26_run0 0 0 1 2 (65765476617126) false).map Grid.toRows)
private def box21932_6_gram26_left : Option (Grid 12) := box21932_6_gram26_leftRows.map Grid.ofRows
private theorem box21932_6_gram26_left_eq : splitChild? row21932Orientation.signs box21932_6_gram26_run0 0 0 1 2 (65765476617126) false = box21932_6_gram26_left := by decide +kernel

private def box21932_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram26_run0 0 0 1 2 (65765476617126) true).map Grid.toRows)
private def box21932_6_gram26_right : Option (Grid 12) := box21932_6_gram26_rightRows.map Grid.ofRows
private theorem box21932_6_gram26_right_eq : splitChild? row21932Orientation.signs box21932_6_gram26_run0 0 0 1 2 (65765476617126) true = box21932_6_gram26_right := by decide +kernel

private def box21932_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram26_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_6_gram27_run0 : Option (Grid 12) := box21932_6_gram27_run0Rows.map Grid.ofRows
private theorem box21932_6_gram27_run0_eq : (box21932_6_gram26_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_6_gram27_run0 := by decide +kernel

private theorem box21932_6_gram27_run : box21932_6_gram26_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_6_gram27_run0 :=
  box21932_6_gram27_run0_eq

def box21932_6_gram27 : Tree 12 := .close 2 0x31203251
private theorem box21932_6_gram27_checked : box21932_6_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram27_run (by decide +kernel)

private def box21932_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram26_right.bind (run row21932Orientation.signs 11 0x94609043827194604051542173215321432150213210))).map Grid.toRows)
private def box21932_6_gram28_run0 : Option (Grid 12) := box21932_6_gram28_run0Rows.map Grid.ofRows
private theorem box21932_6_gram28_run0_eq : (box21932_6_gram26_right.bind (run row21932Orientation.signs 11 0x94609043827194604051542173215321432150213210)) = box21932_6_gram28_run0 := by decide +kernel

private theorem box21932_6_gram28_run : box21932_6_gram26_right.bind (run row21932Orientation.signs 11 0x94609043827194604051542173215321432150213210) = box21932_6_gram28_run0 :=
  box21932_6_gram28_run0_eq

private def box21932_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram28_run0 0 0 2 4 (-73919788213392) false).map Grid.toRows)
private def box21932_6_gram28_left : Option (Grid 12) := box21932_6_gram28_leftRows.map Grid.ofRows
private theorem box21932_6_gram28_left_eq : splitChild? row21932Orientation.signs box21932_6_gram28_run0 0 0 2 4 (-73919788213392) false = box21932_6_gram28_left := by decide +kernel

private def box21932_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram28_run0 0 0 2 4 (-73919788213392) true).map Grid.toRows)
private def box21932_6_gram28_right : Option (Grid 12) := box21932_6_gram28_rightRows.map Grid.ofRows
private theorem box21932_6_gram28_right_eq : splitChild? row21932Orientation.signs box21932_6_gram28_run0 0 0 2 4 (-73919788213392) true = box21932_6_gram28_right := by decide +kernel

private def box21932_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram28_left.bind (run row21932Orientation.signs 27 0x98719460a940a586a086867490439762a0428532843280328671827165419460a2747164867260727642614270424051542143219240))).map Grid.toRows)
private def box21932_6_gram29_run0 : Option (Grid 12) := box21932_6_gram29_run0Rows.map Grid.ofRows
private theorem box21932_6_gram29_run0_eq : (box21932_6_gram28_left.bind (run row21932Orientation.signs 27 0x98719460a940a586a086867490439762a0428532843280328671827165419460a2747164867260727642614270424051542143219240)) = box21932_6_gram29_run0 := by decide +kernel

private theorem box21932_6_gram29_run : box21932_6_gram28_left.bind (run row21932Orientation.signs 27 0x98719460a940a586a086867490439762a0428532843280328671827165419460a2747164867260727642614270424051542143219240) = box21932_6_gram29_run0 :=
  box21932_6_gram29_run0_eq

private def box21932_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram29_run0 0 0 1 2 (73499746808604) false).map Grid.toRows)
private def box21932_6_gram29_left : Option (Grid 12) := box21932_6_gram29_leftRows.map Grid.ofRows
private theorem box21932_6_gram29_left_eq : splitChild? row21932Orientation.signs box21932_6_gram29_run0 0 0 1 2 (73499746808604) false = box21932_6_gram29_left := by decide +kernel

private def box21932_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_6_gram29_run0 0 0 1 2 (73499746808604) true).map Grid.toRows)
private def box21932_6_gram29_right : Option (Grid 12) := box21932_6_gram29_rightRows.map Grid.ofRows
private theorem box21932_6_gram29_right_eq : splitChild? row21932Orientation.signs box21932_6_gram29_run0 0 0 1 2 (73499746808604) true = box21932_6_gram29_right := by decide +kernel

private def box21932_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram29_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a584a0548493954390438532843298718271a0519460a940a5b9a186a9b5a58486747164a154954391439043607261427042853284328132827140515421532143213210))).map Grid.toRows)
private def box21932_6_gram30_run0 : Option (Grid 12) := box21932_6_gram30_run0Rows.map Grid.ofRows
private theorem box21932_6_gram30_run0_eq : (box21932_6_gram29_left.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a584a0548493954390438532843298718271a0519460a940a5b9a186a9b5a58486747164a154954391439043607261427042853284328132827140515421532143213210)) = box21932_6_gram30_run0 := by decide +kernel

private def box21932_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram30_run0.bind (run row21932Orientation.signs 5 0x40a9a096a9b5a584a054))).map Grid.toRows)
private def box21932_6_gram30_run32 : Option (Grid 12) := box21932_6_gram30_run32Rows.map Grid.ofRows
private theorem box21932_6_gram30_run32_eq : (box21932_6_gram30_run0.bind (run row21932Orientation.signs 5 0x40a9a096a9b5a584a054)) = box21932_6_gram30_run32 := by decide +kernel

private theorem box21932_6_gram30_run : box21932_6_gram29_left.bind (run row21932Orientation.signs 37 0x40a9a096a9b5a584a0548493954390438532843298718271a0519460a940a5b9a186a9b5a58486747164a154954391439043607261427042853284328132827140515421532143213210) = box21932_6_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x40a9a096a9b5a584a0548493954390438532843298718271a0519460a940a5b9a186a9b5a58486747164a154954391439043607261427042853284328132827140515421532143213210 box21932_6_gram30_run0_eq (box21932_6_gram30_run32_eq)

def box21932_6_gram30 : Tree 12 := .close 37 0x40a9a096a9b5a584a0548493954390438532843298718271a0519460a940a5b9a186a9b5a58486747164a154954391439043607261427042853284328132827140515421532143213210
private theorem box21932_6_gram30_checked : box21932_6_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box21932_6_gram30_run (by decide +kernel)

private def box21932_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram29_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460a940a5b9a586a086a9b58675a5848674a27471648493a74395439043607273426142704285327532843281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_6_gram31_run0 : Option (Grid 12) := box21932_6_gram31_run0Rows.map Grid.ofRows
private theorem box21932_6_gram31_run0_eq : (box21932_6_gram29_right.bind (run row21932Orientation.signs 32 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460a940a5b9a586a086a9b58675a5848674a27471648493a74395439043607273426142704285327532843281328032827140516541542173215321432150213210)) = box21932_6_gram31_run0 := by decide +kernel

private def box21932_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram31_run0.bind (run row21932Orientation.signs 18 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460))).map Grid.toRows)
private def box21932_6_gram31_run32 : Option (Grid 12) := box21932_6_gram31_run32Rows.map Grid.ofRows
private theorem box21932_6_gram31_run32_eq : (box21932_6_gram31_run0.bind (run row21932Orientation.signs 18 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460)) = box21932_6_gram31_run32 := by decide +kernel

private theorem box21932_6_gram31_run : box21932_6_gram29_right.bind (run row21932Orientation.signs 50 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460a940a5b9a586a086a9b58675a5848674a27471648493a74395439043607273426142704285327532843281328032827140516541542173215321432150213210) = box21932_6_gram31_run32 :=
  run_from_eq row21932Orientation.signs 32 18 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460a940a5b9a586a086a9b58675a5848674a27471648493a74395439043607273426142704285327532843281328032827140516541542173215321432150213210 box21932_6_gram31_run0_eq (box21932_6_gram31_run32_eq)

def box21932_6_gram31 : Tree 12 := .close 50 0xa096a9b5a674a054a75395baa5b9a586a9b586749543a342853284328671827165419460a940a5b9a586a086a9b58675a5848674a27471648493a74395439043607273426142704285327532843281328032827140516541542173215321432150213210
private theorem box21932_6_gram31_checked : box21932_6_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram31_run (by decide +kernel)

def box21932_6_gram29 : Tree 12 := .split 27 0x98719460a940a586a086867490439762a0428532843280328671827165419460a2747164867260727642614270424051542143219240 1 2 (73499746808604) box21932_6_gram30 box21932_6_gram31
private theorem box21932_6_gram29_checked : box21932_6_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram29_run box21932_6_gram29_left_eq box21932_6_gram29_right_eq box21932_6_gram30_checked box21932_6_gram31_checked

private def box21932_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram28_right.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a94092409510a586a0868674924391439043976285327532843280328671827165419460924086747164a06492439043607276427342614270428432405154214321))).map Grid.toRows)
private def box21932_6_gram32_run0 : Option (Grid 12) := box21932_6_gram32_run0Rows.map Grid.ofRows
private theorem box21932_6_gram32_run0_eq : (box21932_6_gram28_right.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a94092409510a586a0868674924391439043976285327532843280328671827165419460924086747164a06492439043607276427342614270428432405154214321)) = box21932_6_gram32_run0 := by decide +kernel

private def box21932_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram32_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a940))).map Grid.toRows)
private def box21932_6_gram32_run32 : Option (Grid 12) := box21932_6_gram32_run32Rows.map Grid.ofRows
private theorem box21932_6_gram32_run32_eq : (box21932_6_gram32_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a940)) = box21932_6_gram32_run32 := by decide +kernel

private def box21932_6_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_6_gram32_run32.bind (run row21932Orientation.signs 17 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871))).map Grid.toRows)
private def box21932_6_gram32_run64 : Option (Grid 12) := box21932_6_gram32_run64Rows.map Grid.ofRows
private theorem box21932_6_gram32_run64_eq : (box21932_6_gram32_run32.bind (run row21932Orientation.signs 17 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871)) = box21932_6_gram32_run64 := by decide +kernel

private theorem box21932_6_gram32_run : box21932_6_gram28_right.bind (run row21932Orientation.signs 81 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a94092409510a586a0868674924391439043976285327532843280328671827165419460924086747164a06492439043607276427342614270428432405154214321) = box21932_6_gram32_run64 :=
  run_from_eq row21932Orientation.signs 32 49 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a94092409510a586a0868674924391439043976285327532843280328671827165419460924086747164a06492439043607276427342614270428432405154214321 box21932_6_gram32_run0_eq (run_from_eq row21932Orientation.signs 32 17 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a940 box21932_6_gram32_run32_eq (box21932_6_gram32_run64_eq))

def box21932_6_gram32 : Tree 12 := .close 81 0x95baa5b9a586a9b586a5867585a4a96095baa5b9a586a086a9b58674a05484939871a94095baa5b9a586a086a9b5a0658674849395439143976298719460a94092409510a5b9a586a086a9b5a065867484939543924391439043976298719460a94092409510a586a0868674924391439043976285327532843280328671827165419460924086747164a06492439043607276427342614270428432405154214321
private theorem box21932_6_gram32_checked : box21932_6_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box21932_6_gram32_run (by decide +kernel)

def box21932_6_gram28 : Tree 12 := .split 11 0x94609043827194604051542173215321432150213210 2 4 (-73919788213392) box21932_6_gram29 box21932_6_gram32
private theorem box21932_6_gram28_checked : box21932_6_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram28_run box21932_6_gram28_left_eq box21932_6_gram28_right_eq box21932_6_gram29_checked box21932_6_gram32_checked

def box21932_6_gram26 : Tree 12 := .split 6 0x617260727642704254324321 1 2 (65765476617126) box21932_6_gram27 box21932_6_gram28
private theorem box21932_6_gram26_checked : box21932_6_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_6_gram26_run box21932_6_gram26_left_eq box21932_6_gram26_right_eq box21932_6_gram27_checked box21932_6_gram28_checked

def box21932_6_gram16 : Tree 12 := .split 20 0x32102153705153215021321021535321215343723210215353213210215353213210215332515321 2 4 (-84690924238874) box21932_6_gram17 box21932_6_gram26
theorem box21932_6_gram16_checked : box21932_6_gram16.checkToFrom row21932Orientation.signs (fun _ => false) box21932_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box21932_6_gram16_run box21932_6_gram16_left_eq box21932_6_gram16_right_eq box21932_6_gram17_checked box21932_6_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
