module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds

/-! # Gram checks for row 21932 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram17_left.bind (run row21932Orientation.signs 13 0x7032321021535321321021535321321021535321321021533210))).map Grid.toRows)
private def box21932_11_gram18_run0 : Option (Grid 12) := box21932_11_gram18_run0Rows.map Grid.ofRows
private theorem box21932_11_gram18_run0_eq : (box21932_11_gram17_left.bind (run row21932Orientation.signs 13 0x7032321021535321321021535321321021535321321021533210)) = box21932_11_gram18_run0 := by decide +kernel

private theorem box21932_11_gram18_run : box21932_11_gram17_left.bind (run row21932Orientation.signs 13 0x7032321021535321321021535321321021535321321021533210) = box21932_11_gram18_run0 :=
  box21932_11_gram18_run0_eq

private def box21932_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram18_run0 0 0 2 4 (-86318618300132) false).map Grid.toRows)
private def box21932_11_gram18_left : Option (Grid 12) := box21932_11_gram18_leftRows.map Grid.ofRows
private theorem box21932_11_gram18_left_eq : splitChild? row21932Orientation.signs box21932_11_gram18_run0 0 0 2 4 (-86318618300132) false = box21932_11_gram18_left := by decide +kernel

private def box21932_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram18_run0 0 0 2 4 (-86318618300132) true).map Grid.toRows)
private def box21932_11_gram18_right : Option (Grid 12) := box21932_11_gram18_rightRows.map Grid.ofRows
private theorem box21932_11_gram18_right_eq : splitChild? row21932Orientation.signs box21932_11_gram18_run0 0 0 2 4 (-86318618300132) true = box21932_11_gram18_right := by decide +kernel

private def box21932_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram18_left.bind (run row21932Orientation.signs 7 0x5431403143214372764243515421))).map Grid.toRows)
private def box21932_11_gram19_run0 : Option (Grid 12) := box21932_11_gram19_run0Rows.map Grid.ofRows
private theorem box21932_11_gram19_run0_eq : (box21932_11_gram18_left.bind (run row21932Orientation.signs 7 0x5431403143214372764243515421)) = box21932_11_gram19_run0 := by decide +kernel

private theorem box21932_11_gram19_run : box21932_11_gram18_left.bind (run row21932Orientation.signs 7 0x5431403143214372764243515421) = box21932_11_gram19_run0 :=
  box21932_11_gram19_run0_eq

private def box21932_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram19_run0 0 0 1 2 (69992577481521) false).map Grid.toRows)
private def box21932_11_gram19_left : Option (Grid 12) := box21932_11_gram19_leftRows.map Grid.ofRows
private theorem box21932_11_gram19_left_eq : splitChild? row21932Orientation.signs box21932_11_gram19_run0 0 0 1 2 (69992577481521) false = box21932_11_gram19_left := by decide +kernel

private def box21932_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram19_run0 0 0 1 2 (69992577481521) true).map Grid.toRows)
private def box21932_11_gram19_right : Option (Grid 12) := box21932_11_gram19_rightRows.map Grid.ofRows
private theorem box21932_11_gram19_right_eq : splitChild? row21932Orientation.signs box21932_11_gram19_run0 0 0 1 2 (69992577481521) true = box21932_11_gram19_right := by decide +kernel

private def box21932_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram19_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_11_gram20_run0 : Option (Grid 12) := box21932_11_gram20_run0Rows.map Grid.ofRows
private theorem box21932_11_gram20_run0_eq : (box21932_11_gram19_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_11_gram20_run0 := by decide +kernel

private theorem box21932_11_gram20_run : box21932_11_gram19_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_11_gram20_run0 :=
  box21932_11_gram20_run0_eq

def box21932_11_gram20 : Tree 12 := .close 2 0x31203251
private theorem box21932_11_gram20_checked : box21932_11_gram20.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram20_run (by decide +kernel)

private def box21932_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram19_right.bind (run row21932Orientation.signs 3 0x617271423210))).map Grid.toRows)
private def box21932_11_gram21_run0 : Option (Grid 12) := box21932_11_gram21_run0Rows.map Grid.ofRows
private theorem box21932_11_gram21_run0_eq : (box21932_11_gram19_right.bind (run row21932Orientation.signs 3 0x617271423210)) = box21932_11_gram21_run0 := by decide +kernel

private theorem box21932_11_gram21_run : box21932_11_gram19_right.bind (run row21932Orientation.signs 3 0x617271423210) = box21932_11_gram21_run0 :=
  box21932_11_gram21_run0_eq

private def box21932_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram21_run0 0 0 2 4 (-96455726282638) false).map Grid.toRows)
private def box21932_11_gram21_left : Option (Grid 12) := box21932_11_gram21_leftRows.map Grid.ofRows
private theorem box21932_11_gram21_left_eq : splitChild? row21932Orientation.signs box21932_11_gram21_run0 0 0 2 4 (-96455726282638) false = box21932_11_gram21_left := by decide +kernel

private def box21932_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram21_run0 0 0 2 4 (-96455726282638) true).map Grid.toRows)
private def box21932_11_gram21_right : Option (Grid 12) := box21932_11_gram21_rightRows.map Grid.ofRows
private theorem box21932_11_gram21_right_eq : splitChild? row21932Orientation.signs box21932_11_gram21_run0 0 0 2 4 (-96455726282638) true = box21932_11_gram21_right := by decide +kernel

private def box21932_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram21_left.bind (run row21932Orientation.signs 19 0x98718671716486939163614297609460a2749764a74363726172607276427342704243214021))).map Grid.toRows)
private def box21932_11_gram22_run0 : Option (Grid 12) := box21932_11_gram22_run0Rows.map Grid.ofRows
private theorem box21932_11_gram22_run0_eq : (box21932_11_gram21_left.bind (run row21932Orientation.signs 19 0x98718671716486939163614297609460a2749764a74363726172607276427342704243214021)) = box21932_11_gram22_run0 := by decide +kernel

private theorem box21932_11_gram22_run : box21932_11_gram21_left.bind (run row21932Orientation.signs 19 0x98718671716486939163614297609460a2749764a74363726172607276427342704243214021) = box21932_11_gram22_run0 :=
  box21932_11_gram22_run0_eq

private def box21932_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram22_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21932_11_gram22_left : Option (Grid 12) := box21932_11_gram22_leftRows.map Grid.ofRows
private theorem box21932_11_gram22_left_eq : splitChild? row21932Orientation.signs box21932_11_gram22_run0 0 0 1 2 (77626467017982) false = box21932_11_gram22_left := by decide +kernel

private def box21932_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram22_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21932_11_gram22_right : Option (Grid 12) := box21932_11_gram22_rightRows.map Grid.ofRows
private theorem box21932_11_gram22_right_eq : splitChild? row21932Orientation.signs box21932_11_gram22_run0 0 0 1 2 (77626467017982) true = box21932_11_gram22_right := by decide +kernel

private def box21932_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram22_left.bind (run row21932Orientation.signs 32 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042a5328032987186718271a960976094609510a086a674a27471648693a743a24390436372a34273426142a0428132803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_11_gram23_run0 : Option (Grid 12) := box21932_11_gram23_run0Rows.map Grid.ofRows
private theorem box21932_11_gram23_run0_eq : (box21932_11_gram22_left.bind (run row21932Orientation.signs 32 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042a5328032987186718271a960976094609510a086a674a27471648693a743a24390436372a34273426142a0428132803282715421732153214321502140213210)) = box21932_11_gram23_run0 := by decide +kernel

private def box21932_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram23_run0.bind (run row21932Orientation.signs 18 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042))).map Grid.toRows)
private def box21932_11_gram23_run32 : Option (Grid 12) := box21932_11_gram23_run32Rows.map Grid.ofRows
private theorem box21932_11_gram23_run32_eq : (box21932_11_gram23_run0.bind (run row21932Orientation.signs 18 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042)) = box21932_11_gram23_run32 := by decide +kernel

private theorem box21932_11_gram23_run : box21932_11_gram22_left.bind (run row21932Orientation.signs 50 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042a5328032987186718271a960976094609510a086a674a27471648693a743a24390436372a34273426142a0428132803282715421732153214321502140213210) = box21932_11_gram23_run32 :=
  run_from_eq row21932Orientation.signs 32 18 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042a5328032987186718271a960976094609510a086a674a27471648693a743a24390436372a34273426142a0428132803282715421732153214321502140213210 box21932_11_gram23_run0_eq (box21932_11_gram23_run32_eq)

def box21932_11_gram23 : Tree 12 := .close 50 0xa9b5a532a960a24095baa5b9a9b5a054a532a96095baa5b9a086a9b586939543a342a042a5328032987186718271a960976094609510a086a674a27471648693a743a24390436372a34273426142a0428132803282715421732153214321502140213210
private theorem box21932_11_gram23_checked : box21932_11_gram23.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram23_run (by decide +kernel)

private def box21932_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram22_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342a532753281328032987186718271a96097609460a086a674a27471648693a743a2436372a34273426142a0427042813280328271403154217321532143213210))).map Grid.toRows)
private def box21932_11_gram24_run0 : Option (Grid 12) := box21932_11_gram24_run0Rows.map Grid.ofRows
private theorem box21932_11_gram24_run0_eq : (box21932_11_gram22_right.bind (run row21932Orientation.signs 32 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342a532753281328032987186718271a96097609460a086a674a27471648693a743a2436372a34273426142a0427042813280328271403154217321532143213210)) = box21932_11_gram24_run0 := by decide +kernel

private def box21932_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram24_run0.bind (run row21932Orientation.signs 21 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342))).map Grid.toRows)
private def box21932_11_gram24_run32 : Option (Grid 12) := box21932_11_gram24_run32Rows.map Grid.ofRows
private theorem box21932_11_gram24_run32_eq : (box21932_11_gram24_run0.bind (run row21932Orientation.signs 21 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342)) = box21932_11_gram24_run32 := by decide +kernel

private theorem box21932_11_gram24_run : box21932_11_gram22_right.bind (run row21932Orientation.signs 53 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342a532753281328032987186718271a96097609460a086a674a27471648693a743a2436372a34273426142a0427042813280328271403154217321532143213210) = box21932_11_gram24_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342a532753281328032987186718271a96097609460a086a674a27471648693a743a2436372a34273426142a0427042813280328271403154217321532143213210 box21932_11_gram24_run0_eq (box21932_11_gram24_run32_eq)

def box21932_11_gram24 : Tree 12 := .close 53 0x945395baa5b9a9b5a96095baa5b9a086a9b5a53280328271a96095baa5b9a086a9b5869395739543a342a532753281328032987186718271a96097609460a086a674a27471648693a743a2436372a34273426142a0427042813280328271403154217321532143213210
private theorem box21932_11_gram24_checked : box21932_11_gram24.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram24_run (by decide +kernel)

def box21932_11_gram22 : Tree 12 := .split 19 0x98718671716486939163614297609460a2749764a74363726172607276427342704243214021 1 2 (77626467017982) box21932_11_gram23 box21932_11_gram24
private theorem box21932_11_gram22_checked : box21932_11_gram22.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram22_run box21932_11_gram22_left_eq box21932_11_gram22_right_eq box21932_11_gram23_checked box21932_11_gram24_checked

private def box21932_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram21_right.bind (run row21932Orientation.signs 10 0xa0429460a2747164a74360727642614270424021))).map Grid.toRows)
private def box21932_11_gram25_run0 : Option (Grid 12) := box21932_11_gram25_run0Rows.map Grid.ofRows
private theorem box21932_11_gram25_run0_eq : (box21932_11_gram21_right.bind (run row21932Orientation.signs 10 0xa0429460a2747164a74360727642614270424021)) = box21932_11_gram25_run0 := by decide +kernel

private theorem box21932_11_gram25_run : box21932_11_gram21_right.bind (run row21932Orientation.signs 10 0xa0429460a2747164a74360727642614270424021) = box21932_11_gram25_run0 :=
  box21932_11_gram25_run0_eq

private def box21932_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram25_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21932_11_gram25_left : Option (Grid 12) := box21932_11_gram25_leftRows.map Grid.ofRows
private theorem box21932_11_gram25_left_eq : splitChild? row21932Orientation.signs box21932_11_gram25_run0 0 0 1 2 (77626467017982) false = box21932_11_gram25_left := by decide +kernel

private def box21932_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram25_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21932_11_gram25_right : Option (Grid 12) := box21932_11_gram25_rightRows.map Grid.ofRows
private theorem box21932_11_gram25_right_eq : splitChild? row21932Orientation.signs box21932_11_gram25_run0 0 0 1 2 (77626467017982) true = box21932_11_gram25_right := by decide +kernel

private def box21932_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram25_left.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543a342a142a0428532753281328271a96094609510a587a086a674a2747164a7439143904386727342614285327532803282715421732153214321502140213210))).map Grid.toRows)
private def box21932_11_gram26_run0 : Option (Grid 12) := box21932_11_gram26_run0Rows.map Grid.ofRows
private theorem box21932_11_gram26_run0_eq : (box21932_11_gram25_left.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543a342a142a0428532753281328271a96094609510a587a086a674a2747164a7439143904386727342614285327532803282715421732153214321502140213210)) = box21932_11_gram26_run0 := by decide +kernel

private def box21932_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram26_run0.bind (run row21932Orientation.signs 31 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543))).map Grid.toRows)
private def box21932_11_gram26_run32 : Option (Grid 12) := box21932_11_gram26_run32Rows.map Grid.ofRows
private theorem box21932_11_gram26_run32_eq : (box21932_11_gram26_run0.bind (run row21932Orientation.signs 31 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543)) = box21932_11_gram26_run32 := by decide +kernel

private theorem box21932_11_gram26_run : box21932_11_gram25_left.bind (run row21932Orientation.signs 63 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543a342a142a0428532753281328271a96094609510a587a086a674a2747164a7439143904386727342614285327532803282715421732153214321502140213210) = box21932_11_gram26_run32 :=
  run_from_eq row21932Orientation.signs 32 31 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543a342a142a0428532753281328271a96094609510a587a086a674a2747164a7439143904386727342614285327532803282715421732153214321502140213210 box21932_11_gram26_run0_eq (box21932_11_gram26_run32_eq)

def box21932_11_gram26 : Tree 12 := .close 63 0x95baa5b9a587a9b5a751a96095baa5b9a587a9b5a674a154a054a73285328271a960a240a5b9a587a9b5a054853281328271a940a5b9a587a9b5a0549543a342a142a0428532753281328271a96094609510a587a086a674a2747164a7439143904386727342614285327532803282715421732153214321502140213210
private theorem box21932_11_gram26_checked : box21932_11_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram26_run (by decide +kernel)

private def box21932_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram25_right.bind (run row21932Orientation.signs 32 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a5328132803286718271a960a0869543a342a0427532813280328671827194609510a674a2747164a743a24392439043867273426142813282715421732153214321502140213210))).map Grid.toRows)
private def box21932_11_gram27_run0 : Option (Grid 12) := box21932_11_gram27_run0Rows.map Grid.ofRows
private theorem box21932_11_gram27_run0_eq : (box21932_11_gram25_right.bind (run row21932Orientation.signs 32 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a5328132803286718271a960a0869543a342a0427532813280328671827194609510a674a2747164a743a24392439043867273426142813282715421732153214321502140213210)) = box21932_11_gram27_run0 := by decide +kernel

private def box21932_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram27_run0.bind (run row21932Orientation.signs 32 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a532813280328671))).map Grid.toRows)
private def box21932_11_gram27_run32 : Option (Grid 12) := box21932_11_gram27_run32Rows.map Grid.ofRows
private theorem box21932_11_gram27_run32_eq : (box21932_11_gram27_run0.bind (run row21932Orientation.signs 32 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a532813280328671)) = box21932_11_gram27_run32 := by decide +kernel

private def box21932_11_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram27_run32.bind (run row21932Orientation.signs 12 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960))).map Grid.toRows)
private def box21932_11_gram27_run64 : Option (Grid 12) := box21932_11_gram27_run64Rows.map Grid.ofRows
private theorem box21932_11_gram27_run64_eq : (box21932_11_gram27_run32.bind (run row21932Orientation.signs 12 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960)) = box21932_11_gram27_run64 := by decide +kernel

private theorem box21932_11_gram27_run : box21932_11_gram25_right.bind (run row21932Orientation.signs 76 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a5328132803286718271a960a0869543a342a0427532813280328671827194609510a674a2747164a743a24392439043867273426142813282715421732153214321502140213210) = box21932_11_gram27_run64 :=
  run_from_eq row21932Orientation.signs 32 44 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a5328132803286718271a960a0869543a342a0427532813280328671827194609510a674a2747164a743a24392439043867273426142813282715421732153214321502140213210 box21932_11_gram27_run0_eq (run_from_eq row21932Orientation.signs 32 12 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a532813280328671 box21932_11_gram27_run32_eq (box21932_11_gram27_run64_eq))

private def box21932_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram27_run64 0 0 2 4 (-91387172291385) false).map Grid.toRows)
private def box21932_11_gram27_left : Option (Grid 12) := box21932_11_gram27_leftRows.map Grid.ofRows
private theorem box21932_11_gram27_left_eq : splitChild? row21932Orientation.signs box21932_11_gram27_run64 0 0 2 4 (-91387172291385) false = box21932_11_gram27_left := by decide +kernel

private def box21932_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram27_run64 0 0 2 4 (-91387172291385) true).map Grid.toRows)
private def box21932_11_gram27_right : Option (Grid 12) := box21932_11_gram27_rightRows.map Grid.ofRows
private theorem box21932_11_gram27_right_eq : splitChild? row21932Orientation.signs box21932_11_gram27_run64 0 0 2 4 (-91387172291385) true = box21932_11_gram27_right := by decide +kernel

private def box21932_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram27_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b59543a532a9609460a24095baa5b9a9b5a674a274a754a0549573954390436372607297627642a3427342a0427042a532542143214021a960a2409240))).map Grid.toRows)
private def box21932_11_gram28_run0 : Option (Grid 12) := box21932_11_gram28_run0Rows.map Grid.ofRows
private theorem box21932_11_gram28_run0_eq : (box21932_11_gram27_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b59543a532a9609460a24095baa5b9a9b5a674a274a754a0549573954390436372607297627642a3427342a0427042a532542143214021a960a2409240)) = box21932_11_gram28_run0 := by decide +kernel

private def box21932_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram28_run0.bind (run row21932Orientation.signs 3 0x53baa5b9b3a9))).map Grid.toRows)
private def box21932_11_gram28_run32 : Option (Grid 12) := box21932_11_gram28_run32Rows.map Grid.ofRows
private theorem box21932_11_gram28_run32_eq : (box21932_11_gram28_run0.bind (run row21932Orientation.signs 3 0x53baa5b9b3a9)) = box21932_11_gram28_run32 := by decide +kernel

private theorem box21932_11_gram28_run : box21932_11_gram27_left.bind (run row21932Orientation.signs 35 0x53baa5b9b3a9a396a9b59543a532a9609460a24095baa5b9a9b5a674a274a754a0549573954390436372607297627642a3427342a0427042a532542143214021a960a2409240) = box21932_11_gram28_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0x53baa5b9b3a9a396a9b59543a532a9609460a24095baa5b9a9b5a674a274a754a0549573954390436372607297627642a3427342a0427042a532542143214021a960a2409240 box21932_11_gram28_run0_eq (box21932_11_gram28_run32_eq)

def box21932_11_gram28 : Tree 12 := .close 35 0x53baa5b9b3a9a396a9b59543a532a9609460a24095baa5b9a9b5a674a274a754a0549573954390436372607297627642a3427342a0427042a532542143214021a960a2409240
private theorem box21932_11_gram28_checked : box21932_11_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram28_run (by decide +kernel)

private def box21932_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram27_right.bind (run row21932Orientation.signs 26 0x95baa5b9a9b59543a532a9609460a24095baa5b9a9b5a674a274a054a7439543904360727642a34273427042542143214021a960))).map Grid.toRows)
private def box21932_11_gram29_run0 : Option (Grid 12) := box21932_11_gram29_run0Rows.map Grid.ofRows
private theorem box21932_11_gram29_run0_eq : (box21932_11_gram27_right.bind (run row21932Orientation.signs 26 0x95baa5b9a9b59543a532a9609460a24095baa5b9a9b5a674a274a054a7439543904360727642a34273427042542143214021a960)) = box21932_11_gram29_run0 := by decide +kernel

private theorem box21932_11_gram29_run : box21932_11_gram27_right.bind (run row21932Orientation.signs 26 0x95baa5b9a9b59543a532a9609460a24095baa5b9a9b5a674a274a054a7439543904360727642a34273427042542143214021a960) = box21932_11_gram29_run0 :=
  box21932_11_gram29_run0_eq

def box21932_11_gram29 : Tree 12 := .close 26 0x95baa5b9a9b59543a532a9609460a24095baa5b9a9b5a674a274a054a7439543904360727642a34273427042542143214021a960
private theorem box21932_11_gram29_checked : box21932_11_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram29_run (by decide +kernel)

def box21932_11_gram27 : Tree 12 := .split 76 0xa5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a5b9a9b5a5b9a9b5a960a5b9a086a9b58672803286718271a960a5b9a086a9b58672a5328132803286718271a960a0869543a342a0427532813280328671827194609510a674a2747164a743a24392439043867273426142813282715421732153214321502140213210 2 4 (-91387172291385) box21932_11_gram28 box21932_11_gram29
private theorem box21932_11_gram27_checked : box21932_11_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram27_run box21932_11_gram27_left_eq box21932_11_gram27_right_eq box21932_11_gram28_checked box21932_11_gram29_checked

def box21932_11_gram25 : Tree 12 := .split 10 0xa0429460a2747164a74360727642614270424021 1 2 (77626467017982) box21932_11_gram26 box21932_11_gram27
private theorem box21932_11_gram25_checked : box21932_11_gram25.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram25_run box21932_11_gram25_left_eq box21932_11_gram25_right_eq box21932_11_gram26_checked box21932_11_gram27_checked

def box21932_11_gram21 : Tree 12 := .split 3 0x617271423210 2 4 (-96455726282638) box21932_11_gram22 box21932_11_gram25
private theorem box21932_11_gram21_checked : box21932_11_gram21.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram21_run box21932_11_gram21_left_eq box21932_11_gram21_right_eq box21932_11_gram22_checked box21932_11_gram25_checked

def box21932_11_gram19 : Tree 12 := .split 7 0x5431403143214372764243515421 1 2 (69992577481521) box21932_11_gram20 box21932_11_gram21
private theorem box21932_11_gram19_checked : box21932_11_gram19.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram19_run box21932_11_gram19_left_eq box21932_11_gram19_right_eq box21932_11_gram20_checked box21932_11_gram21_checked

private def box21932_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram18_right.bind (run row21932Orientation.signs 3 0x764254324321))).map Grid.toRows)
private def box21932_11_gram30_run0 : Option (Grid 12) := box21932_11_gram30_run0Rows.map Grid.ofRows
private theorem box21932_11_gram30_run0_eq : (box21932_11_gram18_right.bind (run row21932Orientation.signs 3 0x764254324321)) = box21932_11_gram30_run0 := by decide +kernel

private theorem box21932_11_gram30_run : box21932_11_gram18_right.bind (run row21932Orientation.signs 3 0x764254324321) = box21932_11_gram30_run0 :=
  box21932_11_gram30_run0_eq

private def box21932_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram30_run0 0 0 1 2 (69992577481521) false).map Grid.toRows)
private def box21932_11_gram30_left : Option (Grid 12) := box21932_11_gram30_leftRows.map Grid.ofRows
private theorem box21932_11_gram30_left_eq : splitChild? row21932Orientation.signs box21932_11_gram30_run0 0 0 1 2 (69992577481521) false = box21932_11_gram30_left := by decide +kernel

private def box21932_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram30_run0 0 0 1 2 (69992577481521) true).map Grid.toRows)
private def box21932_11_gram30_right : Option (Grid 12) := box21932_11_gram30_rightRows.map Grid.ofRows
private theorem box21932_11_gram30_right_eq : splitChild? row21932Orientation.signs box21932_11_gram30_run0 0 0 1 2 (69992577481521) true = box21932_11_gram30_right := by decide +kernel

private def box21932_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram30_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_11_gram31_run0 : Option (Grid 12) := box21932_11_gram31_run0Rows.map Grid.ofRows
private theorem box21932_11_gram31_run0_eq : (box21932_11_gram30_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_11_gram31_run0 := by decide +kernel

private theorem box21932_11_gram31_run : box21932_11_gram30_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_11_gram31_run0 :=
  box21932_11_gram31_run0_eq

def box21932_11_gram31 : Tree 12 := .close 2 0x31203251
private theorem box21932_11_gram31_checked : box21932_11_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram31_run (by decide +kernel)

private def box21932_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram30_right.bind (run row21932Orientation.signs 2 0x61725021))).map Grid.toRows)
private def box21932_11_gram32_run0 : Option (Grid 12) := box21932_11_gram32_run0Rows.map Grid.ofRows
private theorem box21932_11_gram32_run0_eq : (box21932_11_gram30_right.bind (run row21932Orientation.signs 2 0x61725021)) = box21932_11_gram32_run0 := by decide +kernel

private theorem box21932_11_gram32_run : box21932_11_gram30_right.bind (run row21932Orientation.signs 2 0x61725021) = box21932_11_gram32_run0 :=
  box21932_11_gram32_run0_eq

private def box21932_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram32_run0 0 0 2 4 (-76181510317627) false).map Grid.toRows)
private def box21932_11_gram32_left : Option (Grid 12) := box21932_11_gram32_leftRows.map Grid.ofRows
private theorem box21932_11_gram32_left_eq : splitChild? row21932Orientation.signs box21932_11_gram32_run0 0 0 2 4 (-76181510317627) false = box21932_11_gram32_left := by decide +kernel

private def box21932_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram32_run0 0 0 2 4 (-76181510317627) true).map Grid.toRows)
private def box21932_11_gram32_right : Option (Grid 12) := box21932_11_gram32_rightRows.map Grid.ofRows
private theorem box21932_11_gram32_right_eq : splitChild? row21932Orientation.signs box21932_11_gram32_run0 0 0 2 4 (-76181510317627) true = box21932_11_gram32_right := by decide +kernel

private def box21932_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram32_left.bind (run row21932Orientation.signs 10 0x9762924090439460607276427042405154214321))).map Grid.toRows)
private def box21932_11_gram33_run0 : Option (Grid 12) := box21932_11_gram33_run0Rows.map Grid.ofRows
private theorem box21932_11_gram33_run0_eq : (box21932_11_gram32_left.bind (run row21932Orientation.signs 10 0x9762924090439460607276427042405154214321)) = box21932_11_gram33_run0 := by decide +kernel

private theorem box21932_11_gram33_run : box21932_11_gram32_left.bind (run row21932Orientation.signs 10 0x9762924090439460607276427042405154214321) = box21932_11_gram33_run0 :=
  box21932_11_gram33_run0_eq

private def box21932_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram33_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21932_11_gram33_left : Option (Grid 12) := box21932_11_gram33_leftRows.map Grid.ofRows
private theorem box21932_11_gram33_left_eq : splitChild? row21932Orientation.signs box21932_11_gram33_run0 0 0 1 2 (77626467017982) false = box21932_11_gram33_left := by decide +kernel

private def box21932_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram33_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21932_11_gram33_right : Option (Grid 12) := box21932_11_gram33_rightRows.map Grid.ofRows
private theorem box21932_11_gram33_right_eq : splitChild? row21932Orientation.signs box21932_11_gram33_run0 0 0 1 2 (77626467017982) true = box21932_11_gram33_right := by decide +kernel

private def box21932_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram33_left.bind (run row21932Orientation.signs 32 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493987186718271b6959543914397629460924095109243914390437532843281328271654194609043867273427142614282714051542173215321432150213210))).map Grid.toRows)
private def box21932_11_gram34_run0 : Option (Grid 12) := box21932_11_gram34_run0Rows.map Grid.ofRows
private theorem box21932_11_gram34_run0_eq : (box21932_11_gram33_left.bind (run row21932Orientation.signs 32 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493987186718271b6959543914397629460924095109243914390437532843281328271654194609043867273427142614282714051542173215321432150213210)) = box21932_11_gram34_run0 := by decide +kernel

private def box21932_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram34_run0.bind (run row21932Orientation.signs 14 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493))).map Grid.toRows)
private def box21932_11_gram34_run32 : Option (Grid 12) := box21932_11_gram34_run32Rows.map Grid.ofRows
private theorem box21932_11_gram34_run32_eq : (box21932_11_gram34_run0.bind (run row21932Orientation.signs 14 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493)) = box21932_11_gram34_run32 := by decide +kernel

private theorem box21932_11_gram34_run : box21932_11_gram33_left.bind (run row21932Orientation.signs 46 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493987186718271b6959543914397629460924095109243914390437532843281328271654194609043867273427142614282714051542173215321432150213210) = box21932_11_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 14 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493987186718271b6959543914397629460924095109243914390437532843281328271654194609043867273427142614282714051542173215321432150213210 box21932_11_gram34_run0_eq (box21932_11_gram34_run32_eq)

private def box21932_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram34_run32 0 0 2 4 (-81250064308880) false).map Grid.toRows)
private def box21932_11_gram34_left : Option (Grid 12) := box21932_11_gram34_leftRows.map Grid.ofRows
private theorem box21932_11_gram34_left_eq : splitChild? row21932Orientation.signs box21932_11_gram34_run32 0 0 2 4 (-81250064308880) false = box21932_11_gram34_left := by decide +kernel

private def box21932_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram34_run32 0 0 2 4 (-81250064308880) true).map Grid.toRows)
private def box21932_11_gram34_right : Option (Grid 12) := box21932_11_gram34_rightRows.map Grid.ofRows
private theorem box21932_11_gram34_right_eq : splitChild? row21932Orientation.signs box21932_11_gram34_run32 0 0 2 4 (-81250064308880) true = box21932_11_gram34_right := by decide +kernel

private def box21932_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram34_left.bind (run row21932Orientation.signs 28 0xa382a3428271a240a0b9b065a274813282716541b690a960b065a674a054a743b0439043657260727642734271426142a042704254214321))).map Grid.toRows)
private def box21932_11_gram35_run0 : Option (Grid 12) := box21932_11_gram35_run0Rows.map Grid.ofRows
private theorem box21932_11_gram35_run0_eq : (box21932_11_gram34_left.bind (run row21932Orientation.signs 28 0xa382a3428271a240a0b9b065a274813282716541b690a960b065a674a054a743b0439043657260727642734271426142a042704254214321)) = box21932_11_gram35_run0 := by decide +kernel

private theorem box21932_11_gram35_run : box21932_11_gram34_left.bind (run row21932Orientation.signs 28 0xa382a3428271a240a0b9b065a274813282716541b690a960b065a674a054a743b0439043657260727642734271426142a042704254214321) = box21932_11_gram35_run0 :=
  box21932_11_gram35_run0_eq

def box21932_11_gram35 : Tree 12 := .close 28 0xa382a3428271a240a0b9b065a274813282716541b690a960b065a674a054a743b0439043657260727642734271426142a042704254214321
private theorem box21932_11_gram35_checked : box21932_11_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram35_run (by decide +kernel)

private def box21932_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram34_right.bind (run row21932Orientation.signs 31 0xa382a3428271a240a0b9b065a284849390438432813282716541b690a9609460a0868675b065a054b0439043607276426542714261427042405154214321))).map Grid.toRows)
private def box21932_11_gram36_run0 : Option (Grid 12) := box21932_11_gram36_run0Rows.map Grid.ofRows
private theorem box21932_11_gram36_run0_eq : (box21932_11_gram34_right.bind (run row21932Orientation.signs 31 0xa382a3428271a240a0b9b065a284849390438432813282716541b690a9609460a0868675b065a054b0439043607276426542714261427042405154214321)) = box21932_11_gram36_run0 := by decide +kernel

private theorem box21932_11_gram36_run : box21932_11_gram34_right.bind (run row21932Orientation.signs 31 0xa382a3428271a240a0b9b065a284849390438432813282716541b690a9609460a0868675b065a054b0439043607276426542714261427042405154214321) = box21932_11_gram36_run0 :=
  box21932_11_gram36_run0_eq

def box21932_11_gram36 : Tree 12 := .close 31 0xa382a3428271a240a0b9b065a284849390438432813282716541b690a9609460a0868675b065a054b0439043607276426542714261427042405154214321
private theorem box21932_11_gram36_checked : box21932_11_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram36_run (by decide +kernel)

def box21932_11_gram34 : Tree 12 := .split 46 0xa5b9a9b5a5b9a9b5a940a042a587a086a274853281328032a7848493987186718271b6959543914397629460924095109243914390437532843281328271654194609043867273427142614282714051542173215321432150213210 2 4 (-81250064308880) box21932_11_gram35 box21932_11_gram36
private theorem box21932_11_gram34_checked : box21932_11_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram34_run box21932_11_gram34_left_eq box21932_11_gram34_right_eq box21932_11_gram35_checked box21932_11_gram36_checked

private def box21932_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram33_right.bind (run row21932Orientation.signs 32 0xa960a587a086a0428532803286718271a784a274843281328271813282719460a7848493904386727532843281329871827194609143904373427142614281328271732153214321502140213210))).map Grid.toRows)
private def box21932_11_gram37_run0 : Option (Grid 12) := box21932_11_gram37_run0Rows.map Grid.ofRows
private theorem box21932_11_gram37_run0_eq : (box21932_11_gram33_right.bind (run row21932Orientation.signs 32 0xa960a587a086a0428532803286718271a784a274843281328271813282719460a7848493904386727532843281329871827194609143904373427142614281328271732153214321502140213210)) = box21932_11_gram37_run0 := by decide +kernel

private def box21932_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram37_run0.bind (run row21932Orientation.signs 7 0xa960a587a086a042853280328671))).map Grid.toRows)
private def box21932_11_gram37_run32 : Option (Grid 12) := box21932_11_gram37_run32Rows.map Grid.ofRows
private theorem box21932_11_gram37_run32_eq : (box21932_11_gram37_run0.bind (run row21932Orientation.signs 7 0xa960a587a086a042853280328671)) = box21932_11_gram37_run32 := by decide +kernel

private theorem box21932_11_gram37_run : box21932_11_gram33_right.bind (run row21932Orientation.signs 39 0xa960a587a086a0428532803286718271a784a274843281328271813282719460a7848493904386727532843281329871827194609143904373427142614281328271732153214321502140213210) = box21932_11_gram37_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0xa960a587a086a0428532803286718271a784a274843281328271813282719460a7848493904386727532843281329871827194609143904373427142614281328271732153214321502140213210 box21932_11_gram37_run0_eq (box21932_11_gram37_run32_eq)

private def box21932_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram37_run32 0 0 2 4 (-81250064308880) false).map Grid.toRows)
private def box21932_11_gram37_left : Option (Grid 12) := box21932_11_gram37_leftRows.map Grid.ofRows
private theorem box21932_11_gram37_left_eq : splitChild? row21932Orientation.signs box21932_11_gram37_run32 0 0 2 4 (-81250064308880) false = box21932_11_gram37_left := by decide +kernel

private def box21932_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram37_run32 0 0 2 4 (-81250064308880) true).map Grid.toRows)
private def box21932_11_gram37_right : Option (Grid 12) := box21932_11_gram37_rightRows.map Grid.ofRows
private theorem box21932_11_gram37_right_eq : splitChild? row21932Orientation.signs box21932_11_gram37_run32 0 0 2 4 (-81250064308880) true = box21932_11_gram37_right := by decide +kernel

private def box21932_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram37_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a0549543946095baa5b9a587a9b595439043853275328271a9609460a5b9a587a9b5a784a674a0548493a743954390436072764273427142a0427042542143214021))).map Grid.toRows)
private def box21932_11_gram38_run0 : Option (Grid 12) := box21932_11_gram38_run0Rows.map Grid.ofRows
private theorem box21932_11_gram38_run0_eq : (box21932_11_gram37_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a0549543946095baa5b9a587a9b595439043853275328271a9609460a5b9a587a9b5a784a674a0548493a743954390436072764273427142a0427042542143214021)) = box21932_11_gram38_run0 := by decide +kernel

private def box21932_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram38_run0.bind (run row21932Orientation.signs 4 0xa096a9b5a674a054))).map Grid.toRows)
private def box21932_11_gram38_run32 : Option (Grid 12) := box21932_11_gram38_run32Rows.map Grid.ofRows
private theorem box21932_11_gram38_run32_eq : (box21932_11_gram38_run0.bind (run row21932Orientation.signs 4 0xa096a9b5a674a054)) = box21932_11_gram38_run32 := by decide +kernel

private theorem box21932_11_gram38_run : box21932_11_gram37_left.bind (run row21932Orientation.signs 36 0xa096a9b5a674a0549543946095baa5b9a587a9b595439043853275328271a9609460a5b9a587a9b5a784a674a0548493a743954390436072764273427142a0427042542143214021) = box21932_11_gram38_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0xa096a9b5a674a0549543946095baa5b9a587a9b595439043853275328271a9609460a5b9a587a9b5a784a674a0548493a743954390436072764273427142a0427042542143214021 box21932_11_gram38_run0_eq (box21932_11_gram38_run32_eq)

def box21932_11_gram38 : Tree 12 := .close 36 0xa096a9b5a674a0549543946095baa5b9a587a9b595439043853275328271a9609460a5b9a587a9b5a784a674a0548493a743954390436072764273427142a0427042542143214021
private theorem box21932_11_gram38_checked : box21932_11_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram38_run (by decide +kernel)

private def box21932_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram37_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9a587a9b5a7848493954392439043853275328271a9609460a5b9a587a086a9b58675a054a74395439043607276426542a3427342714270428432542143214021))).map Grid.toRows)
private def box21932_11_gram39_run0 : Option (Grid 12) := box21932_11_gram39_run0Rows.map Grid.ofRows
private theorem box21932_11_gram39_run0_eq : (box21932_11_gram37_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9a587a9b5a7848493954392439043853275328271a9609460a5b9a587a086a9b58675a054a74395439043607276426542a3427342714270428432542143214021)) = box21932_11_gram39_run0 := by decide +kernel

private def box21932_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram39_run0.bind (run row21932Orientation.signs 12 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9))).map Grid.toRows)
private def box21932_11_gram39_run32 : Option (Grid 12) := box21932_11_gram39_run32Rows.map Grid.ofRows
private theorem box21932_11_gram39_run32_eq : (box21932_11_gram39_run0.bind (run row21932Orientation.signs 12 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9)) = box21932_11_gram39_run32 := by decide +kernel

private theorem box21932_11_gram39_run : box21932_11_gram37_right.bind (run row21932Orientation.signs 44 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9a587a9b5a7848493954392439043853275328271a9609460a5b9a587a086a9b58675a054a74395439043607276426542a3427342714270428432542143214021) = box21932_11_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 12 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9a587a9b5a7848493954392439043853275328271a9609460a5b9a587a086a9b58675a054a74395439043607276426542a3427342714270428432542143214021 box21932_11_gram39_run0_eq (box21932_11_gram39_run32_eq)

def box21932_11_gram39 : Tree 12 := .close 44 0x95baa5b9a9b5a974a754a753954397629460924095baa5b9a587a9b5a7848493954392439043853275328271a9609460a5b9a587a086a9b58675a054a74395439043607276426542a3427342714270428432542143214021
private theorem box21932_11_gram39_checked : box21932_11_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram39_run (by decide +kernel)

def box21932_11_gram37 : Tree 12 := .split 39 0xa960a587a086a0428532803286718271a784a274843281328271813282719460a7848493904386727532843281329871827194609143904373427142614281328271732153214321502140213210 2 4 (-81250064308880) box21932_11_gram38 box21932_11_gram39
private theorem box21932_11_gram37_checked : box21932_11_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram37_run box21932_11_gram37_left_eq box21932_11_gram37_right_eq box21932_11_gram38_checked box21932_11_gram39_checked

def box21932_11_gram33 : Tree 12 := .split 10 0x9762924090439460607276427042405154214321 1 2 (77626467017982) box21932_11_gram34 box21932_11_gram37
private theorem box21932_11_gram33_checked : box21932_11_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram33_run box21932_11_gram33_left_eq box21932_11_gram33_right_eq box21932_11_gram34_checked box21932_11_gram37_checked

private def box21932_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram32_right.bind (run row21932Orientation.signs 15 0x94609043946090439460a2647164a0646072764261427042405154214321))).map Grid.toRows)
private def box21932_11_gram40_run0 : Option (Grid 12) := box21932_11_gram40_run0Rows.map Grid.ofRows
private theorem box21932_11_gram40_run0_eq : (box21932_11_gram32_right.bind (run row21932Orientation.signs 15 0x94609043946090439460a2647164a0646072764261427042405154214321)) = box21932_11_gram40_run0 := by decide +kernel

private theorem box21932_11_gram40_run : box21932_11_gram32_right.bind (run row21932Orientation.signs 15 0x94609043946090439460a2647164a0646072764261427042405154214321) = box21932_11_gram40_run0 :=
  box21932_11_gram40_run0_eq

private def box21932_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram40_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21932_11_gram40_left : Option (Grid 12) := box21932_11_gram40_leftRows.map Grid.ofRows
private theorem box21932_11_gram40_left_eq : splitChild? row21932Orientation.signs box21932_11_gram40_run0 0 0 1 2 (77626467017982) false = box21932_11_gram40_left := by decide +kernel

private def box21932_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram40_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21932_11_gram40_right : Option (Grid 12) := box21932_11_gram40_rightRows.map Grid.ofRows
private theorem box21932_11_gram40_right_eq : splitChild? row21932Orientation.signs box21932_11_gram40_run0 0 0 1 2 (77626467017982) true = box21932_11_gram40_right := by decide +kernel

private def box21932_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram40_left.bind (run row21932Orientation.signs 32 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043853284328271b690b4909460a940a0868675b0656541b69571649543b04390436072614270428532753281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_11_gram41_run0 : Option (Grid 12) := box21932_11_gram41_run0Rows.map Grid.ofRows
private theorem box21932_11_gram41_run0_eq : (box21932_11_gram40_left.bind (run row21932Orientation.signs 32 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043853284328271b690b4909460a940a0868675b0656541b69571649543b04390436072614270428532753281328032827140516541542173215321432150213210)) = box21932_11_gram41_run0 := by decide +kernel

private def box21932_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram41_run0.bind (run row21932Orientation.signs 14 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043))).map Grid.toRows)
private def box21932_11_gram41_run32 : Option (Grid 12) := box21932_11_gram41_run32Rows.map Grid.ofRows
private theorem box21932_11_gram41_run32_eq : (box21932_11_gram41_run0.bind (run row21932Orientation.signs 14 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043)) = box21932_11_gram41_run32 := by decide +kernel

private theorem box21932_11_gram41_run : box21932_11_gram40_left.bind (run row21932Orientation.signs 46 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043853284328271b690b4909460a940a0868675b0656541b69571649543b04390436072614270428532753281328032827140516541542173215321432150213210) = box21932_11_gram41_run32 :=
  run_from_eq row21932Orientation.signs 32 14 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043853284328271b690b4909460a940a0868675b0656541b69571649543b04390436072614270428532753281328032827140516541542173215321432150213210 box21932_11_gram41_run0_eq (box21932_11_gram41_run32_eq)

def box21932_11_gram41 : Tree 12 := .close 46 0xb86585b4b8a4b4a0b690b490946084baa0b9a0868675b865b0659043853284328271b690b4909460a940a0868675b0656541b69571649543b04390436072614270428532753281328032827140516541542173215321432150213210
private theorem box21932_11_gram41_checked : box21932_11_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram41_run (by decide +kernel)

private def box21932_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram40_right.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a086867595439143904397628532753281328032867182716541a9609460a9409240a0868675a16471649243904360727342614270428532753281328032827140516541542173215321432150213210))).map Grid.toRows)
private def box21932_11_gram42_run0 : Option (Grid 12) := box21932_11_gram42_run0Rows.map Grid.ofRows
private theorem box21932_11_gram42_run0_eq : (box21932_11_gram40_right.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a086867595439143904397628532753281328032867182716541a9609460a9409240a0868675a16471649243904360727342614270428532753281328032827140516541542173215321432150213210)) = box21932_11_gram42_run0 := by decide +kernel

private def box21932_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram42_run0.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a0868675954391439043976285327532))).map Grid.toRows)
private def box21932_11_gram42_run32 : Option (Grid 12) := box21932_11_gram42_run32Rows.map Grid.ofRows
private theorem box21932_11_gram42_run32_eq : (box21932_11_gram42_run0.bind (run row21932Orientation.signs 32 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a0868675954391439043976285327532)) = box21932_11_gram42_run32 := by decide +kernel

private def box21932_11_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram42_run32.bind (run row21932Orientation.signs 27 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5))).map Grid.toRows)
private def box21932_11_gram42_run64 : Option (Grid 12) := box21932_11_gram42_run64Rows.map Grid.ofRows
private theorem box21932_11_gram42_run64_eq : (box21932_11_gram42_run32.bind (run row21932Orientation.signs 27 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5)) = box21932_11_gram42_run64 := by decide +kernel

private theorem box21932_11_gram42_run : box21932_11_gram40_right.bind (run row21932Orientation.signs 91 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a086867595439143904397628532753281328032867182716541a9609460a9409240a0868675a16471649243904360727342614270428532753281328032827140516541542173215321432150213210) = box21932_11_gram42_run64 :=
  run_from_eq row21932Orientation.signs 32 59 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a086867595439143904397628532753281328032867182716541a9609460a9409240a0868675a16471649243904360727342614270428532753281328032827140516541542173215321432150213210 box21932_11_gram42_run0_eq (run_from_eq row21932Orientation.signs 32 27 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a0868675954391439043976285327532 box21932_11_gram42_run32_eq (box21932_11_gram42_run64_eq))

def box21932_11_gram42 : Tree 12 := .close 91 0x954353a243a2a382a251549095baa5b9a58785a6a9b5867585a4a154a751a960a64095baa5b9a587a9b5a765a054a96095baa5b9a9b5a154a054a960a5b9a9b5a054a940a5b9a587a0868675a784a05484939543853284329871867182719460a940a5b9a586a086867595439143904397628532753281328032867182716541a9609460a9409240a0868675a16471649243904360727342614270428532753281328032827140516541542173215321432150213210
private theorem box21932_11_gram42_checked : box21932_11_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram42_run (by decide +kernel)

def box21932_11_gram40 : Tree 12 := .split 15 0x94609043946090439460a2647164a0646072764261427042405154214321 1 2 (77626467017982) box21932_11_gram41 box21932_11_gram42
private theorem box21932_11_gram40_checked : box21932_11_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram40_run box21932_11_gram40_left_eq box21932_11_gram40_right_eq box21932_11_gram41_checked box21932_11_gram42_checked

def box21932_11_gram32 : Tree 12 := .split 2 0x61725021 2 4 (-76181510317627) box21932_11_gram33 box21932_11_gram40
private theorem box21932_11_gram32_checked : box21932_11_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram32_run box21932_11_gram32_left_eq box21932_11_gram32_right_eq box21932_11_gram33_checked box21932_11_gram40_checked

def box21932_11_gram30 : Tree 12 := .split 3 0x764254324321 1 2 (69992577481521) box21932_11_gram31 box21932_11_gram32
private theorem box21932_11_gram30_checked : box21932_11_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram30_run box21932_11_gram30_left_eq box21932_11_gram30_right_eq box21932_11_gram31_checked box21932_11_gram32_checked

def box21932_11_gram18 : Tree 12 := .split 13 0x7032321021535321321021535321321021535321321021533210 2 4 (-86318618300132) box21932_11_gram19 box21932_11_gram30
theorem box21932_11_gram18_checked : box21932_11_gram18.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram18_run box21932_11_gram18_left_eq box21932_11_gram18_right_eq box21932_11_gram19_checked box21932_11_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
