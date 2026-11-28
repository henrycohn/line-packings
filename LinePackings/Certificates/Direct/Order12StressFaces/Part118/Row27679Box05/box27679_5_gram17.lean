module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram16_left.bind (run row27679Orientation.signs 7 0xa821213032102130827132717531))).map Grid.toRows)
private def box27679_5_gram17_run0 : Option (Grid 12) := box27679_5_gram17_run0Rows.map Grid.ofRows
private theorem box27679_5_gram17_run0_eq : (box27679_5_gram16_left.bind (run row27679Orientation.signs 7 0xa821213032102130827132717531)) = box27679_5_gram17_run0 := by decide +kernel

private theorem box27679_5_gram17_run : box27679_5_gram16_left.bind (run row27679Orientation.signs 7 0xa821213032102130827132717531) = box27679_5_gram17_run0 :=
  box27679_5_gram17_run0_eq

private def box27679_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram17_run0 0 0 3 4 (145441184225994) false).map Grid.toRows)
private def box27679_5_gram17_left : Option (Grid 12) := box27679_5_gram17_leftRows.map Grid.ofRows
private theorem box27679_5_gram17_left_eq : splitChild? row27679Orientation.signs box27679_5_gram17_run0 0 0 3 4 (145441184225994) false = box27679_5_gram17_left := by decide +kernel

private def box27679_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram17_run0 0 0 3 4 (145441184225994) true).map Grid.toRows)
private def box27679_5_gram17_right : Option (Grid 12) := box27679_5_gram17_rightRows.map Grid.ofRows
private theorem box27679_5_gram17_right_eq : splitChild? row27679Orientation.signs box27679_5_gram17_run0 0 0 3 4 (145441184225994) true = box27679_5_gram17_right := by decide +kernel

private def box27679_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram17_left.bind (run row27679Orientation.signs 15 0x5341a8213210a17254712130321097402130327175417341704154314031))).map Grid.toRows)
private def box27679_5_gram18_run0 : Option (Grid 12) := box27679_5_gram18_run0Rows.map Grid.ofRows
private theorem box27679_5_gram18_run0_eq : (box27679_5_gram17_left.bind (run row27679Orientation.signs 15 0x5341a8213210a17254712130321097402130327175417341704154314031)) = box27679_5_gram18_run0 := by decide +kernel

private theorem box27679_5_gram18_run : box27679_5_gram17_left.bind (run row27679Orientation.signs 15 0x5341a8213210a17254712130321097402130327175417341704154314031) = box27679_5_gram18_run0 :=
  box27679_5_gram18_run0_eq

private def box27679_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram18_run0 0 0 1 7 (-131319707972940) false).map Grid.toRows)
private def box27679_5_gram18_left : Option (Grid 12) := box27679_5_gram18_leftRows.map Grid.ofRows
private theorem box27679_5_gram18_left_eq : splitChild? row27679Orientation.signs box27679_5_gram18_run0 0 0 1 7 (-131319707972940) false = box27679_5_gram18_left := by decide +kernel

private def box27679_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram18_run0 0 0 1 7 (-131319707972940) true).map Grid.toRows)
private def box27679_5_gram18_right : Option (Grid 12) := box27679_5_gram18_rightRows.map Grid.ofRows
private theorem box27679_5_gram18_right_eq : splitChild? row27679Orientation.signs box27679_5_gram18_run0 0 0 1 7 (-131319707972940) true = box27679_5_gram18_right := by decide +kernel

private def box27679_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram18_left.bind (run row27679Orientation.signs 12 0xa38773a5a37575a3a821a321a397a387a175217375417341))).map Grid.toRows)
private def box27679_5_gram19_run0 : Option (Grid 12) := box27679_5_gram19_run0Rows.map Grid.ofRows
private theorem box27679_5_gram19_run0_eq : (box27679_5_gram18_left.bind (run row27679Orientation.signs 12 0xa38773a5a37575a3a821a321a397a387a175217375417341)) = box27679_5_gram19_run0 := by decide +kernel

private theorem box27679_5_gram19_run : box27679_5_gram18_left.bind (run row27679Orientation.signs 12 0xa38773a5a37575a3a821a321a397a387a175217375417341) = box27679_5_gram19_run0 :=
  box27679_5_gram19_run0_eq

def box27679_5_gram19 : Tree 12 := .close 12 0xa38773a5a37575a3a821a321a397a387a175217375417341
private theorem box27679_5_gram19_checked : box27679_5_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram19_run (by decide +kernel)

private def box27679_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram18_right.bind (run row27679Orientation.signs 16 0x53a7a38773a5a37575a375635341a3212130a397a387a1757563547132717341))).map Grid.toRows)
private def box27679_5_gram20_run0 : Option (Grid 12) := box27679_5_gram20_run0Rows.map Grid.ofRows
private theorem box27679_5_gram20_run0_eq : (box27679_5_gram18_right.bind (run row27679Orientation.signs 16 0x53a7a38773a5a37575a375635341a3212130a397a387a1757563547132717341)) = box27679_5_gram20_run0 := by decide +kernel

private theorem box27679_5_gram20_run : box27679_5_gram18_right.bind (run row27679Orientation.signs 16 0x53a7a38773a5a37575a375635341a3212130a397a387a1757563547132717341) = box27679_5_gram20_run0 :=
  box27679_5_gram20_run0_eq

def box27679_5_gram20 : Tree 12 := .close 16 0x53a7a38773a5a37575a375635341a3212130a397a387a1757563547132717341
private theorem box27679_5_gram20_checked : box27679_5_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram20_run (by decide +kernel)

def box27679_5_gram18 : Tree 12 := .split 15 0x5341a8213210a17254712130321097402130327175417341704154314031 1 7 (-131319707972940) box27679_5_gram19 box27679_5_gram20
private theorem box27679_5_gram18_checked : box27679_5_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram18_run box27679_5_gram18_left_eq box27679_5_gram18_right_eq box27679_5_gram19_checked box27679_5_gram20_checked

private def box27679_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram17_right.bind (run row27679Orientation.signs 11 0x75bab5435471b7939740b38491439043734170414031))).map Grid.toRows)
private def box27679_5_gram21_run0 : Option (Grid 12) := box27679_5_gram21_run0Rows.map Grid.ofRows
private theorem box27679_5_gram21_run0_eq : (box27679_5_gram17_right.bind (run row27679Orientation.signs 11 0x75bab5435471b7939740b38491439043734170414031)) = box27679_5_gram21_run0 := by decide +kernel

private theorem box27679_5_gram21_run : box27679_5_gram17_right.bind (run row27679Orientation.signs 11 0x75bab5435471b7939740b38491439043734170414031) = box27679_5_gram21_run0 :=
  box27679_5_gram21_run0_eq

private def box27679_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram21_run0 0 0 1 7 (-131319707972940) false).map Grid.toRows)
private def box27679_5_gram21_left : Option (Grid 12) := box27679_5_gram21_leftRows.map Grid.ofRows
private theorem box27679_5_gram21_left_eq : splitChild? row27679Orientation.signs box27679_5_gram21_run0 0 0 1 7 (-131319707972940) false = box27679_5_gram21_left := by decide +kernel

private def box27679_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram21_run0 0 0 1 7 (-131319707972940) true).map Grid.toRows)
private def box27679_5_gram21_right : Option (Grid 12) := box27679_5_gram21_rightRows.map Grid.ofRows
private theorem box27679_5_gram21_right_eq : splitChild? row27679Orientation.signs box27679_5_gram21_run0 0 0 1 7 (-131319707972940) true = box27679_5_gram21_right := by decide +kernel

private def box27679_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram21_left.bind (run row27679Orientation.signs 32 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041a321321075bab5a785a7a397a175b7939073b543a1725471a821b790974091402130321075baa387b084b793b08390738073b543a07254713271734170417531))).map Grid.toRows)
private def box27679_5_gram22_run0 : Option (Grid 12) := box27679_5_gram22_run0Rows.map Grid.ofRows
private theorem box27679_5_gram22_run0_eq : (box27679_5_gram21_left.bind (run row27679Orientation.signs 32 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041a321321075bab5a785a7a397a175b7939073b543a1725471a821b790974091402130321075baa387b084b793b08390738073b543a07254713271734170417531)) = box27679_5_gram22_run0 := by decide +kernel

private def box27679_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram22_run0.bind (run row27679Orientation.signs 23 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041))).map Grid.toRows)
private def box27679_5_gram22_run32 : Option (Grid 12) := box27679_5_gram22_run32Rows.map Grid.ofRows
private theorem box27679_5_gram22_run32_eq : (box27679_5_gram22_run0.bind (run row27679Orientation.signs 23 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041)) = box27679_5_gram22_run32 := by decide +kernel

private theorem box27679_5_gram22_run : box27679_5_gram21_left.bind (run row27679Orientation.signs 55 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041a321321075bab5a785a7a397a175b7939073b543a1725471a821b790974091402130321075baa387b084b793b08390738073b543a07254713271734170417531) = box27679_5_gram22_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041a321321075bab5a785a7a397a175b7939073b543a1725471a821b790974091402130321075baa387b084b793b08390738073b543a07254713271734170417531 box27679_5_gram22_run0_eq (box27679_5_gram22_run32_eq)

def box27679_5_gram22 : Tree 12 := .close 55 0xb0a4b084a054a4715471a4b0b49075baa1b8b1a7b0a7b7a5a175b584a854b054a054b193a073a471547170515041a321321075bab5a785a7a397a175b7939073b543a1725471a821b790974091402130321075baa387b084b793b08390738073b543a07254713271734170417531
private theorem box27679_5_gram22_checked : box27679_5_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram22_run (by decide +kernel)

private def box27679_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram21_right.bind (run row27679Orientation.signs 16 0x75bab5435471974075bab7939073b5435471974075ba9073b543547173417041))).map Grid.toRows)
private def box27679_5_gram23_run0 : Option (Grid 12) := box27679_5_gram23_run0Rows.map Grid.ofRows
private theorem box27679_5_gram23_run0_eq : (box27679_5_gram21_right.bind (run row27679Orientation.signs 16 0x75bab5435471974075bab7939073b5435471974075ba9073b543547173417041)) = box27679_5_gram23_run0 := by decide +kernel

private theorem box27679_5_gram23_run : box27679_5_gram21_right.bind (run row27679Orientation.signs 16 0x75bab5435471974075bab7939073b5435471974075ba9073b543547173417041) = box27679_5_gram23_run0 :=
  box27679_5_gram23_run0_eq

private def box27679_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram23_run0 0 0 3 4 (155535069951680) false).map Grid.toRows)
private def box27679_5_gram23_left : Option (Grid 12) := box27679_5_gram23_leftRows.map Grid.ofRows
private theorem box27679_5_gram23_left_eq : splitChild? row27679Orientation.signs box27679_5_gram23_run0 0 0 3 4 (155535069951680) false = box27679_5_gram23_left := by decide +kernel

private def box27679_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram23_run0 0 0 3 4 (155535069951680) true).map Grid.toRows)
private def box27679_5_gram23_right : Option (Grid 12) := box27679_5_gram23_rightRows.map Grid.ofRows
private theorem box27679_5_gram23_right_eq : splitChild? row27679Orientation.signs box27679_5_gram23_run0 0 0 3 4 (155535069951680) true = box27679_5_gram23_right := by decide +kernel

private def box27679_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram23_left.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054b793a4535471754153415431a821b4909740b5402130321075baa397a387a175b084b793b0838073b54390438043547132717541734153417041504154314031))).map Grid.toRows)
private def box27679_5_gram24_run0 : Option (Grid 12) := box27679_5_gram24_run0Rows.map Grid.ofRows
private theorem box27679_5_gram24_run0_eq : (box27679_5_gram23_left.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054b793a4535471754153415431a821b4909740b5402130321075baa397a387a175b084b793b0838073b54390438043547132717541734153417041504154314031)) = box27679_5_gram24_run0 := by decide +kernel

private def box27679_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram24_run0.bind (run row27679Orientation.signs 24 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054))).map Grid.toRows)
private def box27679_5_gram24_run32 : Option (Grid 12) := box27679_5_gram24_run32Rows.map Grid.ofRows
private theorem box27679_5_gram24_run32_eq : (box27679_5_gram24_run0.bind (run row27679Orientation.signs 24 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054)) = box27679_5_gram24_run32 := by decide +kernel

private theorem box27679_5_gram24_run : box27679_5_gram23_left.bind (run row27679Orientation.signs 56 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054b793a4535471754153415431a821b4909740b5402130321075baa397a387a175b084b793b0838073b54390438043547132717541734153417041504154314031) = box27679_5_gram24_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054b793a4535471754153415431a821b4909740b5402130321075baa397a387a175b084b793b0838073b54390438043547132717541734153417041504154314031 box27679_5_gram24_run0_eq (box27679_5_gram24_run32_eq)

def box27679_5_gram24 : Tree 12 := .close 56 0xb097b7a5b0a4b054a054a073a453a47154715371a321b490b5402130321075bab5a7a387a087b7a5a175b084a174b054b793a4535471754153415431a821b4909740b5402130321075baa397a387a175b084b793b0838073b54390438043547132717541734153417041504154314031
private theorem box27679_5_gram24_checked : box27679_5_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram24_run (by decide +kernel)

private def box27679_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram23_right.bind (run row27679Orientation.signs 32 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5a175b08454715371b490b54075bab084b793b54354715041b49032709740914075baa387b384b084b793b0838073b543914390438043a0725471734170414031))).map Grid.toRows)
private def box27679_5_gram25_run0 : Option (Grid 12) := box27679_5_gram25_run0Rows.map Grid.ofRows
private theorem box27679_5_gram25_run0_eq : (box27679_5_gram23_right.bind (run row27679Orientation.signs 32 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5a175b08454715371b490b54075bab084b793b54354715041b49032709740914075baa387b384b084b793b0838073b543914390438043a0725471734170414031)) = box27679_5_gram25_run0 := by decide +kernel

private def box27679_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram25_run0.bind (run row27679Orientation.signs 32 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5))).map Grid.toRows)
private def box27679_5_gram25_run32 : Option (Grid 12) := box27679_5_gram25_run32Rows.map Grid.ofRows
private theorem box27679_5_gram25_run32_eq : (box27679_5_gram25_run0.bind (run row27679Orientation.signs 32 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5)) = box27679_5_gram25_run32 := by decide +kernel

private def box27679_5_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram25_run32.bind (run row27679Orientation.signs 8 0xa9737351a9b075baa3b9a0b9b0a9a375))).map Grid.toRows)
private def box27679_5_gram25_run64 : Option (Grid 12) := box27679_5_gram25_run64Rows.map Grid.ofRows
private theorem box27679_5_gram25_run64_eq : (box27679_5_gram25_run32.bind (run row27679Orientation.signs 8 0xa9737351a9b075baa3b9a0b9b0a9a375)) = box27679_5_gram25_run64 := by decide +kernel

private theorem box27679_5_gram25_run : box27679_5_gram23_right.bind (run row27679Orientation.signs 72 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5a175b08454715371b490b54075bab084b793b54354715041b49032709740914075baa387b384b084b793b0838073b543914390438043a0725471734170414031) = box27679_5_gram25_run64 :=
  run_from_eq row27679Orientation.signs 32 40 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5a175b08454715371b490b54075bab084b793b54354715041b49032709740914075baa387b384b084b793b0838073b543914390438043a0725471734170414031 box27679_5_gram25_run0_eq (run_from_eq row27679Orientation.signs 32 8 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5 box27679_5_gram25_run32_eq (box27679_5_gram25_run64_eq))

def box27679_5_gram25 : Tree 12 := .close 72 0xa9737351a9b075baa3b9a0b9b0a9a375b584b084a054a971a4715471a9b0a4b0b790b49075baa0b985a7a175a854b054a054a073a971a4715471537154315031a321b490b54075bab5a785a7a397b7a5a175b08454715371b490b54075bab084b793b54354715041b49032709740914075baa387b384b084b793b0838073b543914390438043a0725471734170414031
private theorem box27679_5_gram25_checked : box27679_5_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram25_run (by decide +kernel)

def box27679_5_gram23 : Tree 12 := .split 16 0x75bab5435471974075bab7939073b5435471974075ba9073b543547173417041 3 4 (155535069951680) box27679_5_gram24 box27679_5_gram25
private theorem box27679_5_gram23_checked : box27679_5_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram23_run box27679_5_gram23_left_eq box27679_5_gram23_right_eq box27679_5_gram24_checked box27679_5_gram25_checked

def box27679_5_gram21 : Tree 12 := .split 11 0x75bab5435471b7939740b38491439043734170414031 1 7 (-131319707972940) box27679_5_gram22 box27679_5_gram23
private theorem box27679_5_gram21_checked : box27679_5_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram21_run box27679_5_gram21_left_eq box27679_5_gram21_right_eq box27679_5_gram22_checked box27679_5_gram23_checked

def box27679_5_gram17 : Tree 12 := .split 7 0xa821213032102130827132717531 3 4 (145441184225994) box27679_5_gram18 box27679_5_gram21
theorem box27679_5_gram17_checked : box27679_5_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram17_run box27679_5_gram17_left_eq box27679_5_gram17_right_eq box27679_5_gram18_checked box27679_5_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
