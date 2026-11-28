module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram14_left.bind (run row27679Orientation.signs 3 0x213032717531))).map Grid.toRows)
private def box27679_4_gram15_run0 : Option (Grid 12) := box27679_4_gram15_run0Rows.map Grid.ofRows
private theorem box27679_4_gram15_run0_eq : (box27679_4_gram14_left.bind (run row27679Orientation.signs 3 0x213032717531)) = box27679_4_gram15_run0 := by decide +kernel

private theorem box27679_4_gram15_run : box27679_4_gram14_left.bind (run row27679Orientation.signs 3 0x213032717531) = box27679_4_gram15_run0 :=
  box27679_4_gram15_run0_eq

private def box27679_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram15_run0 0 0 3 4 (144928142135798) false).map Grid.toRows)
private def box27679_4_gram15_left : Option (Grid 12) := box27679_4_gram15_leftRows.map Grid.ofRows
private theorem box27679_4_gram15_left_eq : splitChild? row27679Orientation.signs box27679_4_gram15_run0 0 0 3 4 (144928142135798) false = box27679_4_gram15_left := by decide +kernel

private def box27679_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram15_run0 0 0 3 4 (144928142135798) true).map Grid.toRows)
private def box27679_4_gram15_right : Option (Grid 12) := box27679_4_gram15_rightRows.map Grid.ofRows
private theorem box27679_4_gram15_right_eq : splitChild? row27679Orientation.signs box27679_4_gram15_run0 0 0 3 4 (144928142135798) true = box27679_4_gram15_right := by decide +kernel

private def box27679_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram15_left.bind (run row27679Orientation.signs 20 0xa8212130321085a7a172a82121303210a17575635341213054719740327175417341704154314031))).map Grid.toRows)
private def box27679_4_gram16_run0 : Option (Grid 12) := box27679_4_gram16_run0Rows.map Grid.ofRows
private theorem box27679_4_gram16_run0_eq : (box27679_4_gram15_left.bind (run row27679Orientation.signs 20 0xa8212130321085a7a172a82121303210a17575635341213054719740327175417341704154314031)) = box27679_4_gram16_run0 := by decide +kernel

private theorem box27679_4_gram16_run : box27679_4_gram15_left.bind (run row27679Orientation.signs 20 0xa8212130321085a7a172a82121303210a17575635341213054719740327175417341704154314031) = box27679_4_gram16_run0 :=
  box27679_4_gram16_run0_eq

private def box27679_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram16_run0 0 0 1 7 (-132167193810498) false).map Grid.toRows)
private def box27679_4_gram16_left : Option (Grid 12) := box27679_4_gram16_leftRows.map Grid.ofRows
private theorem box27679_4_gram16_left_eq : splitChild? row27679Orientation.signs box27679_4_gram16_run0 0 0 1 7 (-132167193810498) false = box27679_4_gram16_left := by decide +kernel

private def box27679_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram16_run0 0 0 1 7 (-132167193810498) true).map Grid.toRows)
private def box27679_4_gram16_right : Option (Grid 12) := box27679_4_gram16_rightRows.map Grid.ofRows
private theorem box27679_4_gram16_right_eq : splitChild? row27679Orientation.signs box27679_4_gram16_run0 0 0 1 7 (-132167193810498) true = box27679_4_gram16_right := by decide +kernel

private def box27679_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram16_left.bind (run row27679Orientation.signs 12 0x75a3a3212130a397a387a175a854a4715471327175417341))).map Grid.toRows)
private def box27679_4_gram17_run0 : Option (Grid 12) := box27679_4_gram17_run0Rows.map Grid.ofRows
private theorem box27679_4_gram17_run0_eq : (box27679_4_gram16_left.bind (run row27679Orientation.signs 12 0x75a3a3212130a397a387a175a854a4715471327175417341)) = box27679_4_gram17_run0 := by decide +kernel

private theorem box27679_4_gram17_run : box27679_4_gram16_left.bind (run row27679Orientation.signs 12 0x75a3a3212130a397a387a175a854a4715471327175417341) = box27679_4_gram17_run0 :=
  box27679_4_gram17_run0_eq

def box27679_4_gram17 : Tree 12 := .close 12 0x75a3a3212130a397a387a175a854a4715471327175417341
private theorem box27679_4_gram17_checked : box27679_4_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram17_run (by decide +kernel)

private def box27679_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram16_right.bind (run row27679Orientation.signs 13 0x73a5a37575a35341a3212130a397a387a1757563547132717341))).map Grid.toRows)
private def box27679_4_gram18_run0 : Option (Grid 12) := box27679_4_gram18_run0Rows.map Grid.ofRows
private theorem box27679_4_gram18_run0_eq : (box27679_4_gram16_right.bind (run row27679Orientation.signs 13 0x73a5a37575a35341a3212130a397a387a1757563547132717341)) = box27679_4_gram18_run0 := by decide +kernel

private theorem box27679_4_gram18_run : box27679_4_gram16_right.bind (run row27679Orientation.signs 13 0x73a5a37575a35341a3212130a397a387a1757563547132717341) = box27679_4_gram18_run0 :=
  box27679_4_gram18_run0_eq

def box27679_4_gram18 : Tree 12 := .close 13 0x73a5a37575a35341a3212130a397a387a1757563547132717341
private theorem box27679_4_gram18_checked : box27679_4_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram18_run (by decide +kernel)

def box27679_4_gram16 : Tree 12 := .split 20 0xa8212130321085a7a172a82121303210a17575635341213054719740327175417341704154314031 1 7 (-132167193810498) box27679_4_gram17 box27679_4_gram18
private theorem box27679_4_gram16_checked : box27679_4_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram16_run box27679_4_gram16_left_eq box27679_4_gram16_right_eq box27679_4_gram17_checked box27679_4_gram18_checked

private def box27679_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram15_right.bind (run row27679Orientation.signs 21 0x75bab543547175bab543547175bab543547175bab5435471a397b7939740b38490438043734170414031))).map Grid.toRows)
private def box27679_4_gram19_run0 : Option (Grid 12) := box27679_4_gram19_run0Rows.map Grid.ofRows
private theorem box27679_4_gram19_run0_eq : (box27679_4_gram15_right.bind (run row27679Orientation.signs 21 0x75bab543547175bab543547175bab543547175bab5435471a397b7939740b38490438043734170414031)) = box27679_4_gram19_run0 := by decide +kernel

private theorem box27679_4_gram19_run : box27679_4_gram15_right.bind (run row27679Orientation.signs 21 0x75bab543547175bab543547175bab543547175bab5435471a397b7939740b38490438043734170414031) = box27679_4_gram19_run0 :=
  box27679_4_gram19_run0_eq

private def box27679_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram19_run0 0 0 1 7 (-132167193810498) false).map Grid.toRows)
private def box27679_4_gram19_left : Option (Grid 12) := box27679_4_gram19_leftRows.map Grid.ofRows
private theorem box27679_4_gram19_left_eq : splitChild? row27679Orientation.signs box27679_4_gram19_run0 0 0 1 7 (-132167193810498) false = box27679_4_gram19_left := by decide +kernel

private def box27679_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram19_run0 0 0 1 7 (-132167193810498) true).map Grid.toRows)
private def box27679_4_gram19_right : Option (Grid 12) := box27679_4_gram19_rightRows.map Grid.ofRows
private theorem box27679_4_gram19_right_eq : splitChild? row27679Orientation.signs box27679_4_gram19_run0 0 0 1 7 (-132167193810498) true = box27679_4_gram19_right := by decide +kernel

private def box27679_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram19_left.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354b054a054b7939073a172a47154715371a051a8219740b5402130321075ba85a7a387a175b084b793b08390738073b543a172a072547132717341704150417531))).map Grid.toRows)
private def box27679_4_gram20_run0 : Option (Grid 12) := box27679_4_gram20_run0Rows.map Grid.ofRows
private theorem box27679_4_gram20_run0_eq : (box27679_4_gram19_left.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354b054a054b7939073a172a47154715371a051a8219740b5402130321075ba85a7a387a175b084b793b08390738073b543a172a072547132717341704150417531)) = box27679_4_gram20_run0 := by decide +kernel

private def box27679_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram20_run0.bind (run row27679Orientation.signs 20 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354))).map Grid.toRows)
private def box27679_4_gram20_run32 : Option (Grid 12) := box27679_4_gram20_run32Rows.map Grid.ofRows
private theorem box27679_4_gram20_run32_eq : (box27679_4_gram20_run0.bind (run row27679Orientation.signs 20 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354)) = box27679_4_gram20_run32 := by decide +kernel

private theorem box27679_4_gram20_run : box27679_4_gram19_left.bind (run row27679Orientation.signs 52 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354b054a054b7939073a172a47154715371a051a8219740b5402130321075ba85a7a387a175b084b793b08390738073b543a172a072547132717341704150417531) = box27679_4_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354b054a054b7939073a172a47154715371a051a8219740b5402130321075ba85a7a387a175b084b793b08390738073b543a172a072547132717341704150417531 box27679_4_gram20_run0_eq (box27679_4_gram20_run32_eq)

def box27679_4_gram20 : Tree 12 := .close 52 0xb097b7a5b0a4b584b054a054a0735073a4715471a4b0b490974075bab5a785a7b7a5a175a854a354b054a054b7939073a172a47154715371a051a8219740b5402130321075ba85a7a387a175b084b793b08390738073b543a172a072547132717341704150417531
private theorem box27679_4_gram20_checked : box27679_4_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram20_run (by decide +kernel)

private def box27679_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram19_right.bind (run row27679Orientation.signs 11 0x5471974075bab7939073b54354719740907373417041))).map Grid.toRows)
private def box27679_4_gram21_run0 : Option (Grid 12) := box27679_4_gram21_run0Rows.map Grid.ofRows
private theorem box27679_4_gram21_run0_eq : (box27679_4_gram19_right.bind (run row27679Orientation.signs 11 0x5471974075bab7939073b54354719740907373417041)) = box27679_4_gram21_run0 := by decide +kernel

private theorem box27679_4_gram21_run : box27679_4_gram19_right.bind (run row27679Orientation.signs 11 0x5471974075bab7939073b54354719740907373417041) = box27679_4_gram21_run0 :=
  box27679_4_gram21_run0_eq

private def box27679_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram21_run0 0 0 3 4 (155045962225361) false).map Grid.toRows)
private def box27679_4_gram21_left : Option (Grid 12) := box27679_4_gram21_leftRows.map Grid.ofRows
private theorem box27679_4_gram21_left_eq : splitChild? row27679Orientation.signs box27679_4_gram21_run0 0 0 3 4 (155045962225361) false = box27679_4_gram21_left := by decide +kernel

private def box27679_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram21_run0 0 0 3 4 (155045962225361) true).map Grid.toRows)
private def box27679_4_gram21_right : Option (Grid 12) := box27679_4_gram21_rightRows.map Grid.ofRows
private theorem box27679_4_gram21_right_eq : splitChild? row27679Orientation.signs box27679_4_gram21_run0 0 0 3 4 (155045962225361) true = box27679_4_gram21_right := by decide +kernel

private def box27679_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram21_left.bind (run row27679Orientation.signs 27 0x9783987398b1735175bab1a7b7a5a175b793b1939740b54075bab084b793b0838073b543914390438043754173417041504154314031))).map Grid.toRows)
private def box27679_4_gram22_run0 : Option (Grid 12) := box27679_4_gram22_run0Rows.map Grid.ofRows
private theorem box27679_4_gram22_run0_eq : (box27679_4_gram21_left.bind (run row27679Orientation.signs 27 0x9783987398b1735175bab1a7b7a5a175b793b1939740b54075bab084b793b0838073b543914390438043754173417041504154314031)) = box27679_4_gram22_run0 := by decide +kernel

private theorem box27679_4_gram22_run : box27679_4_gram21_left.bind (run row27679Orientation.signs 27 0x9783987398b1735175bab1a7b7a5a175b793b1939740b54075bab084b793b0838073b543914390438043754173417041504154314031) = box27679_4_gram22_run0 :=
  box27679_4_gram22_run0_eq

def box27679_4_gram22 : Tree 12 := .close 27 0x9783987398b1735175bab1a7b7a5a175b793b1939740b54075bab084b793b0838073b543914390438043754173417041504154314031
private theorem box27679_4_gram22_checked : box27679_4_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram22_run (by decide +kernel)

private def box27679_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram21_right.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a05150415431b490b54075bab5a7a175b084b054b793b54354715371b490b740974075baa387b384b084b793b0838073b54391439043804373417041504154314031))).map Grid.toRows)
private def box27679_4_gram23_run0 : Option (Grid 12) := box27679_4_gram23_run0Rows.map Grid.ofRows
private theorem box27679_4_gram23_run0_eq : (box27679_4_gram21_right.bind (run row27679Orientation.signs 32 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a05150415431b490b54075bab5a7a175b084b054b793b54354715371b490b740974075baa387b384b084b793b0838073b54391439043804373417041504154314031)) = box27679_4_gram23_run0 := by decide +kernel

private def box27679_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram23_run0.bind (run row27679Orientation.signs 30 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a051))).map Grid.toRows)
private def box27679_4_gram23_run32 : Option (Grid 12) := box27679_4_gram23_run32Rows.map Grid.ofRows
private theorem box27679_4_gram23_run32_eq : (box27679_4_gram23_run0.bind (run row27679Orientation.signs 30 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a051)) = box27679_4_gram23_run32 := by decide +kernel

private theorem box27679_4_gram23_run : box27679_4_gram21_right.bind (run row27679Orientation.signs 62 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a05150415431b490b54075bab5a7a175b084b054b793b54354715371b490b740974075baa387b384b084b793b0838073b54391439043804373417041504154314031) = box27679_4_gram23_run32 :=
  run_from_eq row27679Orientation.signs 32 30 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a05150415431b490b54075bab5a7a175b084b054b793b54354715371b490b740974075baa387b384b084b793b0838073b54391439043804373417041504154314031 box27679_4_gram23_run0_eq (box27679_4_gram23_run32_eq)

def box27679_4_gram23 : Tree 12 := .close 62 0xa0b9b097b7a5b584b084b054a054b793a971a471547170515041b49075bab5a785a7b3a7b7a5a375a175b084a854a354b0548571a47154715371a05150415431b490b54075bab5a7a175b084b054b793b54354715371b490b740974075baa387b384b084b793b0838073b54391439043804373417041504154314031
private theorem box27679_4_gram23_checked : box27679_4_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram23_run (by decide +kernel)

def box27679_4_gram21 : Tree 12 := .split 11 0x5471974075bab7939073b54354719740907373417041 3 4 (155045962225361) box27679_4_gram22 box27679_4_gram23
private theorem box27679_4_gram21_checked : box27679_4_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram21_run box27679_4_gram21_left_eq box27679_4_gram21_right_eq box27679_4_gram22_checked box27679_4_gram23_checked

def box27679_4_gram19 : Tree 12 := .split 21 0x75bab543547175bab543547175bab543547175bab5435471a397b7939740b38490438043734170414031 1 7 (-132167193810498) box27679_4_gram20 box27679_4_gram21
private theorem box27679_4_gram19_checked : box27679_4_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram19_run box27679_4_gram19_left_eq box27679_4_gram19_right_eq box27679_4_gram20_checked box27679_4_gram21_checked

def box27679_4_gram15 : Tree 12 := .split 3 0x213032717531 3 4 (144928142135798) box27679_4_gram16 box27679_4_gram19
theorem box27679_4_gram15_checked : box27679_4_gram15.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram15_run box27679_4_gram15_left_eq box27679_4_gram15_right_eq box27679_4_gram16_checked box27679_4_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
