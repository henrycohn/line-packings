module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box13.Bounds

/-! # Gram checks for row 27696 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram15_left.bind (run row27696Orientation.signs 3 0xa653a8b7a6b7))).map Grid.toRows)
private def box27696_13_gram16_run0 : Option (Grid 12) := box27696_13_gram16_run0Rows.map Grid.ofRows
private theorem box27696_13_gram16_run0_eq : (box27696_13_gram15_left.bind (run row27696Orientation.signs 3 0xa653a8b7a6b7)) = box27696_13_gram16_run0 := by decide +kernel

private theorem box27696_13_gram16_run : box27696_13_gram15_left.bind (run row27696Orientation.signs 3 0xa653a8b7a6b7) = box27696_13_gram16_run0 :=
  box27696_13_gram16_run0_eq

private def box27696_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram16_run0 0 0 6 7 (45539705961010) false).map Grid.toRows)
private def box27696_13_gram16_left : Option (Grid 12) := box27696_13_gram16_leftRows.map Grid.ofRows
private theorem box27696_13_gram16_left_eq : splitChild? row27696Orientation.signs box27696_13_gram16_run0 0 0 6 7 (45539705961010) false = box27696_13_gram16_left := by decide +kernel

private def box27696_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram16_run0 0 0 6 7 (45539705961010) true).map Grid.toRows)
private def box27696_13_gram16_right : Option (Grid 12) := box27696_13_gram16_rightRows.map Grid.ofRows
private theorem box27696_13_gram16_right_eq : splitChild? row27696Orientation.signs box27696_13_gram16_run0 0 0 6 7 (45539705961010) true = box27696_13_gram16_right := by decide +kernel

private def box27696_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram16_left.bind (run row27696Orientation.signs 32 0x75ba63b973b8b576b376756363b973b8b376826163b973b8b3762176618585ba63b9b576b37675ba63b97386b576b3769276a365756363b973b8a6b786b7a68797b6b376))).map Grid.toRows)
private def box27696_13_gram17_run0 : Option (Grid 12) := box27696_13_gram17_run0Rows.map Grid.ofRows
private theorem box27696_13_gram17_run0_eq : (box27696_13_gram16_left.bind (run row27696Orientation.signs 32 0x75ba63b973b8b576b376756363b973b8b376826163b973b8b3762176618585ba63b9b576b37675ba63b97386b576b3769276a365756363b973b8a6b786b7a68797b6b376)) = box27696_13_gram17_run0 := by decide +kernel

private def box27696_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram17_run0.bind (run row27696Orientation.signs 2 0x75ba63b9))).map Grid.toRows)
private def box27696_13_gram17_run32 : Option (Grid 12) := box27696_13_gram17_run32Rows.map Grid.ofRows
private theorem box27696_13_gram17_run32_eq : (box27696_13_gram17_run0.bind (run row27696Orientation.signs 2 0x75ba63b9)) = box27696_13_gram17_run32 := by decide +kernel

private theorem box27696_13_gram17_run : box27696_13_gram16_left.bind (run row27696Orientation.signs 34 0x75ba63b973b8b576b376756363b973b8b376826163b973b8b3762176618585ba63b9b576b37675ba63b97386b576b3769276a365756363b973b8a6b786b7a68797b6b376) = box27696_13_gram17_run32 :=
  run_from_eq row27696Orientation.signs 32 2 0x75ba63b973b8b576b376756363b973b8b376826163b973b8b3762176618585ba63b9b576b37675ba63b97386b576b3769276a365756363b973b8a6b786b7a68797b6b376 box27696_13_gram17_run0_eq (box27696_13_gram17_run32_eq)

private def box27696_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram17_run32 0 0 7 11 (-98990800554032) false).map Grid.toRows)
private def box27696_13_gram17_left : Option (Grid 12) := box27696_13_gram17_leftRows.map Grid.ofRows
private theorem box27696_13_gram17_left_eq : splitChild? row27696Orientation.signs box27696_13_gram17_run32 0 0 7 11 (-98990800554032) false = box27696_13_gram17_left := by decide +kernel

private def box27696_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram17_run32 0 0 7 11 (-98990800554032) true).map Grid.toRows)
private def box27696_13_gram17_right : Option (Grid 12) := box27696_13_gram17_rightRows.map Grid.ofRows
private theorem box27696_13_gram17_right_eq : splitChild? row27696Orientation.signs box27696_13_gram17_run32 0 0 7 11 (-98990800554032) true = box27696_13_gram17_right := by decide +kernel

private def box27696_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram17_left.bind (run row27696Orientation.signs 32 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287a9b695b6b5a69186b5765376827663a56185a865a36575a3856375639853a65385ba63b953a9a3b873b8b3a8a8b7a6b786b782b7b5a795b6b296b57692a37563))).map Grid.toRows)
private def box27696_13_gram18_run0 : Option (Grid 12) := box27696_13_gram18_run0Rows.map Grid.ofRows
private theorem box27696_13_gram18_run0_eq : (box27696_13_gram17_left.bind (run row27696Orientation.signs 32 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287a9b695b6b5a69186b5765376827663a56185a865a36575a3856375639853a65385ba63b953a9a3b873b8b3a8a8b7a6b786b782b7b5a795b6b296b57692a37563)) = box27696_13_gram18_run0 := by decide +kernel

private def box27696_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram18_run0.bind (run row27696Orientation.signs 27 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287))).map Grid.toRows)
private def box27696_13_gram18_run32 : Option (Grid 12) := box27696_13_gram18_run32Rows.map Grid.ofRows
private theorem box27696_13_gram18_run32_eq : (box27696_13_gram18_run0.bind (run row27696Orientation.signs 27 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287)) = box27696_13_gram18_run32 := by decide +kernel

private theorem box27696_13_gram18_run : box27696_13_gram17_left.bind (run row27696Orientation.signs 59 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287a9b695b6b5a69186b5765376827663a56185a865a36575a3856375639853a65385ba63b953a9a3b873b8b3a8a8b7a6b786b782b7b5a795b6b296b57692a37563) = box27696_13_gram18_run32 :=
  run_from_eq row27696Orientation.signs 32 27 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287a9b695b6b5a69186b5765376827663a56185a865a36575a3856375639853a65385ba63b953a9a3b873b8b3a8a8b7a6b786b782b7b5a795b6b296b57692a37563 box27696_13_gram18_run0_eq (box27696_13_gram18_run32_eq)

def box27696_13_gram18 : Tree 12 := .close 59 0x21969276217661a597857185a1757194917497a392a3a193a6738563756371639853a653915376ba85ba75baa3b873b8b3a8b5a7a287a9b695b6b5a69186b5765376827663a56185a865a36575a3856375639853a65385ba63b953a9a3b873b8b3a8a8b7a6b786b782b7b5a795b6b296b57692a37563
private theorem box27696_13_gram18_checked : box27696_13_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram18_run (by decide +kernel)

private def box27696_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram17_right.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba84a795b654867186b57681766185719475a3b57391738563756385ba73b8a4b7b5a6a4867186b5768476b376537663a56185a36575a3a65385baa3b873b8a8b7a6b786b7649797b6b376))).map Grid.toRows)
private def box27696_13_gram19_run0 : Option (Grid 12) := box27696_13_gram19_run0Rows.map Grid.ofRows
private theorem box27696_13_gram19_run0_eq : (box27696_13_gram17_right.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba84a795b654867186b57681766185719475a3b57391738563756385ba73b8a4b7b5a6a4867186b5768476b376537663a56185a36575a3a65385baa3b873b8a8b7a6b786b7649797b6b376)) = box27696_13_gram19_run0 := by decide +kernel

private def box27696_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram19_run0.bind (run row27696Orientation.signs 11 0x7195759491749754548185ba84a795b654867186b576))).map Grid.toRows)
private def box27696_13_gram19_run32 : Option (Grid 12) := box27696_13_gram19_run32Rows.map Grid.ofRows
private theorem box27696_13_gram19_run32_eq : (box27696_13_gram19_run0.bind (run row27696Orientation.signs 11 0x7195759491749754548185ba84a795b654867186b576)) = box27696_13_gram19_run32 := by decide +kernel

private theorem box27696_13_gram19_run : box27696_13_gram17_right.bind (run row27696Orientation.signs 43 0x7195759491749754548185ba84a795b654867186b57681766185719475a3b57391738563756385ba73b8a4b7b5a6a4867186b5768476b376537663a56185a36575a3a65385baa3b873b8a8b7a6b786b7649797b6b376) = box27696_13_gram19_run32 :=
  run_from_eq row27696Orientation.signs 32 11 0x7195759491749754548185ba84a795b654867186b57681766185719475a3b57391738563756385ba73b8a4b7b5a6a4867186b5768476b376537663a56185a36575a3a65385baa3b873b8a8b7a6b786b7649797b6b376 box27696_13_gram19_run0_eq (box27696_13_gram19_run32_eq)

def box27696_13_gram19 : Tree 12 := .close 43 0x7195759491749754548185ba84a795b654867186b57681766185719475a3b57391738563756385ba73b8a4b7b5a6a4867186b5768476b376537663a56185a36575a3a65385baa3b873b8a8b7a6b786b7649797b6b376
private theorem box27696_13_gram19_checked : box27696_13_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram19_run (by decide +kernel)

def box27696_13_gram17 : Tree 12 := .split 34 0x75ba63b973b8b576b376756363b973b8b376826163b973b8b3762176618585ba63b9b576b37675ba63b97386b576b3769276a365756363b973b8a6b786b7a68797b6b376 7 11 (-98990800554032) box27696_13_gram18 box27696_13_gram19
private theorem box27696_13_gram17_checked : box27696_13_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram17_run box27696_13_gram17_left_eq box27696_13_gram17_right_eq box27696_13_gram18_checked box27696_13_gram19_checked

private def box27696_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram16_right.bind (run row27696Orientation.signs 2 0x75bab576))).map Grid.toRows)
private def box27696_13_gram20_run0 : Option (Grid 12) := box27696_13_gram20_run0Rows.map Grid.ofRows
private theorem box27696_13_gram20_run0_eq : (box27696_13_gram16_right.bind (run row27696Orientation.signs 2 0x75bab576)) = box27696_13_gram20_run0 := by decide +kernel

private theorem box27696_13_gram20_run : box27696_13_gram16_right.bind (run row27696Orientation.signs 2 0x75bab576) = box27696_13_gram20_run0 :=
  box27696_13_gram20_run0_eq

private def box27696_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram20_run0 0 0 7 11 (-98990800554032) false).map Grid.toRows)
private def box27696_13_gram20_left : Option (Grid 12) := box27696_13_gram20_leftRows.map Grid.ofRows
private theorem box27696_13_gram20_left_eq : splitChild? row27696Orientation.signs box27696_13_gram20_run0 0 0 7 11 (-98990800554032) false = box27696_13_gram20_left := by decide +kernel

private def box27696_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram20_run0 0 0 7 11 (-98990800554032) true).map Grid.toRows)
private def box27696_13_gram20_right : Option (Grid 12) := box27696_13_gram20_rightRows.map Grid.ofRows
private theorem box27696_13_gram20_right_eq : splitChild? row27696Orientation.signs box27696_13_gram20_run0 0 0 7 11 (-98990800554032) true = box27696_13_gram20_right := by decide +kernel

private def box27696_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram20_left.bind (run row27696Orientation.signs 32 0x91a5638585ba84a7a4b7b576a49075baa098b576a095a0656083856375639853a0615061603163b973b8b3a8a9b695b6a186b5766185a3658073a65385ba75baa3b873b8a8b7a6b786b7b576))).map Grid.toRows)
private def box27696_13_gram21_run0 : Option (Grid 12) := box27696_13_gram21_run0Rows.map Grid.ofRows
private theorem box27696_13_gram21_run0_eq : (box27696_13_gram20_left.bind (run row27696Orientation.signs 32 0x91a5638585ba84a7a4b7b576a49075baa098b576a095a0656083856375639853a0615061603163b973b8b3a8a9b695b6a186b5766185a3658073a65385ba75baa3b873b8a8b7a6b786b7b576)) = box27696_13_gram21_run0 := by decide +kernel

private def box27696_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram21_run0.bind (run row27696Orientation.signs 6 0x91a5638585ba84a7a4b7b576))).map Grid.toRows)
private def box27696_13_gram21_run32 : Option (Grid 12) := box27696_13_gram21_run32Rows.map Grid.ofRows
private theorem box27696_13_gram21_run32_eq : (box27696_13_gram21_run0.bind (run row27696Orientation.signs 6 0x91a5638585ba84a7a4b7b576)) = box27696_13_gram21_run32 := by decide +kernel

private theorem box27696_13_gram21_run : box27696_13_gram20_left.bind (run row27696Orientation.signs 38 0x91a5638585ba84a7a4b7b576a49075baa098b576a095a0656083856375639853a0615061603163b973b8b3a8a9b695b6a186b5766185a3658073a65385ba75baa3b873b8a8b7a6b786b7b576) = box27696_13_gram21_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x91a5638585ba84a7a4b7b576a49075baa098b576a095a0656083856375639853a0615061603163b973b8b3a8a9b695b6a186b5766185a3658073a65385ba75baa3b873b8a8b7a6b786b7b576 box27696_13_gram21_run0_eq (box27696_13_gram21_run32_eq)

private def box27696_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram21_run32 0 0 6 7 (53920377812160) false).map Grid.toRows)
private def box27696_13_gram21_left : Option (Grid 12) := box27696_13_gram21_leftRows.map Grid.ofRows
private theorem box27696_13_gram21_left_eq : splitChild? row27696Orientation.signs box27696_13_gram21_run32 0 0 6 7 (53920377812160) false = box27696_13_gram21_left := by decide +kernel

private def box27696_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram21_run32 0 0 6 7 (53920377812160) true).map Grid.toRows)
private def box27696_13_gram21_right : Option (Grid 12) := box27696_13_gram21_rightRows.map Grid.ofRows
private theorem box27696_13_gram21_right_eq : splitChild? row27696Orientation.signs box27696_13_gram21_run32 0 0 6 7 (53920377812160) true = box27696_13_gram21_right := by decide +kernel

private def box27696_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram21_left.bind (run row27696Orientation.signs 32 0x71959184716497547563816398539153548185ba75ba549884a7a4976497b587a9b69586738653867186b57664856385618575639853548185ba75baa6b786b797b695b67386b576537685637563))).map Grid.toRows)
private def box27696_13_gram22_run0 : Option (Grid 12) := box27696_13_gram22_run0Rows.map Grid.ofRows
private theorem box27696_13_gram22_run0_eq : (box27696_13_gram21_left.bind (run row27696Orientation.signs 32 0x71959184716497547563816398539153548185ba75ba549884a7a4976497b587a9b69586738653867186b57664856385618575639853548185ba75baa6b786b797b695b67386b576537685637563)) = box27696_13_gram22_run0 := by decide +kernel

private def box27696_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram22_run0.bind (run row27696Orientation.signs 7 0x7195918471649754756381639853))).map Grid.toRows)
private def box27696_13_gram22_run32 : Option (Grid 12) := box27696_13_gram22_run32Rows.map Grid.ofRows
private theorem box27696_13_gram22_run32_eq : (box27696_13_gram22_run0.bind (run row27696Orientation.signs 7 0x7195918471649754756381639853)) = box27696_13_gram22_run32 := by decide +kernel

private theorem box27696_13_gram22_run : box27696_13_gram21_left.bind (run row27696Orientation.signs 39 0x71959184716497547563816398539153548185ba75ba549884a7a4976497b587a9b69586738653867186b57664856385618575639853548185ba75baa6b786b797b695b67386b576537685637563) = box27696_13_gram22_run32 :=
  run_from_eq row27696Orientation.signs 32 7 0x71959184716497547563816398539153548185ba75ba549884a7a4976497b587a9b69586738653867186b57664856385618575639853548185ba75baa6b786b797b695b67386b576537685637563 box27696_13_gram22_run0_eq (box27696_13_gram22_run32_eq)

def box27696_13_gram22 : Tree 12 := .close 39 0x71959184716497547563816398539153548185ba75ba549884a7a4976497b587a9b69586738653867186b57664856385618575639853548185ba75baa6b786b797b695b67386b576537685637563
private theorem box27696_13_gram22_checked : box27696_13_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram22_run (by decide +kernel)

private def box27696_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram21_right.bind (run row27696Orientation.signs 32 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b576917663856185719491848193856375638163985385baa9b695b67386538671869876b576917663856185719491847563985385ba75baa6b786b797b695b673867186b57691a56385a19385637563))).map Grid.toRows)
private def box27696_13_gram23_run0 : Option (Grid 12) := box27696_13_gram23_run0Rows.map Grid.ofRows
private theorem box27696_13_gram23_run0_eq : (box27696_13_gram21_right.bind (run row27696Orientation.signs 32 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b576917663856185719491848193856375638163985385baa9b695b67386538671869876b576917663856185719491847563985385ba75baa6b786b797b695b673867186b57691a56385a19385637563)) = box27696_13_gram23_run0 := by decide +kernel

private def box27696_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram23_run0.bind (run row27696Orientation.signs 32 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b5769176638561857194918481938563))).map Grid.toRows)
private def box27696_13_gram23_run32 : Option (Grid 12) := box27696_13_gram23_run32Rows.map Grid.ofRows
private theorem box27696_13_gram23_run32_eq : (box27696_13_gram23_run0.bind (run row27696Orientation.signs 32 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b5769176638561857194918481938563)) = box27696_13_gram23_run32 := by decide +kernel

private def box27696_13_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram23_run32.bind (run row27696Orientation.signs 12 0x719591849754756381639853548175ba85a973b8549884a7))).map Grid.toRows)
private def box27696_13_gram23_run64 : Option (Grid 12) := box27696_13_gram23_run64Rows.map Grid.ofRows
private theorem box27696_13_gram23_run64_eq : (box27696_13_gram23_run32.bind (run row27696Orientation.signs 12 0x719591849754756381639853548175ba85a973b8549884a7)) = box27696_13_gram23_run64 := by decide +kernel

private theorem box27696_13_gram23_run : box27696_13_gram21_right.bind (run row27696Orientation.signs 76 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b576917663856185719491848193856375638163985385baa9b695b67386538671869876b576917663856185719491847563985385ba75baa6b786b797b695b673867186b57691a56385a19385637563) = box27696_13_gram23_run64 :=
  run_from_eq row27696Orientation.signs 32 44 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b576917663856185719491848193856375638163985385baa9b695b67386538671869876b576917663856185719491847563985385ba75baa6b786b797b695b673867186b57691a56385a19385637563 box27696_13_gram23_run0_eq (run_from_eq row27696Orientation.signs 32 12 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b5769176638561857194918481938563 box27696_13_gram23_run32_eq (box27696_13_gram23_run64_eq))

def box27696_13_gram23 : Tree 12 := .close 76 0x719591849754756381639853548175ba85a973b8549884a7a497b587b3969586538671868176a895978563856185719481938563756381639853975375ba85a973b8b39695865386b576917663856185719491848193856375638163985385baa9b695b67386538671869876b576917663856185719491847563985385ba75baa6b786b797b695b673867186b57691a56385a19385637563
private theorem box27696_13_gram23_checked : box27696_13_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram23_run (by decide +kernel)

def box27696_13_gram21 : Tree 12 := .split 38 0x91a5638585ba84a7a4b7b576a49075baa098b576a095a0656083856375639853a0615061603163b973b8b3a8a9b695b6a186b5766185a3658073a65385ba75baa3b873b8a8b7a6b786b7b576 6 7 (53920377812160) box27696_13_gram22 box27696_13_gram23
private theorem box27696_13_gram21_checked : box27696_13_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram21_run box27696_13_gram21_left_eq box27696_13_gram21_right_eq box27696_13_gram22_checked box27696_13_gram23_checked

private def box27696_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram20_right.bind (run row27696Orientation.signs 23 0x85ba63b97386b576b37675a39173756363b973867186b3766185a36585baa3b873b8a8b7a6b786b797b6b576b376))).map Grid.toRows)
private def box27696_13_gram24_run0 : Option (Grid 12) := box27696_13_gram24_run0Rows.map Grid.ofRows
private theorem box27696_13_gram24_run0_eq : (box27696_13_gram20_right.bind (run row27696Orientation.signs 23 0x85ba63b97386b576b37675a39173756363b973867186b3766185a36585baa3b873b8a8b7a6b786b797b6b576b376)) = box27696_13_gram24_run0 := by decide +kernel

private theorem box27696_13_gram24_run : box27696_13_gram20_right.bind (run row27696Orientation.signs 23 0x85ba63b97386b576b37675a39173756363b973867186b3766185a36585baa3b873b8a8b7a6b786b797b6b576b376) = box27696_13_gram24_run0 :=
  box27696_13_gram24_run0_eq

private def box27696_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram24_run0 0 0 6 7 (53920377812160) false).map Grid.toRows)
private def box27696_13_gram24_left : Option (Grid 12) := box27696_13_gram24_leftRows.map Grid.ofRows
private theorem box27696_13_gram24_left_eq : splitChild? row27696Orientation.signs box27696_13_gram24_run0 0 0 6 7 (53920377812160) false = box27696_13_gram24_left := by decide +kernel

private def box27696_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_13_gram24_run0 0 0 6 7 (53920377812160) true).map Grid.toRows)
private def box27696_13_gram24_right : Option (Grid 12) := box27696_13_gram24_rightRows.map Grid.ofRows
private theorem box27696_13_gram24_right_eq : splitChild? row27696Orientation.signs box27696_13_gram24_run0 0 0 6 7 (53920377812160) true = box27696_13_gram24_right := by decide +kernel

private def box27696_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram24_left.bind (run row27696Orientation.signs 20 0x7196917661a571949174a193a9b6718691766185a36571949174917385baa6b786b797b67186b576))).map Grid.toRows)
private def box27696_13_gram25_run0 : Option (Grid 12) := box27696_13_gram25_run0Rows.map Grid.ofRows
private theorem box27696_13_gram25_run0_eq : (box27696_13_gram24_left.bind (run row27696Orientation.signs 20 0x7196917661a571949174a193a9b6718691766185a36571949174917385baa6b786b797b67186b576)) = box27696_13_gram25_run0 := by decide +kernel

private theorem box27696_13_gram25_run : box27696_13_gram24_left.bind (run row27696Orientation.signs 20 0x7196917661a571949174a193a9b6718691766185a36571949174917385baa6b786b797b67186b576) = box27696_13_gram25_run0 :=
  box27696_13_gram25_run0_eq

def box27696_13_gram25 : Tree 12 := .close 20 0x7196917661a571949174a193a9b6718691766185a36571949174917385baa6b786b797b67186b576
private theorem box27696_13_gram25_checked : box27696_13_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27696_13_gram25_run (by decide +kernel)

private def box27696_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram24_right.bind (run row27696Orientation.signs 32 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b5769176618571948563756385ba75ba63b9a9b673867186b576b37691766185a3657194756385ba75ba63b9a6b786b797b673867186b576b376917661857194917475a385637563))).map Grid.toRows)
private def box27696_13_gram26_run0 : Option (Grid 12) := box27696_13_gram26_run0Rows.map Grid.ofRows
private theorem box27696_13_gram26_run0_eq : (box27696_13_gram24_right.bind (run row27696Orientation.signs 32 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b5769176618571948563756385ba75ba63b9a9b673867186b576b37691766185a3657194756385ba75ba63b9a6b786b797b673867186b576b376917661857194917475a385637563)) = box27696_13_gram26_run0 := by decide +kernel

private def box27696_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram26_run0.bind (run row27696Orientation.signs 32 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b576917661857194))).map Grid.toRows)
private def box27696_13_gram26_run32 : Option (Grid 12) := box27696_13_gram26_run32Rows.map Grid.ofRows
private theorem box27696_13_gram26_run32_eq : (box27696_13_gram26_run0.bind (run row27696Orientation.signs 32 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b576917661857194)) = box27696_13_gram26_run32 := by decide +kernel

private def box27696_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_13_gram26_run32.bind (run row27696Orientation.signs 24 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b187))).map Grid.toRows)
private def box27696_13_gram26_run64 : Option (Grid 12) := box27696_13_gram26_run64Rows.map Grid.ofRows
private theorem box27696_13_gram26_run64_eq : (box27696_13_gram26_run32.bind (run row27696Orientation.signs 24 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b187)) = box27696_13_gram26_run64 := by decide +kernel

private theorem box27696_13_gram26_run : box27696_13_gram24_right.bind (run row27696Orientation.signs 88 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b5769176618571948563756385ba75ba63b9a9b673867186b576b37691766185a3657194756385ba75ba63b9a6b786b797b673867186b576b376917661857194917475a385637563) = box27696_13_gram26_run64 :=
  run_from_eq row27696Orientation.signs 32 56 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b5769176618571948563756385ba75ba63b9a9b673867186b576b37691766185a3657194756385ba75ba63b9a6b786b797b673867186b576b376917661857194917475a385637563 box27696_13_gram26_run0_eq (run_from_eq row27696Orientation.signs 32 24 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b576917661857194 box27696_13_gram26_run32_eq (box27696_13_gram26_run64_eq))

def box27696_13_gram26 : Tree 12 := .close 88 0xb69161b991b6b196b17661a57194917461737361a1b871b8b18773867186b1769176817661a5719461736371a1b8b1877186b1769176817661a57194a1b87186b1769176817661a57194b193a1937186917661a571949174a1937386718691766185719485ba7186b5769176618571948563756385ba75ba63b9a9b673867186b576b37691766185a3657194756385ba75ba63b9a6b786b797b673867186b576b376917661857194917475a385637563
private theorem box27696_13_gram26_checked : box27696_13_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27696_13_gram26_run (by decide +kernel)

def box27696_13_gram24 : Tree 12 := .split 23 0x85ba63b97386b576b37675a39173756363b973867186b3766185a36585baa3b873b8a8b7a6b786b797b6b576b376 6 7 (53920377812160) box27696_13_gram25 box27696_13_gram26
private theorem box27696_13_gram24_checked : box27696_13_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram24_run box27696_13_gram24_left_eq box27696_13_gram24_right_eq box27696_13_gram25_checked box27696_13_gram26_checked

def box27696_13_gram20 : Tree 12 := .split 2 0x75bab576 7 11 (-98990800554032) box27696_13_gram21 box27696_13_gram24
private theorem box27696_13_gram20_checked : box27696_13_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27696_13_gram20_run box27696_13_gram20_left_eq box27696_13_gram20_right_eq box27696_13_gram21_checked box27696_13_gram24_checked

def box27696_13_gram16 : Tree 12 := .split 3 0xa653a8b7a6b7 6 7 (45539705961010) box27696_13_gram17 box27696_13_gram20
theorem box27696_13_gram16_checked : box27696_13_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box27696_13_gram16_run box27696_13_gram16_left_eq box27696_13_gram16_right_eq box27696_13_gram17_checked box27696_13_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
