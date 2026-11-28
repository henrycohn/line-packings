module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box09.Bounds

/-! # Gram checks for row 27696 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram2_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
private def box27696_9_gram3_run0 : Option (Grid 12) := box27696_9_gram3_run0Rows.map Grid.ofRows
private theorem box27696_9_gram3_run0_eq : (box27696_9_gram2_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_9_gram3_run0 := by decide +kernel

private theorem box27696_9_gram3_run : box27696_9_gram2_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_9_gram3_run0 :=
  box27696_9_gram3_run0_eq

private def box27696_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram3_run0 0 0 7 11 (-67976630207033) false).map Grid.toRows)
private def box27696_9_gram3_left : Option (Grid 12) := box27696_9_gram3_leftRows.map Grid.ofRows
private theorem box27696_9_gram3_left_eq : splitChild? row27696Orientation.signs box27696_9_gram3_run0 0 0 7 11 (-67976630207033) false = box27696_9_gram3_left := by decide +kernel

private def box27696_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram3_run0 0 0 7 11 (-67976630207033) true).map Grid.toRows)
private def box27696_9_gram3_right : Option (Grid 12) := box27696_9_gram3_rightRows.map Grid.ofRows
private theorem box27696_9_gram3_right_eq : splitChild? row27696Orientation.signs box27696_9_gram3_run0 0 0 7 11 (-67976630207033) true = box27696_9_gram3_right := by decide +kernel

private def box27696_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram3_left.bind (run row27696Orientation.signs 2 0xa8b7b397))).map Grid.toRows)
private def box27696_9_gram4_run0 : Option (Grid 12) := box27696_9_gram4_run0Rows.map Grid.ofRows
private theorem box27696_9_gram4_run0_eq : (box27696_9_gram3_left.bind (run row27696Orientation.signs 2 0xa8b7b397)) = box27696_9_gram4_run0 := by decide +kernel

private theorem box27696_9_gram4_run : box27696_9_gram3_left.bind (run row27696Orientation.signs 2 0xa8b7b397) = box27696_9_gram4_run0 :=
  box27696_9_gram4_run0_eq

private def box27696_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram4_run0 0 0 6 7 (61277304184870) false).map Grid.toRows)
private def box27696_9_gram4_left : Option (Grid 12) := box27696_9_gram4_leftRows.map Grid.ofRows
private theorem box27696_9_gram4_left_eq : splitChild? row27696Orientation.signs box27696_9_gram4_run0 0 0 6 7 (61277304184870) false = box27696_9_gram4_left := by decide +kernel

private def box27696_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram4_run0 0 0 6 7 (61277304184870) true).map Grid.toRows)
private def box27696_9_gram4_right : Option (Grid 12) := box27696_9_gram4_rightRows.map Grid.ofRows
private theorem box27696_9_gram4_right_eq : splitChild? row27696Orientation.signs box27696_9_gram4_run0 0 0 6 7 (61277304184870) true = box27696_9_gram4_right := by decide +kernel

private def box27696_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram4_left.bind (run row27696Orientation.signs 8 0xa673a395a365b593a3b8a6877386b376))).map Grid.toRows)
private def box27696_9_gram5_run0 : Option (Grid 12) := box27696_9_gram5_run0Rows.map Grid.ofRows
private theorem box27696_9_gram5_run0_eq : (box27696_9_gram4_left.bind (run row27696Orientation.signs 8 0xa673a395a365b593a3b8a6877386b376)) = box27696_9_gram5_run0 := by decide +kernel

private theorem box27696_9_gram5_run : box27696_9_gram4_left.bind (run row27696Orientation.signs 8 0xa673a395a365b593a3b8a6877386b376) = box27696_9_gram5_run0 :=
  box27696_9_gram5_run0_eq

private def box27696_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram5_run0 0 0 7 11 (-89762085878425) false).map Grid.toRows)
private def box27696_9_gram5_left : Option (Grid 12) := box27696_9_gram5_leftRows.map Grid.ofRows
private theorem box27696_9_gram5_left_eq : splitChild? row27696Orientation.signs box27696_9_gram5_run0 0 0 7 11 (-89762085878425) false = box27696_9_gram5_left := by decide +kernel

private def box27696_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram5_run0 0 0 7 11 (-89762085878425) true).map Grid.toRows)
private def box27696_9_gram5_right : Option (Grid 12) := box27696_9_gram5_rightRows.map Grid.ofRows
private theorem box27696_9_gram5_right_eq : splitChild? row27696Orientation.signs box27696_9_gram5_run0 0 0 7 11 (-89762085878425) true = box27696_9_gram5_right := by decide +kernel

private def box27696_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram5_left.bind (run row27696Orientation.signs 32 0x63b9b38763757365756375ba73b8b587b39663758563865385ba75ba73b8b3a7b587b5766375756385ba75ba73b8b5a7b3a7b587756375ba73b8b3a7b587a3657563a65385ba75baa3b873b8a8b7a6b7b376))).map Grid.toRows)
private def box27696_9_gram6_run0 : Option (Grid 12) := box27696_9_gram6_run0Rows.map Grid.ofRows
private theorem box27696_9_gram6_run0_eq : (box27696_9_gram5_left.bind (run row27696Orientation.signs 32 0x63b9b38763757365756375ba73b8b587b39663758563865385ba75ba73b8b3a7b587b5766375756385ba75ba73b8b5a7b3a7b587756375ba73b8b3a7b587a3657563a65385ba75baa3b873b8a8b7a6b7b376)) = box27696_9_gram6_run0 := by decide +kernel

private def box27696_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram6_run0.bind (run row27696Orientation.signs 9 0x63b9b38763757365756375ba73b8b587b396))).map Grid.toRows)
private def box27696_9_gram6_run32 : Option (Grid 12) := box27696_9_gram6_run32Rows.map Grid.ofRows
private theorem box27696_9_gram6_run32_eq : (box27696_9_gram6_run0.bind (run row27696Orientation.signs 9 0x63b9b38763757365756375ba73b8b587b396)) = box27696_9_gram6_run32 := by decide +kernel

private theorem box27696_9_gram6_run : box27696_9_gram5_left.bind (run row27696Orientation.signs 41 0x63b9b38763757365756375ba73b8b587b39663758563865385ba75ba73b8b3a7b587b5766375756385ba75ba73b8b5a7b3a7b587756375ba73b8b3a7b587a3657563a65385ba75baa3b873b8a8b7a6b7b376) = box27696_9_gram6_run32 :=
  run_from_eq row27696Orientation.signs 32 9 0x63b9b38763757365756375ba73b8b587b39663758563865385ba75ba73b8b3a7b587b5766375756385ba75ba73b8b5a7b3a7b587756375ba73b8b3a7b587a3657563a65385ba75baa3b873b8a8b7a6b7b376 box27696_9_gram6_run0_eq (box27696_9_gram6_run32_eq)

def box27696_9_gram6 : Tree 12 := .close 41 0x63b9b38763757365756375ba73b8b587b39663758563865385ba75ba73b8b3a7b587b5766375756385ba75ba73b8b5a7b3a7b587756375ba73b8b3a7b587a3657563a65385ba75baa3b873b8a8b7a6b7b376
private theorem box27696_9_gram6_checked : box27696_9_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram6_run (by decide +kernel)

private def box27696_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram5_right.bind (run row27696Orientation.signs 32 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b65386b376b5935083805185ba63b995b6b57697a375a3b5935083a073807385ba73b8a9b695b6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376))).map Grid.toRows)
private def box27696_9_gram7_run0 : Option (Grid 12) := box27696_9_gram7_run0Rows.map Grid.ofRows
private theorem box27696_9_gram7_run0_eq : (box27696_9_gram5_right.bind (run row27696Orientation.signs 32 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b65386b376b5935083805185ba63b995b6b57697a375a3b5935083a073807385ba73b8a9b695b6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376)) = box27696_9_gram7_run0 := by decide +kernel

private def box27696_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram7_run0.bind (run row27696Orientation.signs 32 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b6))).map Grid.toRows)
private def box27696_9_gram7_run32 : Option (Grid 12) := box27696_9_gram7_run32Rows.map Grid.ofRows
private theorem box27696_9_gram7_run32_eq : (box27696_9_gram7_run0.bind (run row27696Orientation.signs 32 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b6)) = box27696_9_gram7_run32 := by decide +kernel

private def box27696_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram7_run32.bind (run row27696Orientation.signs 16 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b593))).map Grid.toRows)
private def box27696_9_gram7_run64 : Option (Grid 12) := box27696_9_gram7_run64Rows.map Grid.ofRows
private theorem box27696_9_gram7_run64_eq : (box27696_9_gram7_run32.bind (run row27696Orientation.signs 16 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b593)) = box27696_9_gram7_run64 := by decide +kernel

private theorem box27696_9_gram7_run : box27696_9_gram5_right.bind (run row27696Orientation.signs 80 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b65386b376b5935083805185ba63b995b6b57697a375a3b5935083a073807385ba73b8a9b695b6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376) = box27696_9_gram7_run64 :=
  run_from_eq row27696Orientation.signs 32 48 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b65386b376b5935083805185ba63b995b6b57697a375a3b5935083a073807385ba73b8a9b695b6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376 box27696_9_gram7_run0_eq (run_from_eq row27696Orientation.signs 32 16 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b6 box27696_9_gram7_run32_eq (box27696_9_gram7_run64_eq))

private def box27696_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram7_run64 0 0 6 7 (42841511524560) false).map Grid.toRows)
private def box27696_9_gram7_left : Option (Grid 12) := box27696_9_gram7_leftRows.map Grid.ofRows
private theorem box27696_9_gram7_left_eq : splitChild? row27696Orientation.signs box27696_9_gram7_run64 0 0 6 7 (42841511524560) false = box27696_9_gram7_left := by decide +kernel

private def box27696_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram7_run64 0 0 6 7 (42841511524560) true).map Grid.toRows)
private def box27696_9_gram7_right : Option (Grid 12) := box27696_9_gram7_rightRows.map Grid.ofRows
private theorem box27696_9_gram7_right_eq : splitChild? row27696Orientation.signs box27696_9_gram7_run64 0 0 6 7 (42841511524560) true = box27696_9_gram7_right := by decide +kernel

private def box27696_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram7_left.bind (run row27696Orientation.signs 10 0x97547563548185ba549797b695b67386b5767563))).map Grid.toRows)
private def box27696_9_gram8_run0 : Option (Grid 12) := box27696_9_gram8_run0Rows.map Grid.ofRows
private theorem box27696_9_gram8_run0_eq : (box27696_9_gram7_left.bind (run row27696Orientation.signs 10 0x97547563548185ba549797b695b67386b5767563)) = box27696_9_gram8_run0 := by decide +kernel

private theorem box27696_9_gram8_run : box27696_9_gram7_left.bind (run row27696Orientation.signs 10 0x97547563548185ba549797b695b67386b5767563) = box27696_9_gram8_run0 :=
  box27696_9_gram8_run0_eq

def box27696_9_gram8 : Tree 12 := .close 10 0x97547563548185ba549797b695b67386b5767563
private theorem box27696_9_gram8_checked : box27696_9_gram8.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram8_run (by decide +kernel)

private def box27696_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram7_right.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593b193b083856375635481403185ba63b973b8a6b786b764b76497549797b695b653867186b576b3764395918561859174975475a3b59398638563756398535481))).map Grid.toRows)
private def box27696_9_gram9_run0 : Option (Grid 12) := box27696_9_gram9_run0Rows.map Grid.ofRows
private theorem box27696_9_gram9_run0_eq : (box27696_9_gram7_right.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593b193b083856375635481403185ba63b973b8a6b786b764b76497549797b695b653867186b576b3764395918561859174975475a3b59398638563756398535481)) = box27696_9_gram9_run0 := by decide +kernel

private def box27696_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram9_run0.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593))).map Grid.toRows)
private def box27696_9_gram9_run32 : Option (Grid 12) := box27696_9_gram9_run32Rows.map Grid.ofRows
private theorem box27696_9_gram9_run32_eq : (box27696_9_gram9_run0.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593)) = box27696_9_gram9_run32 := by decide +kernel

private def box27696_9_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram9_run32.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b083))).map Grid.toRows)
private def box27696_9_gram9_run64 : Option (Grid 12) := box27696_9_gram9_run64Rows.map Grid.ofRows
private theorem box27696_9_gram9_run64_eq : (box27696_9_gram9_run32.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b083)) = box27696_9_gram9_run64 := by decide +kernel

private def box27696_9_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram9_run64.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576))).map Grid.toRows)
private def box27696_9_gram9_run96 : Option (Grid 12) := box27696_9_gram9_run96Rows.map Grid.ofRows
private theorem box27696_9_gram9_run96_eq : (box27696_9_gram9_run64.bind (run row27696Orientation.signs 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576)) = box27696_9_gram9_run96 := by decide +kernel

private theorem box27696_9_gram9_run : box27696_9_gram7_right.bind (run row27696Orientation.signs 128 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593b193b083856375635481403185ba63b973b8a6b786b764b76497549797b695b653867186b576b3764395918561859174975475a3b59398638563756398535481) = box27696_9_gram9_run96 :=
  run_from_eq row27696Orientation.signs 32 96 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593b193b083856375635481403185ba63b973b8a6b786b764b76497549797b695b653867186b576b3764395918561859174975475a3b59398638563756398535481 box27696_9_gram9_run0_eq (run_from_eq row27696Orientation.signs 32 64 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593 box27696_9_gram9_run32_eq (run_from_eq row27696Orientation.signs 32 32 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b083 box27696_9_gram9_run64_eq (box27696_9_gram9_run96_eq)))

def box27696_9_gram9 : Tree 12 := .close 128 0x7195759491749754548185ba71b884a781a795b65486b576b17661a5a195a165759471949174756386b15481b57185ba73b8a1b871b8a4b764b761b795b6b576b376b176817691a56185a17575947194b593b19375635481b49085ba63b973b8a1b895b65386b576b376b17691768176618571949174975475a3b593b193b08385637563b07254818051403185ba63b971b8a9b695b6b296548673865386b576b37643769276b17691768176439564856185a365719470949174975475a3b593b193b083856375635481403185ba63b973b8a6b786b764b76497549797b695b653867186b576b3764395918561859174975475a3b59398638563756398535481
private theorem box27696_9_gram9_checked : box27696_9_gram9.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram9_run (by decide +kernel)

def box27696_9_gram7 : Tree 12 := .split 80 0x85ba95b653867186b576618575a3b59385ba84a743a795b65386b57675a3b59385ba63b973b8a4b754b795b65386b576b37675a3b593a49085ba63b973b8a09895b65386b576b376a09575a3b5935083986385639853805185ba63b973b895b65386b376b5935083805185ba63b995b6b57697a375a3b5935083a073807385ba73b8a9b695b6b576b376a365709475a37563a65363b9a3b8a8b7a6b797b6b376 6 7 (42841511524560) box27696_9_gram8 box27696_9_gram9
private theorem box27696_9_gram7_checked : box27696_9_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram7_run box27696_9_gram7_left_eq box27696_9_gram7_right_eq box27696_9_gram8_checked box27696_9_gram9_checked

def box27696_9_gram5 : Tree 12 := .split 8 0xa673a395a365b593a3b8a6877386b376 7 11 (-89762085878425) box27696_9_gram6 box27696_9_gram7
private theorem box27696_9_gram5_checked : box27696_9_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram5_run box27696_9_gram5_left_eq box27696_9_gram5_right_eq box27696_9_gram6_checked box27696_9_gram7_checked

private def box27696_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram4_right.bind (run row27696Orientation.signs 2 0xb365b576))).map Grid.toRows)
private def box27696_9_gram10_run0 : Option (Grid 12) := box27696_9_gram10_run0Rows.map Grid.ofRows
private theorem box27696_9_gram10_run0_eq : (box27696_9_gram4_right.bind (run row27696Orientation.signs 2 0xb365b576)) = box27696_9_gram10_run0 := by decide +kernel

private theorem box27696_9_gram10_run : box27696_9_gram4_right.bind (run row27696Orientation.signs 2 0xb365b576) = box27696_9_gram10_run0 :=
  box27696_9_gram10_run0_eq

private def box27696_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram10_run0 0 0 7 11 (-89762085878425) false).map Grid.toRows)
private def box27696_9_gram10_left : Option (Grid 12) := box27696_9_gram10_leftRows.map Grid.ofRows
private theorem box27696_9_gram10_left_eq : splitChild? row27696Orientation.signs box27696_9_gram10_run0 0 0 7 11 (-89762085878425) false = box27696_9_gram10_left := by decide +kernel

private def box27696_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram10_run0 0 0 7 11 (-89762085878425) true).map Grid.toRows)
private def box27696_9_gram10_right : Option (Grid 12) := box27696_9_gram10_rightRows.map Grid.ofRows
private theorem box27696_9_gram10_right_eq : splitChild? row27696Orientation.signs box27696_9_gram10_run0 0 0 7 11 (-89762085878425) true = box27696_9_gram10_right := by decide +kernel

private def box27696_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram10_left.bind (run row27696Orientation.signs 4 0x618585baa8b7b576))).map Grid.toRows)
private def box27696_9_gram11_run0 : Option (Grid 12) := box27696_9_gram11_run0Rows.map Grid.ofRows
private theorem box27696_9_gram11_run0_eq : (box27696_9_gram10_left.bind (run row27696Orientation.signs 4 0x618585baa8b7b576)) = box27696_9_gram11_run0 := by decide +kernel

private theorem box27696_9_gram11_run : box27696_9_gram10_left.bind (run row27696Orientation.signs 4 0x618585baa8b7b576) = box27696_9_gram11_run0 :=
  box27696_9_gram11_run0_eq

private def box27696_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram11_run0 0 0 6 7 (79713096845180) false).map Grid.toRows)
private def box27696_9_gram11_left : Option (Grid 12) := box27696_9_gram11_leftRows.map Grid.ofRows
private theorem box27696_9_gram11_left_eq : splitChild? row27696Orientation.signs box27696_9_gram11_run0 0 0 6 7 (79713096845180) false = box27696_9_gram11_left := by decide +kernel

private def box27696_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram11_run0 0 0 6 7 (79713096845180) true).map Grid.toRows)
private def box27696_9_gram11_right : Option (Grid 12) := box27696_9_gram11_rightRows.map Grid.ofRows
private theorem box27696_9_gram11_right_eq : splitChild? row27696Orientation.signs box27696_9_gram11_run0 0 0 6 7 (79713096845180) true = box27696_9_gram11_right := by decide +kernel

private def box27696_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram11_left.bind (run row27696Orientation.signs 5 0xa36575baa3b8a6877386))).map Grid.toRows)
private def box27696_9_gram12_run0 : Option (Grid 12) := box27696_9_gram12_run0Rows.map Grid.ofRows
private theorem box27696_9_gram12_run0_eq : (box27696_9_gram11_left.bind (run row27696Orientation.signs 5 0xa36575baa3b8a6877386)) = box27696_9_gram12_run0 := by decide +kernel

private theorem box27696_9_gram12_run : box27696_9_gram11_left.bind (run row27696Orientation.signs 5 0xa36575baa3b8a6877386) = box27696_9_gram12_run0 :=
  box27696_9_gram12_run0_eq

private def box27696_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram12_run0 0 0 7 11 (-100654813714121) false).map Grid.toRows)
private def box27696_9_gram12_left : Option (Grid 12) := box27696_9_gram12_leftRows.map Grid.ofRows
private theorem box27696_9_gram12_left_eq : splitChild? row27696Orientation.signs box27696_9_gram12_run0 0 0 7 11 (-100654813714121) false = box27696_9_gram12_left := by decide +kernel

private def box27696_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram12_run0 0 0 7 11 (-100654813714121) true).map Grid.toRows)
private def box27696_9_gram12_right : Option (Grid 12) := box27696_9_gram12_rightRows.map Grid.ofRows
private theorem box27696_9_gram12_right_eq : splitChild? row27696Orientation.signs box27696_9_gram12_run0 0 0 7 11 (-100654813714121) true = box27696_9_gram12_right := by decide +kernel

private def box27696_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram12_left.bind (run row27696Orientation.signs 32 0x53a953a8a396a9869586a3866375a673856375639853a653865375ba63b985a953a973b8b3a8b58795b6a386b57698a5a395a98585639853a65385ba75baa3b8b5a8a8b786b7b576b376))).map Grid.toRows)
private def box27696_9_gram13_run0 : Option (Grid 12) := box27696_9_gram13_run0Rows.map Grid.ofRows
private theorem box27696_9_gram13_run0_eq : (box27696_9_gram12_left.bind (run row27696Orientation.signs 32 0x53a953a8a396a9869586a3866375a673856375639853a653865375ba63b985a953a973b8b3a8b58795b6a386b57698a5a395a98585639853a65385ba75baa3b8b5a8a8b786b7b576b376)) = box27696_9_gram13_run0 := by decide +kernel

private def box27696_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram13_run0.bind (run row27696Orientation.signs 5 0x53a953a8a396a9869586))).map Grid.toRows)
private def box27696_9_gram13_run32 : Option (Grid 12) := box27696_9_gram13_run32Rows.map Grid.ofRows
private theorem box27696_9_gram13_run32_eq : (box27696_9_gram13_run0.bind (run row27696Orientation.signs 5 0x53a953a8a396a9869586)) = box27696_9_gram13_run32 := by decide +kernel

private theorem box27696_9_gram13_run : box27696_9_gram12_left.bind (run row27696Orientation.signs 37 0x53a953a8a396a9869586a3866375a673856375639853a653865375ba63b985a953a973b8b3a8b58795b6a386b57698a5a395a98585639853a65385ba75baa3b8b5a8a8b786b7b576b376) = box27696_9_gram13_run32 :=
  run_from_eq row27696Orientation.signs 32 5 0x53a953a8a396a9869586a3866375a673856375639853a653865375ba63b985a953a973b8b3a8b58795b6a386b57698a5a395a98585639853a65385ba75baa3b8b5a8a8b786b7b576b376 box27696_9_gram13_run0_eq (box27696_9_gram13_run32_eq)

def box27696_9_gram13 : Tree 12 := .close 37 0x53a953a8a396a9869586a3866375a673856375639853a653865375ba63b985a953a973b8b3a8b58795b6a386b57698a5a395a98585639853a65385ba75baa3b8b5a8a8b786b7b576b376
private theorem box27696_9_gram13_checked : box27696_9_gram13.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram13_run (by decide +kernel)

private def box27696_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram12_right.bind (run row27696Orientation.signs 32 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587a9b695b6b396b57664856385618598549853a653548185ba75ba84a7b58795b6b57675baa4b7b587b576856385ba75baa4b8a3b8a8b7a6b786b784b7b576b376))).map Grid.toRows)
private def box27696_9_gram14_run0 : Option (Grid 12) := box27696_9_gram14_run0Rows.map Grid.ofRows
private theorem box27696_9_gram14_run0_eq : (box27696_9_gram12_right.bind (run row27696Orientation.signs 32 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587a9b695b6b396b57664856385618598549853a653548185ba75ba84a7b58795b6b57675baa4b7b587b576856385ba75baa4b8a3b8a8b7a6b786b784b7b576b376)) = box27696_9_gram14_run0 := by decide +kernel

private def box27696_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram14_run0.bind (run row27696Orientation.signs 23 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587))).map Grid.toRows)
private def box27696_9_gram14_run32 : Option (Grid 12) := box27696_9_gram14_run32Rows.map Grid.ofRows
private theorem box27696_9_gram14_run32_eq : (box27696_9_gram14_run0.bind (run row27696Orientation.signs 23 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587)) = box27696_9_gram14_run32 := by decide +kernel

private theorem box27696_9_gram14_run : box27696_9_gram12_right.bind (run row27696Orientation.signs 55 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587a9b695b6b396b57664856385618598549853a653548185ba75ba84a7b58795b6b57675baa4b7b587b576856385ba75baa4b8a3b8a8b7a6b786b784b7b576b376) = box27696_9_gram14_run32 :=
  run_from_eq row27696Orientation.signs 32 23 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587a9b695b6b396b57664856385618598549853a653548185ba75ba84a7b58795b6b57675baa4b7b587b576856385ba75baa4b8a3b8a8b7a6b786b784b7b576b376 box27696_9_gram14_run0_eq (box27696_9_gram14_run32_eq)

def box27696_9_gram14 : Tree 12 := .close 55 0x719671959785918561859875958491846184716497548563756381639853548175ba85a953a973b864985498b587a9b695b6b396b57664856385618598549853a653548185ba75ba84a7b58795b6b57675baa4b7b587b576856385ba75baa4b8a3b8a8b7a6b786b784b7b576b376
private theorem box27696_9_gram14_checked : box27696_9_gram14.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram14_run (by decide +kernel)

def box27696_9_gram12 : Tree 12 := .split 5 0xa36575baa3b8a6877386 7 11 (-100654813714121) box27696_9_gram13 box27696_9_gram14
private theorem box27696_9_gram12_checked : box27696_9_gram12.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram12_run box27696_9_gram12_left_eq box27696_9_gram12_right_eq box27696_9_gram13_checked box27696_9_gram14_checked

private def box27696_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram11_right.bind (run row27696Orientation.signs 16 0x32107162213032102130321082612130529692763276738575ba97b695b6b576))).map Grid.toRows)
private def box27696_9_gram15_run0 : Option (Grid 12) := box27696_9_gram15_run0Rows.map Grid.ofRows
private theorem box27696_9_gram15_run0_eq : (box27696_9_gram11_right.bind (run row27696Orientation.signs 16 0x32107162213032102130321082612130529692763276738575ba97b695b6b576)) = box27696_9_gram15_run0 := by decide +kernel

private theorem box27696_9_gram15_run : box27696_9_gram11_right.bind (run row27696Orientation.signs 16 0x32107162213032102130321082612130529692763276738575ba97b695b6b576) = box27696_9_gram15_run0 :=
  box27696_9_gram15_run0_eq

private def box27696_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram15_run0 0 0 7 11 (-100654813714121) false).map Grid.toRows)
private def box27696_9_gram15_left : Option (Grid 12) := box27696_9_gram15_leftRows.map Grid.ofRows
private theorem box27696_9_gram15_left_eq : splitChild? row27696Orientation.signs box27696_9_gram15_run0 0 0 7 11 (-100654813714121) false = box27696_9_gram15_left := by decide +kernel

private def box27696_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram15_run0 0 0 7 11 (-100654813714121) true).map Grid.toRows)
private def box27696_9_gram15_right : Option (Grid 12) := box27696_9_gram15_rightRows.map Grid.ofRows
private theorem box27696_9_gram15_right_eq : splitChild? row27696Orientation.signs box27696_9_gram15_run0 0 0 7 11 (-100654813714121) true = box27696_9_gram15_right := by decide +kernel

private def box27696_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram15_left.bind (run row27696Orientation.signs 32 0x71957194917495739753915371625321213032a973b8b3a8b387a287a3869276527691a5a3957395a98597857385a175985385ba75baa3b8a8b7a6b782b797b695b6b576b375))).map Grid.toRows)
private def box27696_9_gram16_run0 : Option (Grid 12) := box27696_9_gram16_run0Rows.map Grid.ofRows
private theorem box27696_9_gram16_run0_eq : (box27696_9_gram15_left.bind (run row27696Orientation.signs 32 0x71957194917495739753915371625321213032a973b8b3a8b387a287a3869276527691a5a3957395a98597857385a175985385ba75baa3b8a8b7a6b782b797b695b6b576b375)) = box27696_9_gram16_run0 := by decide +kernel

private def box27696_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram16_run0.bind (run row27696Orientation.signs 3 0x719571949174))).map Grid.toRows)
private def box27696_9_gram16_run32 : Option (Grid 12) := box27696_9_gram16_run32Rows.map Grid.ofRows
private theorem box27696_9_gram16_run32_eq : (box27696_9_gram16_run0.bind (run row27696Orientation.signs 3 0x719571949174)) = box27696_9_gram16_run32 := by decide +kernel

private theorem box27696_9_gram16_run : box27696_9_gram15_left.bind (run row27696Orientation.signs 35 0x71957194917495739753915371625321213032a973b8b3a8b387a287a3869276527691a5a3957395a98597857385a175985385ba75baa3b8a8b7a6b782b797b695b6b576b375) = box27696_9_gram16_run32 :=
  run_from_eq row27696Orientation.signs 32 3 0x71957194917495739753915371625321213032a973b8b3a8b387a287a3869276527691a5a3957395a98597857385a175985385ba75baa3b8a8b7a6b782b797b695b6b576b375 box27696_9_gram16_run0_eq (box27696_9_gram16_run32_eq)

def box27696_9_gram16 : Tree 12 := .close 35 0x71957194917495739753915371625321213032a973b8b3a8b387a287a3869276527691a5a3957395a98597857385a175985385ba75baa3b8a8b7a6b782b797b695b6b576b375
private theorem box27696_9_gram16_checked : box27696_9_gram16.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram16_run (by decide +kernel)

private def box27696_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram15_right.bind (run row27696Orientation.signs 32 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b22130321082b7a287b2969276327692a397532130321073b8b3a882b7b29692a3213032a9a3b8a4b7b3a7a287a3957385618585baa4b8a3b8a8b784b782b7b375))).map Grid.toRows)
private def box27696_9_gram17_run0 : Option (Grid 12) := box27696_9_gram17_run0Rows.map Grid.ofRows
private theorem box27696_9_gram17_run0_eq : (box27696_9_gram15_right.bind (run row27696Orientation.signs 32 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b22130321082b7a287b2969276327692a397532130321073b8b3a882b7b29692a3213032a9a3b8a4b7b3a7a287a3957385618585baa4b8a3b8a8b784b782b7b375)) = box27696_9_gram17_run0 := by decide +kernel

private def box27696_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram17_run0.bind (run row27696Orientation.signs 32 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b2))).map Grid.toRows)
private def box27696_9_gram17_run32 : Option (Grid 12) := box27696_9_gram17_run32Rows.map Grid.ofRows
private theorem box27696_9_gram17_run32_eq : (box27696_9_gram17_run0.bind (run row27696Orientation.signs 32 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b2)) = box27696_9_gram17_run32 := by decide +kernel

private def box27696_9_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram17_run32.bind (run row27696Orientation.signs 26 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b2))).map Grid.toRows)
private def box27696_9_gram17_run64 : Option (Grid 12) := box27696_9_gram17_run64Rows.map Grid.ofRows
private theorem box27696_9_gram17_run64_eq : (box27696_9_gram17_run32.bind (run row27696Orientation.signs 26 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b2)) = box27696_9_gram17_run64 := by decide +kernel

private theorem box27696_9_gram17_run : box27696_9_gram15_right.bind (run row27696Orientation.signs 90 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b22130321082b7a287b2969276327692a397532130321073b8b3a882b7b29692a3213032a9a3b8a4b7b3a7a287a3957385618585baa4b8a3b8a8b784b782b7b375) = box27696_9_gram17_run64 :=
  run_from_eq row27696Orientation.signs 32 58 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b22130321082b7a287b2969276327692a397532130321073b8b3a882b7b29692a3213032a9a3b8a4b7b3a7a287a3957385618585baa4b8a3b8a8b784b782b7b375 box27696_9_gram17_run0_eq (run_from_eq row27696Orientation.signs 32 26 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b2 box27696_9_gram17_run32_eq (box27696_9_gram17_run64_eq))

private def box27696_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram17_run64 0 0 6 7 (88930993175335) false).map Grid.toRows)
private def box27696_9_gram17_left : Option (Grid 12) := box27696_9_gram17_leftRows.map Grid.ofRows
private theorem box27696_9_gram17_left_eq : splitChild? row27696Orientation.signs box27696_9_gram17_run64 0 0 6 7 (88930993175335) false = box27696_9_gram17_left := by decide +kernel

private def box27696_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram17_run64 0 0 6 7 (88930993175335) true).map Grid.toRows)
private def box27696_9_gram17_right : Option (Grid 12) := box27696_9_gram17_rightRows.map Grid.ofRows
private theorem box27696_9_gram17_right_eq : splitChild? row27696Orientation.signs box27696_9_gram17_run64 0 0 6 7 (88930993175335) true = box27696_9_gram17_right := by decide +kernel

private def box27696_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram17_left.bind (run row27696Orientation.signs 32 0x10959174915390a2716295319031503153212130321032a995b6a386b5769276527691a561a5a395a095a1749174a193a9b2a092716250212130321075ba32a9a6b786b797b695b6b576b2769276527691a5a395a17492a3a673a9b2716221303210))).map Grid.toRows)
private def box27696_9_gram18_run0 : Option (Grid 12) := box27696_9_gram18_run0Rows.map Grid.ofRows
private theorem box27696_9_gram18_run0_eq : (box27696_9_gram17_left.bind (run row27696Orientation.signs 32 0x10959174915390a2716295319031503153212130321032a995b6a386b5769276527691a561a5a395a095a1749174a193a9b2a092716250212130321075ba32a9a6b786b797b695b6b576b2769276527691a5a395a17492a3a673a9b2716221303210)) = box27696_9_gram18_run0 := by decide +kernel

private def box27696_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram18_run0.bind (run row27696Orientation.signs 17 0x10959174915390a2716295319031503153212130321032a995b6a386b57692765276))).map Grid.toRows)
private def box27696_9_gram18_run32 : Option (Grid 12) := box27696_9_gram18_run32Rows.map Grid.ofRows
private theorem box27696_9_gram18_run32_eq : (box27696_9_gram18_run0.bind (run row27696Orientation.signs 17 0x10959174915390a2716295319031503153212130321032a995b6a386b57692765276)) = box27696_9_gram18_run32 := by decide +kernel

private theorem box27696_9_gram18_run : box27696_9_gram17_left.bind (run row27696Orientation.signs 49 0x10959174915390a2716295319031503153212130321032a995b6a386b5769276527691a561a5a395a095a1749174a193a9b2a092716250212130321075ba32a9a6b786b797b695b6b576b2769276527691a5a395a17492a3a673a9b2716221303210) = box27696_9_gram18_run32 :=
  run_from_eq row27696Orientation.signs 32 17 0x10959174915390a2716295319031503153212130321032a995b6a386b5769276527691a561a5a395a095a1749174a193a9b2a092716250212130321075ba32a9a6b786b797b695b6b576b2769276527691a5a395a17492a3a673a9b2716221303210 box27696_9_gram18_run0_eq (box27696_9_gram18_run32_eq)

def box27696_9_gram18 : Tree 12 := .close 49 0x10959174915390a2716295319031503153212130321032a995b6a386b5769276527691a561a5a395a095a1749174a193a9b2a092716250212130321075ba32a9a6b786b797b695b6b576b2769276527691a5a395a17492a3a673a9b2716221303210
private theorem box27696_9_gram18_checked : box27696_9_gram18.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram18_run (by decide +kernel)

private def box27696_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram17_right.bind (run row27696Orientation.signs 17 0x917497539153716273515321213075ba32a9b5769276527691a5a174716221303210))).map Grid.toRows)
private def box27696_9_gram19_run0 : Option (Grid 12) := box27696_9_gram19_run0Rows.map Grid.ofRows
private theorem box27696_9_gram19_run0_eq : (box27696_9_gram17_right.bind (run row27696Orientation.signs 17 0x917497539153716273515321213075ba32a9b5769276527691a5a174716221303210)) = box27696_9_gram19_run0 := by decide +kernel

private theorem box27696_9_gram19_run : box27696_9_gram17_right.bind (run row27696Orientation.signs 17 0x917497539153716273515321213075ba32a9b5769276527691a5a174716221303210) = box27696_9_gram19_run0 :=
  box27696_9_gram19_run0_eq

def box27696_9_gram19 : Tree 12 := .close 17 0x917497539153716273515321213075ba32a9b5769276527691a5a174716221303210
private theorem box27696_9_gram19_checked : box27696_9_gram19.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram19_run (by decide +kernel)

def box27696_9_gram17 : Tree 12 := .split 90 0x32a9b296a39592a3a9b22130321032a9a287b296a39592a3a9b22130321032a982b7b29692a3a9b22130321032a9a39592a3a9b22130321032a9a287a39592a3a9b22130321032a982b7a287b29692a3a9b22130321032a982b7a287b296a39592a3a9b22130321032a982b7a287b29692a3a9b22130321082b7a287b2969276327692a397532130321073b8b3a882b7b29692a3213032a9a3b8a4b7b3a7a287a3957385618585baa4b8a3b8a8b784b782b7b375 6 7 (88930993175335) box27696_9_gram18 box27696_9_gram19
private theorem box27696_9_gram17_checked : box27696_9_gram17.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram17_run box27696_9_gram17_left_eq box27696_9_gram17_right_eq box27696_9_gram18_checked box27696_9_gram19_checked

def box27696_9_gram15 : Tree 12 := .split 16 0x32107162213032102130321082612130529692763276738575ba97b695b6b576 7 11 (-100654813714121) box27696_9_gram16 box27696_9_gram17
private theorem box27696_9_gram15_checked : box27696_9_gram15.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram15_run box27696_9_gram15_left_eq box27696_9_gram15_right_eq box27696_9_gram16_checked box27696_9_gram17_checked

def box27696_9_gram11 : Tree 12 := .split 4 0x618585baa8b7b576 6 7 (79713096845180) box27696_9_gram12 box27696_9_gram15
private theorem box27696_9_gram11_checked : box27696_9_gram11.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram11_run box27696_9_gram11_left_eq box27696_9_gram11_right_eq box27696_9_gram12_checked box27696_9_gram15_checked

private def box27696_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram10_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7))).map Grid.toRows)
private def box27696_9_gram20_run0 : Option (Grid 12) := box27696_9_gram20_run0Rows.map Grid.ofRows
private theorem box27696_9_gram20_run0_eq : (box27696_9_gram10_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7)) = box27696_9_gram20_run0 := by decide +kernel

private theorem box27696_9_gram20_run : box27696_9_gram10_right.bind (run row27696Orientation.signs 3 0xa395a3b8a8b7) = box27696_9_gram20_run0 :=
  box27696_9_gram20_run0_eq

private def box27696_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram20_run0 0 0 6 7 (79713096845180) false).map Grid.toRows)
private def box27696_9_gram20_left : Option (Grid 12) := box27696_9_gram20_leftRows.map Grid.ofRows
private theorem box27696_9_gram20_left_eq : splitChild? row27696Orientation.signs box27696_9_gram20_run0 0 0 6 7 (79713096845180) false = box27696_9_gram20_left := by decide +kernel

private def box27696_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram20_run0 0 0 6 7 (79713096845180) true).map Grid.toRows)
private def box27696_9_gram20_right : Option (Grid 12) := box27696_9_gram20_rightRows.map Grid.ofRows
private theorem box27696_9_gram20_right_eq : splitChild? row27696Orientation.signs box27696_9_gram20_run0 0 0 6 7 (79713096845180) true = box27696_9_gram20_right := by decide +kernel

private def box27696_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram20_left.bind (run row27696Orientation.signs 12 0xa4b2a287607282b77386709482ba86b742b7a68797b6b276))).map Grid.toRows)
private def box27696_9_gram21_run0 : Option (Grid 12) := box27696_9_gram21_run0Rows.map Grid.ofRows
private theorem box27696_9_gram21_run0_eq : (box27696_9_gram20_left.bind (run row27696Orientation.signs 12 0xa4b2a287607282b77386709482ba86b742b7a68797b6b276)) = box27696_9_gram21_run0 := by decide +kernel

private theorem box27696_9_gram21_run : box27696_9_gram20_left.bind (run row27696Orientation.signs 12 0xa4b2a287607282b77386709482ba86b742b7a68797b6b276) = box27696_9_gram21_run0 :=
  box27696_9_gram21_run0_eq

private def box27696_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram21_run0 0 0 7 11 (-78869358042729) false).map Grid.toRows)
private def box27696_9_gram21_left : Option (Grid 12) := box27696_9_gram21_leftRows.map Grid.ofRows
private theorem box27696_9_gram21_left_eq : splitChild? row27696Orientation.signs box27696_9_gram21_run0 0 0 7 11 (-78869358042729) false = box27696_9_gram21_left := by decide +kernel

private def box27696_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram21_run0 0 0 7 11 (-78869358042729) true).map Grid.toRows)
private def box27696_9_gram21_right : Option (Grid 12) := box27696_9_gram21_rightRows.map Grid.ofRows
private theorem box27696_9_gram21_right_eq : splitChild? row27696Orientation.signs box27696_9_gram21_run0 0 0 7 11 (-78869358042729) true = box27696_9_gram21_right := by decide +kernel

private def box27696_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram21_left.bind (run row27696Orientation.signs 32 0x91309176907661a5a1749174607297407130709490747062403143a7738660836370a4b780726072b490b0767094b0737062403143a77386b076a36560838072a3b8a8b7a6b786b7a4b7b376))).map Grid.toRows)
private def box27696_9_gram22_run0 : Option (Grid 12) := box27696_9_gram22_run0Rows.map Grid.ofRows
private theorem box27696_9_gram22_run0_eq : (box27696_9_gram21_left.bind (run row27696Orientation.signs 32 0x91309176907661a5a1749174607297407130709490747062403143a7738660836370a4b780726072b490b0767094b0737062403143a77386b076a36560838072a3b8a8b7a6b786b7a4b7b376)) = box27696_9_gram22_run0 := by decide +kernel

private def box27696_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram22_run0.bind (run row27696Orientation.signs 6 0x91309176907661a5a1749174))).map Grid.toRows)
private def box27696_9_gram22_run32 : Option (Grid 12) := box27696_9_gram22_run32Rows.map Grid.ofRows
private theorem box27696_9_gram22_run32_eq : (box27696_9_gram22_run0.bind (run row27696Orientation.signs 6 0x91309176907661a5a1749174)) = box27696_9_gram22_run32 := by decide +kernel

private theorem box27696_9_gram22_run : box27696_9_gram21_left.bind (run row27696Orientation.signs 38 0x91309176907661a5a1749174607297407130709490747062403143a7738660836370a4b780726072b490b0767094b0737062403143a77386b076a36560838072a3b8a8b7a6b786b7a4b7b376) = box27696_9_gram22_run32 :=
  run_from_eq row27696Orientation.signs 32 6 0x91309176907661a5a1749174607297407130709490747062403143a7738660836370a4b780726072b490b0767094b0737062403143a77386b076a36560838072a3b8a8b7a6b786b7a4b7b376 box27696_9_gram22_run0_eq (box27696_9_gram22_run32_eq)

def box27696_9_gram22 : Tree 12 := .close 38 0x91309176907661a5a1749174607297407130709490747062403143a7738660836370a4b780726072b490b0767094b0737062403143a77386b076a36560838072a3b8a8b7a6b786b7a4b7b376
private theorem box27696_9_gram22_checked : box27696_9_gram22.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram22_run (by decide +kernel)

private def box27696_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram21_right.bind (run row27696Orientation.signs 28 0x763232707360763060b9b096327670949074b073b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b797b6b376))).map Grid.toRows)
private def box27696_9_gram23_run0 : Option (Grid 12) := box27696_9_gram23_run0Rows.map Grid.ofRows
private theorem box27696_9_gram23_run0_eq : (box27696_9_gram21_right.bind (run row27696Orientation.signs 28 0x763232707360763060b9b096327670949074b073b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b797b6b376)) = box27696_9_gram23_run0 := by decide +kernel

private theorem box27696_9_gram23_run : box27696_9_gram21_right.bind (run row27696Orientation.signs 28 0x763232707360763060b9b096327670949074b073b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b797b6b376) = box27696_9_gram23_run0 :=
  box27696_9_gram23_run0_eq

def box27696_9_gram23 : Tree 12 := .close 28 0x763232707360763060b9b096327670949074b073b07260727062403143a77386a36570946083807263b9a3b8a8b7a6b786b7a4b797b6b376
private theorem box27696_9_gram23_checked : box27696_9_gram23.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram23_run (by decide +kernel)

def box27696_9_gram21 : Tree 12 := .split 12 0xa4b2a287607282b77386709482ba86b742b7a68797b6b276 7 11 (-78869358042729) box27696_9_gram22 box27696_9_gram23
private theorem box27696_9_gram21_checked : box27696_9_gram21.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram21_run box27696_9_gram21_left_eq box27696_9_gram21_right_eq box27696_9_gram22_checked box27696_9_gram23_checked

private def box27696_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram20_right.bind (run row27696Orientation.signs 7 0xa4b2a28782b782ba42b7b576b276))).map Grid.toRows)
private def box27696_9_gram24_run0 : Option (Grid 12) := box27696_9_gram24_run0Rows.map Grid.ofRows
private theorem box27696_9_gram24_run0_eq : (box27696_9_gram20_right.bind (run row27696Orientation.signs 7 0xa4b2a28782b782ba42b7b576b276)) = box27696_9_gram24_run0 := by decide +kernel

private theorem box27696_9_gram24_run : box27696_9_gram20_right.bind (run row27696Orientation.signs 7 0xa4b2a28782b782ba42b7b576b276) = box27696_9_gram24_run0 :=
  box27696_9_gram24_run0_eq

private def box27696_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram24_run0 0 0 7 11 (-78869358042729) false).map Grid.toRows)
private def box27696_9_gram24_left : Option (Grid 12) := box27696_9_gram24_leftRows.map Grid.ofRows
private theorem box27696_9_gram24_left_eq : splitChild? row27696Orientation.signs box27696_9_gram24_run0 0 0 7 11 (-78869358042729) false = box27696_9_gram24_left := by decide +kernel

private def box27696_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram24_run0 0 0 7 11 (-78869358042729) true).map Grid.toRows)
private def box27696_9_gram24_right : Option (Grid 12) := box27696_9_gram24_rightRows.map Grid.ofRows
private theorem box27696_9_gram24_right_eq : splitChild? row27696Orientation.signs box27696_9_gram24_run0 0 0 7 11 (-78869358042729) true = box27696_9_gram24_right := by decide +kernel

private def box27696_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram24_left.bind (run row27696Orientation.signs 21 0x321021303210213032102130321021303276a687a28773867186618585ba75baa8b786b7a4b797b6b576))).map Grid.toRows)
private def box27696_9_gram25_run0 : Option (Grid 12) := box27696_9_gram25_run0Rows.map Grid.ofRows
private theorem box27696_9_gram25_run0_eq : (box27696_9_gram24_left.bind (run row27696Orientation.signs 21 0x321021303210213032102130321021303276a687a28773867186618585ba75baa8b786b7a4b797b6b576)) = box27696_9_gram25_run0 := by decide +kernel

private theorem box27696_9_gram25_run : box27696_9_gram24_left.bind (run row27696Orientation.signs 21 0x321021303210213032102130321021303276a687a28773867186618585ba75baa8b786b7a4b797b6b576) = box27696_9_gram25_run0 :=
  box27696_9_gram25_run0_eq

private def box27696_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram25_run0 0 0 6 7 (88930993175335) false).map Grid.toRows)
private def box27696_9_gram25_left : Option (Grid 12) := box27696_9_gram25_leftRows.map Grid.ofRows
private theorem box27696_9_gram25_left_eq : splitChild? row27696Orientation.signs box27696_9_gram25_run0 0 0 6 7 (88930993175335) false = box27696_9_gram25_left := by decide +kernel

private def box27696_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_9_gram25_run0 0 0 6 7 (88930993175335) true).map Grid.toRows)
private def box27696_9_gram25_right : Option (Grid 12) := box27696_9_gram25_rightRows.map Grid.ofRows
private theorem box27696_9_gram25_right_eq : splitChild? row27696Orientation.signs box27696_9_gram25_run0 0 0 6 7 (88930993175335) true = box27696_9_gram25_right := by decide +kernel

private def box27696_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram25_left.bind (run row27696Orientation.signs 21 0x719691a561a5a1657194a174917461749173a9b271622130a6b7649797b695b67386b576b27692763276))).map Grid.toRows)
private def box27696_9_gram26_run0 : Option (Grid 12) := box27696_9_gram26_run0Rows.map Grid.ofRows
private theorem box27696_9_gram26_run0_eq : (box27696_9_gram25_left.bind (run row27696Orientation.signs 21 0x719691a561a5a1657194a174917461749173a9b271622130a6b7649797b695b67386b576b27692763276)) = box27696_9_gram26_run0 := by decide +kernel

private theorem box27696_9_gram26_run : box27696_9_gram25_left.bind (run row27696Orientation.signs 21 0x719691a561a5a1657194a174917461749173a9b271622130a6b7649797b695b67386b576b27692763276) = box27696_9_gram26_run0 :=
  box27696_9_gram26_run0_eq

def box27696_9_gram26 : Tree 12 := .close 21 0x719691a561a5a1657194a174917461749173a9b271622130a6b7649797b695b67386b576b27692763276
private theorem box27696_9_gram26_checked : box27696_9_gram26.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27696_9_gram26_run (by decide +kernel)

private def box27696_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram25_right.bind (run row27696Orientation.signs 15 0xb187b1967196b17661a5a195a174917471622130a6b797b695b6b5763276))).map Grid.toRows)
private def box27696_9_gram27_run0 : Option (Grid 12) := box27696_9_gram27_run0Rows.map Grid.ofRows
private theorem box27696_9_gram27_run0_eq : (box27696_9_gram25_right.bind (run row27696Orientation.signs 15 0xb187b1967196b17661a5a195a174917471622130a6b797b695b6b5763276)) = box27696_9_gram27_run0 := by decide +kernel

private theorem box27696_9_gram27_run : box27696_9_gram25_right.bind (run row27696Orientation.signs 15 0xb187b1967196b17661a5a195a174917471622130a6b797b695b6b5763276) = box27696_9_gram27_run0 :=
  box27696_9_gram27_run0_eq

def box27696_9_gram27 : Tree 12 := .close 15 0xb187b1967196b17661a5a195a174917471622130a6b797b695b6b5763276
private theorem box27696_9_gram27_checked : box27696_9_gram27.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram27_run (by decide +kernel)

def box27696_9_gram25 : Tree 12 := .split 21 0x321021303210213032102130321021303276a687a28773867186618585ba75baa8b786b7a4b797b6b576 6 7 (88930993175335) box27696_9_gram26 box27696_9_gram27
private theorem box27696_9_gram25_checked : box27696_9_gram25.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram25_run box27696_9_gram25_left_eq box27696_9_gram25_right_eq box27696_9_gram26_checked box27696_9_gram27_checked

private def box27696_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram24_right.bind (run row27696Orientation.signs 20 0x1063607261307094608380726072403143a7738661857094856385baa3b8a8b786b7a4b797b6b376))).map Grid.toRows)
private def box27696_9_gram28_run0 : Option (Grid 12) := box27696_9_gram28_run0Rows.map Grid.ofRows
private theorem box27696_9_gram28_run0_eq : (box27696_9_gram24_right.bind (run row27696Orientation.signs 20 0x1063607261307094608380726072403143a7738661857094856385baa3b8a8b786b7a4b797b6b376)) = box27696_9_gram28_run0 := by decide +kernel

private theorem box27696_9_gram28_run : box27696_9_gram24_right.bind (run row27696Orientation.signs 20 0x1063607261307094608380726072403143a7738661857094856385baa3b8a8b786b7a4b797b6b376) = box27696_9_gram28_run0 :=
  box27696_9_gram28_run0_eq

def box27696_9_gram28 : Tree 12 := .close 20 0x1063607261307094608380726072403143a7738661857094856385baa3b8a8b786b7a4b797b6b376
private theorem box27696_9_gram28_checked : box27696_9_gram28.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram28_run (by decide +kernel)

def box27696_9_gram24 : Tree 12 := .split 7 0xa4b2a28782b782ba42b7b576b276 7 11 (-78869358042729) box27696_9_gram25 box27696_9_gram28
private theorem box27696_9_gram24_checked : box27696_9_gram24.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram24_run box27696_9_gram24_left_eq box27696_9_gram24_right_eq box27696_9_gram25_checked box27696_9_gram28_checked

def box27696_9_gram20 : Tree 12 := .split 3 0xa395a3b8a8b7 6 7 (79713096845180) box27696_9_gram21 box27696_9_gram24
private theorem box27696_9_gram20_checked : box27696_9_gram20.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram20_run box27696_9_gram20_left_eq box27696_9_gram20_right_eq box27696_9_gram21_checked box27696_9_gram24_checked

def box27696_9_gram10 : Tree 12 := .split 2 0xb365b576 7 11 (-89762085878425) box27696_9_gram11 box27696_9_gram20
private theorem box27696_9_gram10_checked : box27696_9_gram10.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27696_9_gram10_run box27696_9_gram10_left_eq box27696_9_gram10_right_eq box27696_9_gram11_checked box27696_9_gram20_checked

def box27696_9_gram4 : Tree 12 := .split 2 0xa8b7b397 6 7 (61277304184870) box27696_9_gram5 box27696_9_gram10
private theorem box27696_9_gram4_checked : box27696_9_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram4_run box27696_9_gram4_left_eq box27696_9_gram4_right_eq box27696_9_gram5_checked box27696_9_gram10_checked

private def box27696_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_9_gram3_right.bind (run row27696Orientation.signs 3 0x87baa7b8a8b7))).map Grid.toRows)
private def box27696_9_gram29_run0 : Option (Grid 12) := box27696_9_gram29_run0Rows.map Grid.ofRows
private theorem box27696_9_gram29_run0_eq : (box27696_9_gram3_right.bind (run row27696Orientation.signs 3 0x87baa7b8a8b7)) = box27696_9_gram29_run0 := by decide +kernel

private theorem box27696_9_gram29_run : box27696_9_gram3_right.bind (run row27696Orientation.signs 3 0x87baa7b8a8b7) = box27696_9_gram29_run0 :=
  box27696_9_gram29_run0_eq

def box27696_9_gram29 : Tree 12 := .close 3 0x87baa7b8a8b7
private theorem box27696_9_gram29_checked : box27696_9_gram29.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27696_9_gram29_run (by decide +kernel)

def box27696_9_gram3 : Tree 12 := .split 1 0x7386 7 11 (-67976630207033) box27696_9_gram4 box27696_9_gram29
theorem box27696_9_gram3_checked : box27696_9_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27696_9_gram3_run box27696_9_gram3_left_eq box27696_9_gram3_right_eq box27696_9_gram4_checked box27696_9_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
